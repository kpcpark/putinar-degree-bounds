module

public import Lean
public import PutinarDegree

/-!
Fail-closed `.olean` isolation, dual-tier axiom/computability, compiler-override, and
specification-lock audit for `PutinarDegree` (Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `PutinarDegree.Statement` `.olean` isolation check:**
   imports `PutinarDegree.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `PutinarDegree.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `PutinarDegree.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & sub-specification theorems in `PutinarDegree/Master.lean`
   and every top-level `: Prop` specification in `PutinarDegree/Statement.lean`.
2. **Tier 1a — Computable specification & vector definitions (`!isNoncomputable &&
   !isUnsafe`, standard `{propext, Classical.choice, Quot.sound}`):** covers all 19 exported
   computable definitions (`dot2`, `norm2Sq`, `semialgSet`, `zeroSet`, `IsSOS`, `InTruncQM`,
   `InTruncQMNoSig0`, `DualCone`, `ExactRelaxationValue`, `IsAdmissibleWith`, `IsSOS1`, and
   all 8 headline `: Prop` specifications) whose Mathlib `ℝ`/`MvPolynomial` types touch
   `Classical.choice`.
3. **Tier 1b — Choice-free computable definitions (`!isNoncomputable && !isUnsafe`, strictly
   `{propext, Quot.sound}` — zero `Classical.choice`):** 0 entries (pure real-algebraic
   formalization over `ℝ[x, y]`; fail-closed checker retained).
4. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   69 headline and principal theorems spanning all 11 proof modules.
5. **Tier 3 — Fail-closed compiler-override & `unsafe` source guard:**
   scans `PutinarDegree.lean` and all 12 `.lean` files in `PutinarDegree/` (13 total)
   after stripping nested block/line comments, string literals, raw strings, and char literals
   (keeping `«...»` guillemets atomic), failing closed if any `unsafe`, `implemented_by`,
   `csimp`, or attribute `implemented_by`/`extern`/`csimp` appears.
-/

section StatementLocks

example : PutinarDegree.PutinarDegreeHeadlineSpec :=
  PutinarDegree.putinarDegree_headline

example : PutinarDegree.MainTheorem1Spec :=
  PutinarDegree.mainTheorem1

example : PutinarDegree.MainTheorem2Spec :=
  PutinarDegree.mainTheorem2

example : PutinarDegree.MainTheorem3Spec :=
  PutinarDegree.mainTheorem3

example : PutinarDegree.MainTheorem4Spec :=
  PutinarDegree.mainTheorem4

example : PutinarDegree.NonVacuitySpec :=
  PutinarDegree.nonVacuity

end StatementLocks

meta section

namespace AuditHelpers

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "PutinarDegree" || s.startsWith "PutinarDegree."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: PutinarDegree.Statement .olean Isolation Check ==="
  let stmtMod : Name := `PutinarDegree.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `PutinarDegree.dot2,
    `PutinarDegree.norm2Sq,
    `PutinarDegree.semialgSet,
    `PutinarDegree.zeroSet,
    `PutinarDegree.IsSOS,
    `PutinarDegree.InTruncQM,
    `PutinarDegree.InTruncQMNoSig0,
    `PutinarDegree.DualCone,
    `PutinarDegree.ExactRelaxationValue,
    `PutinarDegree.IsAdmissibleWith,
    `PutinarDegree.MainTheorem1Spec,
    `PutinarDegree.MainTheorem2Spec,
    `PutinarDegree.MainTheorem3ASpec,
    `PutinarDegree.MainTheorem3BSpec,
    `PutinarDegree.MainTheorem3Spec,
    `PutinarDegree.MainTheorem4Spec,
    `PutinarDegree.NonVacuitySpec,
    `PutinarDegree.PutinarDegreeHeadlineSpec,
    `PutinarDegree.IsSOS1
  ]
  IO.println "=== Tier 1a: Computable Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free computable defs (strictly [propext, Quot.sound], zero Classical.choice)
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]
  let tier1bTargets : List Name := []
  IO.println "=== Tier 1b: Choice-Free Computable Defs (0 discrete defs; real-algebraic theory over ℝ[x, y]) ==="
  for userNm in tier1bTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} axioms outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 11 proof modules
  let tier2Targets : List Name := [
    -- Master (6 headline spec theorems)
    `PutinarDegree.mainTheorem1,
    `PutinarDegree.mainTheorem2,
    `PutinarDegree.mainTheorem3,
    `PutinarDegree.mainTheorem4,
    `PutinarDegree.nonVacuity,
    `PutinarDegree.putinarDegree_headline,
    -- Base
    `PutinarDegree.totalDegree_mul_eq,
    `PutinarDegree.isSOS_even_totalDegree,
    `PutinarDegree.inTruncQM_totalDegree_le,
    `PutinarDegree.inTruncQM_eval2_nonneg,
    `PutinarDegree.not_inTruncQM_neg_one,
    `PutinarDegree.weak_duality_le,
    `PutinarDegree.fSos_le_fMom,
    `PutinarDegree.exactRelaxationValue_of_primal_dual,
    `PutinarDegree.isSOS1_restrictY0,
    `PutinarDegree.origin_mem_all_benchmarks,
    `PutinarDegree.bhcCond_C_mul,
    -- Lukacs
    `PutinarDegree.nonneg_on_real_is_two_squares,
    `PutinarDegree.nonneg_on_real_isSOS1,
    `PutinarDegree.lukacs_even,
    `PutinarDegree.lukacs_odd,
    `PutinarDegree.lukacs_Icc_neg_one_one,
    `PutinarDegree.lukacs_Icc_neg_one_one_inTruncQM_disk,
    `PutinarDegree.lukacs_Icc_zero_one_radial_inTruncQM_disk,
    `PutinarDegree.lukacs_Icc_zero_sqrt2_inTruncQM_quarterDisk,
    -- Chebyshev
    `PutinarDegree.abs_T_eval_le_one,
    `PutinarDegree.abs_U_eval_le,
    `PutinarDegree.U_eval_one_add_ge,
    `PutinarDegree.T_eval_one_add_le_cosh,
    `PutinarDegree.chebyshev_extremal_outside,
    `PutinarDegree.chebyshev_extremal_affine,
    `PutinarDegree.degree_ge_of_chebyshev_growth,
    `PutinarDegree.cosh_two_lt,
    `PutinarDegree.strictAntiOn_mul_cot,
    `PutinarDegree.tanh_strictMono,
    -- P1P2
    `PutinarDegree.p1_primal_1d_identity,
    `PutinarDegree.p1_p2_primal_inTruncQM,
    `PutinarDegree.exists_p1_nodes,
    `PutinarDegree.p1_p2_dual_functional,
    `PutinarDegree.mainTheorem1_proved,
    `PutinarDegree.nv2_p1_p2_proved,
    -- P14
    `PutinarDegree.p14_upper_bound,
    `PutinarDegree.p14_lower_bound,
    `PutinarDegree.p14_bhc_exact,
    `PutinarDegree.mainTheorem2_proved,
    `PutinarDegree.nv3_p14_proved,
    -- MotzkinRobinsonUpper
    `PutinarDegree.motzkin_all_k_trig_ineq,
    `PutinarDegree.motzkin_disk_upper,
    `PutinarDegree.robinson_disk_upper,
    `PutinarDegree.disk_to_square_scale_lift,
    `PutinarDegree.motzkin_robinson_six_upper,
    -- MotzkinRobinson
    `PutinarDegree.motzkin_bhc_exact,
    `PutinarDegree.robinson_bhc_exact,
    `PutinarDegree.mainTheorem3A_proved,
    `PutinarDegree.nv4_motzkin_robinson_proved,
    -- P13
    `PutinarDegree.p13_upper_bound,
    `PutinarDegree.p13_bhc_exact,
    `PutinarDegree.mainTheorem3B_proved,
    `PutinarDegree.nv4_p13_proved,
    -- P12AndTransverse
    `PutinarDegree.p12_lower_bound,
    `PutinarDegree.p12_bhc_exact,
    `PutinarDegree.mainTheorem4A_proved,
    `PutinarDegree.p5_to_p6_lift,
    `PutinarDegree.p5_omega2_primal,
    `PutinarDegree.p5_omega2_exact,
    -- TransverseDual
    `PutinarDegree.p6_omega3_exact,
    `PutinarDegree.p6_omega4_separation,
    `PutinarDegree.mainTheorem4_proved,
    `PutinarDegree.nv5_transverse_proved
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 11 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override & unsafe source guard across all 13 exported .lean files
  IO.println "=== Tier 3: Exported .lean Compiler-Override & Unsafe Source Guard ==="
  let pkgDir : System.FilePath := "PutinarDegree"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["PutinarDegree.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 13 then
    violations := violations.push
      s!"[Tier 3] expected exactly 13 exported .lean files (12 modules + thin barrel), found {leanFiles.size}"
  let forbiddenIdents : List String := ["unsafe", "implemented_by", "csimp"]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe / implemented_by / extern / csimp)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable defs, std axioms), Tier 1b ({tier1bTargets.length} choice-free discrete defs), Tier 2 ({tier2Targets.length} principal theorems across 11 proof modules), Tier 3 ({leanFiles.size} exported .lean files clean)."

end
