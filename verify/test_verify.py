"""Standalone pytest verification suite for PutinarDegree."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFY_DIR.parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_putinar_degree import (  # noqa: E402
    EXPECTED_BARREL_BYTES,
    EXPECTED_BARREL_LINES,
    EXPECTED_BARREL_SHA256,
    EXPECTED_MASTER_SHA256,
    EXPECTED_MATHLIB_REV,
    EXPECTED_STATEMENT_SHA256,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    PRIMARY_SOURCE_SCOPE,
    QSqrt2,
    p1_exact_val,
    p5_eq9_val,
    p6_eq10_even_val,
    p6_eq10_odd_val,
    verify_all,
)

ALLOWED_ENGINE_IMPORTS = frozenset({
    "__future__", "dataclasses", "fractions", "hashlib",
    "json", "math", "pathlib", "re", "time", "typing",
})


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    """Run all 7 exact zero-error checks and the 12-module + barrel static Lean audit."""
    return verify_all()


def test_01_pure_stdlib_ast_isolation() -> None:
    """Confirm verify_putinar_degree.py imports strictly from the Python standard library."""
    fp = VERIFY_DIR / "verify_putinar_degree.py"
    tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), sorted(roots - ALLOWED_ENGINE_IMPORTS)


def test_02_manifest_12_modules_and_statement_purity(report: dict[str, Any]) -> None:
    """Verify exact SHA-256, line/byte counts, and zero-proof Statement.lean purity."""
    assert len(MODULE_MANIFEST) == 12
    assert len(MASTER_THEOREMS) == 6
    lean = report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 12
    assert lean["total_lines"] == 11_142
    assert lean["total_bytes"] == 614_758
    assert lean["barrel_lines"] == EXPECTED_BARREL_LINES
    assert lean["barrel_bytes"] == EXPECTED_BARREL_BYTES
    assert lean["barrel_sha256"] == EXPECTED_BARREL_SHA256
    assert lean["max_module_lines"] == 1_506
    assert lean["total_src_theorems"] == 287
    assert lean["total_kernel_theorems"] == 300
    assert lean["total_non_internal_declarations"] == 397
    assert lean["total_internal_theorems"] == 721
    assert lean["total_kernel_declarations"] == 1_132
    assert lean["statement_sha256"] == EXPECTED_STATEMENT_SHA256
    assert lean["master_sha256"] == EXPECTED_MASTER_SHA256
    stmt = lean["statement_module_purity"]
    assert stmt["import_count"] == 5
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["zero_proofs"] is True
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV
    assert "heuristic" in PRIMARY_SOURCE_SCOPE["exploratory_solver_disclosure"]
    assert len(PRIMARY_SOURCE_SCOPE["open_boundaries"]) == 4


def test_03_main_thm1_p1_p2_eq7(report: dict[str, Any]) -> None:
    """Verify Main Theorem 1: P1/P2 exact Eq. (7) primal SOS identities (w=2..6) and w=2 dual."""
    t1 = report["checks"]["MainThm1_P1_P2_Eq7"]
    assert t1["status"] == "PASS" and t1["passed"] is True
    assert len(t1["omegas_verified"]) == 5
    assert p1_exact_val(2) == Fraction(-1, 3) and p1_exact_val(3) == Fraction(-1, 15)
    assert p1_exact_val(6) == Fraction(-1, 99)
    assert t1["w2_exact_dual_psd"] is True


def test_04_main_thm2_p14_licq(report: dict[str, Any]) -> None:
    """Verify Main Theorem 2: P14 LICQ two-sided bounds and eps=1/2 exact certificates."""
    t2 = report["checks"]["MainThm2_P14_LICQ"]
    assert t2["status"] == "PASS" and t2["passed"] is True
    assert len(t2["eps_samples"]) == 4
    assert t2["eps_samples"][0]["upper_deg"] == 12
    assert t2["eps_half_in_trunc_qm_12"] is True
    assert t2["eps_half_not_in_trunc_qm_4_s0_neg1"] == "-4/3"


def test_05_main_thm3a_sosc_motzkin_robinson(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3A: k=1 worst-case SOS, Robinson reduction, and kappa_M/kappa_R."""
    t3a = report["checks"]["MainThm3A_P10_P11_SOSC"]
    assert t3a["status"] == "PASS" and t3a["passed"] is True
    assert t3a["k1_sos_residual"] == "0"
    assert t3a["robinson_reduction_residual"] == "0"
    assert t3a["kappa_M_half"] == "177/16"
    assert t3a["kappa_R_half"] == "345/8"


def test_06_main_thm3b_p13_sc_zero_log(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3B: P13 exact bivariate identity and kappa_BHC(1/2) = 8."""
    t3b = report["checks"]["MainThm3B_P13_SC_ZeroLog"]
    assert t3b["status"] == "PASS" and t3b["passed"] is True
    assert len(t3b["cases"]) == 2
    assert all(c["m"] == 3 and c["residual"] == "0" for c in t3b["cases"])
    assert t3b["kappa_BHC_half"] == "8"
    assert t3b["quarter_disk_lift_residual"] == "0"


def test_07_main_thm4a_p12_netzer(report: dict[str, Any]) -> None:
    """Verify Main Theorem 4A: P12 kappa_BHC = eps^-3 and lower-bound rational checks."""
    t4a = report["checks"]["MainThm4A_P12_Netzer"]
    assert t4a["status"] == "PASS" and t4a["passed"] is True
    assert t4a["cosh2_rational_ub_lt_43_11"] is True
    by_eps = {row["eps"]: row for row in t4a["samples"]}
    assert by_eps["1/6"]["kappa_BHC"] == "216"
    assert by_eps["1/8"]["kappa_BHC"] == "512"


def test_08_main_thm4b_p5_p6_transverse(report: dict[str, Any]) -> None:
    """Verify Main Theorem 4B: Q(sqrt(2)) P5 w=2 & P6 w=3 and P6 even w=4 strict separation."""
    t4b = report["checks"]["MainThm4B_P5_P6_Transverse"]
    assert t4b["status"] == "PASS" and t4b["passed"] is True
    assert p5_eq9_val(2) == QSqrt2.of(Fraction(7, 2), Fraction(-5, 2))
    assert p6_eq10_odd_val(3) == QSqrt2.of(Fraction(7, 8), Fraction(-5, 8))
    assert p6_eq10_even_val(4) == QSqrt2.of(Fraction(-13, 784), Fraction(17, 1568))
    assert t4b["p5_w2_dual_blocks_psd"] == 5
    assert t4b["p6_w3_dual_blocks_psd"] == 12
    assert t4b["p6_w4_dual_val"] == "-210177/142281685"
    assert t4b["p6_w4_strictly_pd_blocks"] == 12
    assert t4b["p6_w4_strict_separation_squared"] is True


def test_09_nonvacuity_and_cli_smoke(report: dict[str, Any]) -> None:
    """Verify NV1-NV5 non-vacuity, max_abs_error == 0, and CLI JSON entrypoint."""
    assert report["status"] == "PASS" and report["passed"] is True
    assert report["max_abs_error"] == "0"
    assert report["fast_checks_passed"] == 7 and report["fast_checks_total"] == 7

    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, str(VERIFY_DIR / "verify_putinar_degree.py")],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        env=env,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    cli = json.loads(proc.stdout)
    assert cli["status"] == "PASS" and cli["max_abs_error"] == "0"
