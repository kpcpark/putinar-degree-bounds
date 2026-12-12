module

public import PutinarDegree.Statement
public import PutinarDegree.Base
public import PutinarDegree.Lukacs
public import PutinarDegree.Chebyshev
public import PutinarDegree.P1P2
public import PutinarDegree.P14
public import PutinarDegree.MotzkinRobinsonUpper
public import PutinarDegree.MotzkinRobinson
public import PutinarDegree.P13
public import PutinarDegree.P12AndTransverse
public import PutinarDegree.TransverseDual
public import PutinarDegree.Master

/-!
# PutinarDegree

Thin zero-declaration root barrel importing all 12 acyclic Lean 4.36.0 modules for
*Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz*
(`arXiv:2612.07255v1`).
All proof-free definitions and top-level `: Prop` specifications live in
`PutinarDegree/Statement.lean`, and all top-level proofs are assembled in
`PutinarDegree/Master.lean` (`putinarDegree_headline`).
-/
