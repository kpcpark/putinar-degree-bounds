import PutinarDegree.Statement
import PutinarDegree.Base
import PutinarDegree.Lukacs
import PutinarDegree.Chebyshev
import PutinarDegree.P1P2
import PutinarDegree.P14
import PutinarDegree.MotzkinRobinsonUpper
import PutinarDegree.MotzkinRobinson
import PutinarDegree.P13
import PutinarDegree.P12AndTransverse
import PutinarDegree.TransverseDual
import PutinarDegree.Master

/-!
# PutinarDegree

Thin zero-declaration root barrel importing all 12 acyclic Lean 4.36.0 modules for
*Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar's Positivstellensatz*
(`arXiv:2612.07255v1`).
All proof-free definitions and top-level `: Prop` specifications live in
`PutinarDegree/Statement.lean`, and all top-level proofs are assembled in
`PutinarDegree/Master.lean` (`putinarDegree_headline`).
-/
