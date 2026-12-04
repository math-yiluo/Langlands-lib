# The σ-stable weak lift of a cuspidal representation with two split supercuspidal places (proof)

Module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftProof`, namespace
`Langlands.TraceFormula`. The theorem

- `cuspidalCyclicStableWeakLift : CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}`

proves the proposition stated in `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement`,
with its three universe parameters and for every cyclic degree `l ≠ 1`. It uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`. The module declares no instances and no other
declarations.

[Target statement](CuspidalCyclicStableWeakLiftStatement.md)

## Proof

The proof is one application of the gluing reduction

- `cuspidalCyclicStableWeakLiftReduction : CuspidalCyclicStableWeakLiftReductionStatement.{u, uV, uW}`
  (module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReduction`), the implication
  `CuspidalEulerConstituentRecoveryStatement.{u, uW} →
  CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW} →
  CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}`,

to its two premises:

1. Euler constituent recovery over number fields in `Type u` with presentation carriers in
   `Type uW`, the third conjunct `.2.2` of
   `Langlands.Automorphic.Unramified.cuspidalSpectralRigidity.{u, uW} :
   CuspidalSpectralRigidityStatement.{u, uW}` (module
   `Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof`). It is used for the upper
   field `L`, whose presentations have carriers in `Type uW`.
2. The σ-stable weak lift at one finite place,
   `cuspidalCyclicStableWeakLiftAtPlace : CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW}`
   (module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceProof`). For each finite
   place `v` of `K` it gives a σ-stable weak lift with the local property at `v`, obtained from a
   comparison of trace formulas at a finite level chosen according to `v` and containing the two
   split supercuspidal places. The Markdown of that module describes the comparison.

The reduction constructs, from the lifts for the various places `v` of `K`, one cuspidal
realization `T` over `L` and one spectral presentation of `T` with all seven clauses: Euler
recovery shows that all these lifts present the same cuspidal class, their local components
at every place of `L` are then equivalent, and a change of reference vectors gives the Satake
parameters required in clause 3. The Markdown of the reduction module describes these steps.

## Relation to the literature

The statement adapts Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Chapter 1, §6.3 (the lift direction of the comparison in (6.2)–(6.3),
printed pp. 54–56); see the section "Provenance" of the statement's Markdown. Arthur and Clozel
obtain the lift by one comparison of trace formulas with a set of places fixed in advance. Here
the comparison is made separately for each finite place `v`, which gives the local properties at
`v` (`CuspidalCyclicStableWeakLiftAtPlaceStatement`). Strong multiplicity one, through Euler
constituent recovery (Jacquet–Shalika, *On Euler products and the classification of automorphic
forms II*, Amer. J. Math. 103 (1981), Theorem 4.4), identifies the resulting representations.
