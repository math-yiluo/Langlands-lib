# Agreement of comparisons between tensor-power families

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjTheta.PowerCompareAgreement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a site admitting weak abelian-group sheafification and with local equivalences detected by local bijectivity. For O-modules `F, G`, `tensorIso_hom_eq` expresses the localized tensor comparison using the inverse sheafification counits and the tensor–sheafification comparison. That expression also computes the other tensor identification, giving `tensorIso_eq_tensorObjIso`.

For invertible L, `powIso_succ` and `tensorPowerCompare_succ` express the comparison from iterated powers to integer powers in degree `k + 1` by right tensoring the degree-k comparison with L and applying the tensor and successor identifications. `powIso_eq_tensorPowerCompare` proves equality in every nonnegative degree by induction, using the comparison equality above and the agreement of the successor isomorphisms. The two comparisons agree as isomorphisms, not just on isomorphism classes of objects.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjTheta/PowerCompareAgreement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
