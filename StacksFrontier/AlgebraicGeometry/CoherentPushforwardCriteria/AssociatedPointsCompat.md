# Detecting monomorphisms at associated points

Module `StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.AssociatedPointsCompat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-coherent modules F and G on a locally Noetherian scheme, `mono_of_stalk_injective_on_associatedPoints` shows that a map f : F ⟶ G is a monomorphism if it is injective on the stalk at each associated point of F ([Stacks, Tag 0AVL](https://stacks.math.columbia.edu/tag/0AVL)). The hypothesis is written as a disjunction at each point: injectivity of the stalk map or nonmembership in `associatedPoints F`, the set of associated points of Tag 02OJ. The proof applies the imported `Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints`, whose set of associated points is the same by unfolding. Injectivity at all points is not an input.

The module docstring also announces the equality of the two sets of associated points as a lemma; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentPushforwardCriteria/AssociatedPointsCompat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Divisors.associatedPoints_eq_associatedPointsMono`, `Stacks.Divisors.isAssociatedPoint_iff_associatedPointsMono`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
