# A model criterion for derived-Hom base change

Module `StacksFrontier.Homology.HomComplex.RHom.BaseChange.ModelCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are private lemmas and constructions for a map of commutative rings `f : R →+* A`, used to prove that the derived-Hom base-change map `derivedHomBaseChange` is invertible.

- `isIso_derivedHomBaseChange_iff_model`: for any left derived extension functor `F` with its comparison, and `K`, `M` in D(R), `derivedHomBaseChange f F α K M` is an isomorphism iff the unit comparison of the model construction over the lifted rings `ULift R → ULift A` (transpose of the unit followed by `modelRestrictScalarsNatIso`) is one at the transported `K` and `M`. The proof transports along the scalar equivalences `scalarEquivalence`.
- Localized tensor–Hom identities, in rings and modules of one universe: `Q_map_eq_of_uncurry` (for K-flat `K` and K-injective `I`, two maps into Hom•(K, I) agree in D(R) if their uncurryings do), `uncurry_tensor_theta` (uncurrying the tensor–Hom map `theta` gives associativity followed by evaluation), and `tensor_hom_action_localized` (a map into a Hom complex compatible with actions stays so after a K-injective replacement of the target, in D(R)).
- On Hom complexes: `homComplexScalarAdjunction_counit`, `homComplexScalarAdjunction_linear` (the scalar adjunction on Hom complexes intertwines the actions of A, from the projection identity `homComplexBaseChange_projection`) and `homComplexChangeOfRingsMap_postcomp` (the change-of-rings map is the scalar adjunction followed by postcomposition).
- `scalarAdjunctionWithUnitComparison` chooses the derived extension–restriction adjunction with its unit given by the unit on complexes; `sliceIso` restricts an isomorphism of bifunctors to one variable; `extensionRestrictionResolutionIso_action` and `projectionAction_resolution` compute the restricted derived counit and the projection-formula action, on a K-flat resolution `P` of A, as the scalar action on complexes.

None of these is a sufficient condition for base change by itself. The module docstring also announces a compatibility of the change-of-rings comparison with uncurrying and a reduction to a unit comparison over the original rings; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 11 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
