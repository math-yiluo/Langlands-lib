# Comparing constructions of morphisms of Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

When a graded homomorphism has full domain of definition and satisfies the required containment of irrelevant ideals, `mapHomOfTop_eq_map` shows that the morphism glued on standard opens agrees with the Proj map constructed from irrelevant ideals. Equality is checked on the standard opens D₊(ψ f) of the source, for f homogeneous of positive degree, which cover it when the domain is full (`hom_ext_of_mapDomain_eq_top`).

Localization at a degree-zero element gives the containment (`irrelevant_le_map_of_isLocalizationAway`, and `irrelevant_le_map_res` for principal-open restrictions of a quasi-coherent graded algebra), hence `resMap_eq_map`; `transition_eq_map` is the same agreement for any transition satisfying both hypotheses. When the analogous domain and irrelevant-ideal hypotheses hold for nested affine opens, `transition_comp` proves composition of their transition maps. It does not assert compatibility on the twisting sheaves. The module docstring also lists a transitivity lemma for the transitions along basic open inclusions; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProj.GradedAlgebra.resMap_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
