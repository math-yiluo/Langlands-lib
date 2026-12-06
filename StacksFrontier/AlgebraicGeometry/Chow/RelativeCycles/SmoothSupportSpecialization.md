# Dimension of a scheme smooth of fixed relative dimension over a field

Module `StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k and a morphism `p : Y ⟶ Spec k` smooth of relative dimension n, `topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field` (Stacks 0B9D) shows that the topological Krull dimension of Y at every point is n. The fibre of p over the single point of Spec k is homeomorphic to Y, and the fibre dimension of a morphism smooth of relative dimension n is n at every point. For nonempty Y, `topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field` obtains the global dimension n as the supremum of the local dimensions.

If Y is integral, `relativeDimension_genericPoint_of_smoothOfRelativeDimension` shows that the relative dimension of p at the generic point of Y, for the Chow situation `fieldChowSituation k`, is n; over a field this relative dimension equals the topological Krull dimension of the integral scheme.

The module docstring also announces Lemma 0H5B, that the support of a relative r-cycle on X/S is open and closed when S is locally Noetherian and X → S is smooth of relative dimension r, together with the regularity of a scheme smooth over a regular ring, results on connected components of normal locally Noetherian schemes and on restricting families of cycles to open subschemes; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/SmoothSupportSpecialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 3 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 7 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
