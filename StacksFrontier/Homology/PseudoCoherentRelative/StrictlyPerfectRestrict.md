# Restricting strictly perfect approximations along an open immersion

Module `StacksFrontier.Homology.PseudoCoherentRelative.StrictlyPerfectRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be an open immersion of schemes. `isStrictlyPerfect_restrictFunctor`: degreewise restriction along `f` sends a strictly perfect complex (Stacks 08C4) of `𝒪_Y`-modules to a strictly perfect complex of `𝒪_X`-modules; it is the imported `StrictlyPerfect.isStrictlyPerfect_map`, applied with the additivity of `restrictFunctor f` and the isomorphism `restrictUnitIso f` of the restricted structure sheaf with the structure sheaf. `isIso_homologyMap_restrictFunctor` and `epi_homologyMap_restrictFunctor`: since restriction is exact, it preserves a cochain map being an isomorphism, resp. an epimorphism, on cohomology in a given degree. Combining these, `exists_approximation_restrictFunctor`: if `α : P ⟶ A` from a strictly perfect `P` is an isomorphism on cohomology above m and an epimorphism in degree m, and the restriction of `A` is isomorphic to a complex `B`, then `B` receives such a map from a strictly perfect complex, namely the restriction of `P` composed with the isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/StrictlyPerfectRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
