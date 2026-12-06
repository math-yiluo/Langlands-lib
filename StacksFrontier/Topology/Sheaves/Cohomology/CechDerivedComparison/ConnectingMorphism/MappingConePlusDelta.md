# The comparison of an object with its extended injective resolution

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechDerivedComparison.ConnectingMorphism.MappingConePlusDelta`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category (with a derived category where one is used), M an object of A and I an injective resolution of M. `resolutionSingleHom I` (imported) is the map from M placed in degree 0 to the complex I extended by zero to ℤ, and `resolutionDerivedIso I` is the isomorphism M[0] ≅ I in D⁺(A). The file proves identities between these comparisons.

- `Q_map_resolutionSingleHom`: in the unbounded derived category, the image of `resolutionDerivedIso I` under `DerivedCategory.Plus.ι`, followed by `DerivedCategory.quotientCompQhIso`, is the image under `DerivedCategory.Q` of `resolutionSingleHom I`. The proof writes `resolutionDerivedIso I` as a composite of three factors (`resolutionDerivedIso_hom_eq'`) and compares each with its unbounded counterpart.
- `resolutionSingleHom_naturality`: for injective resolutions I of M and J of N, a morphism φ : M → N and a morphism ψ of the resolutions compatible with φ and the augmentations, φ[0] followed by `resolutionSingleHom J` equals `resolutionSingleHom I` followed by the extension of ψ.
- `ι_map_singlePlusToCochainQuotientIso`: the isomorphism `singlePlusToCochainQuotientIso` between the two constructions of M[0] in the bounded below homotopy category becomes, in the unbounded homotopy category, Mathlib's `HomotopyCategory.singleFunctorPostcompQuotientIso`.
- `map_fullyFaithfulCancelRight_hom_app`: for a fully faithful H and an isomorphism F ⋙ H ≅ G ⋙ H, H maps the components of the cancelled isomorphism F ≅ G to those of the given one.

The module docstring describes the compatibility of a connecting morphism with the right derived functor RF; the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 5 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 15 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
