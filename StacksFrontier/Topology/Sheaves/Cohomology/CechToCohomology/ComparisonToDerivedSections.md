# The map from Čech cohomology to cohomology for sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.ComparisonToDerivedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (X, 𝒪) be a ringed space, U ⊆ X open and (U_i)_{i ∈ I} a family of opens with U = ⋃ U_i, everything in one universe. For a sheaf of 𝒪-modules F the file constructs the canonical morphism Č•((U_i), F) → RΓ(U, F) in the bounded-below derived category D⁺(𝒪(U)), natural in F, and the maps Ȟᵖ((U_i), F) → Hᵖ(U, F).

## Main definitions and results

- `cechComplexNatFunctor`, `cechComplexIntFunctor`, `cechComplexPlusFunctor`: the Čech complex, taken in the slice over U so that its terms are 𝒪(U)-modules, in degrees ℕ, extended by zero to ℤ, and as a bounded-below complex. `cechAugmentationInt` is the restriction Γ(U, F) → Č⁰.
- `cechBicomplex J`: for a ℤ-graded complex J• of sheaves of modules, the double complex with (q, p) term the Čech p-cochains of J^q; it has a total complex when J• lives in degrees ≥ 0 (`hasTotal_cechBicomplex`).
- `cechAlpha`, α : Γ(U, J•) → Tot into the (q, 0) corner, and `cechBeta`, β : Č•(F) → Tot into the (0, p) corner for a map ξ : F → J⁰ killed by d : J⁰ → J¹. For J• in degrees ≥ 0 with all J^q injective, α is a quasi-isomorphism (`quasiIso_cechAlpha`).
- `derivedGlobalSectionsFunctor`: RΓ(U, −), the bounded-below right derived functor of `SheafOfModules.evaluation`. For an injective resolution F → J•, `injectiveResolutionToDerivedGlobalSections` is an isomorphism Γ(U, J•) ≅ RΓ(U, F) in the derived category.
- `cechComparison J` = Q(α)⁻¹ ∘ Q(β) followed by that isomorphism; `cechComparison_naturality` makes it natural for f : F → G and any resolutions of F and G.
- `cechToDerivedGlobalSections` (Tag 01EQ): the natural transformation Č•((U_i), −) → RΓ(U, −), built at `InjectiveResolution.of F`; `cechCohomologyToCohomology p` is its image under Hᵖ, p ∈ ℤ.

The derived part assumes `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X and `EnoughInjectives` for sheaves of 𝒪-modules.

## Proof

α is a quasi-isomorphism by the double complex lemma of Tag 0133 (`hypotheses_cechAlphaRow`): the augmented Čech complex of each J^q is exact (Tag 01EP), in degree 0 because J^q is a sheaf (`inducesIsoKernel_cechAlphaRow`) and in positive degrees because J^q is injective (`exactAt_cechBicomplex_X`). Naturality of α, β (`cechAlpha_comp_cechTotalMap`, `cechBeta_comp_cechTotalMap`) and of the identification with derived sections gives `cechComparison_naturality`; that identification is the inverse of `resolutionDerivedComparison` (`injectiveResolutionToDerivedGlobalSections_eq`).

## Watch for

- β is only a morphism of complexes; the transformation is not claimed to be an isomorphism.
- Independence of the resolution is not a separate lemma: it is `cechComparison_naturality` for f the identity.
- The Čech complex uses all tuples of indices. In degree 0 the restriction passes once, in `cechDegreeZeroRestriction`, between two 𝒪(U)-module structures: sections at the terminal object of the slice and `SheafOfModules.evaluation`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01EQ](https://stacks.math.columbia.edu/tag/01EQ) | `cechToDerivedGlobalSections` | the derived transformation |
| [01EQ](https://stacks.math.columbia.edu/tag/01EQ) | `cechCohomologyToCohomology` | the induced cohomology maps |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.1.2 | `cechToDerivedGlobalSections` | A-linear Č^p → H^p maps |
| EGA | 0 12.1.2 | `cechCohomologyToCohomology` | A-linear Ȟ^p → H^p |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/ComparisonToDerivedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 71 declarations of the source file 56 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
