# Čech cohomology of an acyclic open covering

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.AcyclicCovering`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (X, 𝒪) be a ringed space, U ⊆ X open and (U_i)_{i ∈ I} a family of opens with U = ⋃ U_i, the space, the rings, the modules and the index type I all in one universe. For a sheaf of 𝒪-modules F, the file proves that the comparison maps of `ComparisonToDerivedSections` are isomorphisms when F is acyclic on the finite intersections of the covering.

## Main results

The acyclicity hypothesis (`hac`, `hacyclic`) asks, for every r ∈ ℕ, every tuple s : Fin (r + 1) → I and every m > 0, that the m-th right derived functor of `SheafOfModules.evaluation` at V = U_{s 0} ∩ … ∩ U_{s r}, the sections over V as 𝒪(V)-modules, vanish on F: Hᵐ(V, F) = 0.

- `isIso_cechCohomologyToCohomology_app` (Tag 01ET): for every p ∈ ℕ the map Ȟᵖ((U_i), F) → Hᵖ(U, F) of `cechCohomologyToCohomology` at F is an isomorphism of 𝒪(U)-modules.
- `isIso_cechToDerivedGlobalSections_app`: the morphism Č•((U_i), F) → RΓ(U, F) of `cechToDerivedGlobalSections` in D⁺(𝒪(U)) is an isomorphism at F; the first result follows by taking cohomology.
- `isIso_cechComparison` and `quasiIso_cechBetaRes`: the same at any injective resolution F → J•, where the augmentation β : Č•((U_i), F) → Tot(Č•((U_i), J•)) is a quasi-isomorphism.

These results also take the instances `HasSheafify` and `WEqualsLocallyBijective` for sheaves of abelian groups on X.

## Proof

The comparison is Q(β) followed by Q(α)⁻¹ and by the identification of Γ(U, J•) with RΓ(U, F); the last two factors are isomorphisms for every covering, so only β uses the hypothesis. `hypotheses_cechBetaRow` checks the hypotheses of the double complex lemma of Tag 0133 (`StacksDraft.TotalComplexQuasiIso`) for the flipped Čech bicomplex of J• with the augmentation `cechBetaRow`, and `cechBetaRes_eq` identifies β with the resulting comparison map. The row in Čech degree n is J• under the functor of Čech n-cochains `cechTermFunctor`, which `cechTermFunctorIso` writes as the product over the tuples x : Fin (n + 1) → I of the functors `overSectionsFunctor` of sections over U_x, made 𝒪(U)-modules by restriction of scalars (`overSectionsFunctorIso`). Each factor is exact away from degree 0 by acyclicity (`exactAt_overSections_cochainComplex`), and products of modules are exact, which gives `exactAt_cechBicomplexFlip_X`. The kernel clause `inducesIsoKernel_cechBetaRow` needs only that the Čech cochain functor preserves finite limits (`preservesFiniteLimits_cechTermFunctor`, resting on `preservesFiniteLimits_restrictScalars`).

## Watch for

- Acyclicity is asked of the derived functors of sections as 𝒪(V)-modules, and over all tuples, repeated indices included; the Čech complex is the one of all tuples, not only of increasing ones.
- The main theorem is stated for p ∈ ℕ, although `cechCohomologyToCohomology` is defined for every p ∈ ℤ.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ET](https://stacks.math.columbia.edu/tag/01ET) | `isIso_cechCohomologyToCohomology_app` | the comparison of Tag 01EQ is an isomorphism in every degree |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/AcyclicCovering.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechAcyclic.additive_overSectionsFunctor`, `Stacks.Cohomology.CechAcyclic.additive_sectionsPresheafFunctor`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
