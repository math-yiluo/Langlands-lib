# Augmentations of injective resolutions and naturality of derived comparisons

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.QuasiIsoToDerivedCechCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds the homological lemmas and the Čech pieces from which the comparison of a Čech complex with derived sections is built, at an injective resolution.

## Main definitions and results

On injective resolutions F → J• in an abelian category:

- `resolutionAug J`: the augmentation F → J⁰ in integer degrees, killed by d : J⁰ → J¹ (`resolutionAug_comp_d`); by `isIso_kernelLift_resolutionAug` it identifies F with ker(J⁰ → J¹).
- `resolutionMap f I J`: for f : M → N and injective resolutions I• of M and J• of N, the map I• → J• given by `InjectiveResolution.desc`, extended by zero to ℤ. `ι'_comp_resolutionMap` and `resolutionAug_naturality` show that it commutes with the augmentations on the nose, not only up to homotopy.
- `isIso_kernelLift_of_mono_of_exact`: for a monomorphism f : T → A and g : A → A' with T → A → A' exact, T is the kernel of g. `isIso_kernelLift_of_quasiIso_single`: if ψ : F[0] → K is a quasi-isomorphism, K⁻¹ = 0 and ξ : F → K⁰ is the degree-0 component of ψ, then ξ identifies F with ker(d⁰).

For f : M → N in an abelian category A with a derived category, and a map of injective resolutions I• → J• compatible with the augmentations:

- `resolutionDerivedIso_naturality`: the isomorphism M[0] ≅ I• in D⁺(A) is natural.
- `derivedPlusResolutionIso_naturality` and `resolutionDerivedComparison_naturality`: for an additive functor Φ : A → B to an abelian category with a derived category, A having enough injectives, the isomorphism RΦ(M) ≅ Φ(I•) is natural, in D⁺(B) and in D(B). They rest on `inv_unit_naturality`, the naturality of the inverse of the unit of RΦ on D⁺ where the unit is invertible.

For presheaves of 𝒪-modules and an open covering 𝒰 of an open U ⊆ X:

- `cechZeroInclusion_naturality`: the inclusion Ȟ⁰(𝒰, F) → Č⁰(𝒰, F) is natural in F, a case of `extendZeroInclusion_naturality` for ℕ-graded complexes.
- `cechAlphaRow K`: for a ℤ-graded complex K• of presheaves of modules, the map from Ȟ⁰(𝒰, K•) to the row of Čech degree 0 of `cechBicomplex K`, given termwise by `cechZeroInclusion`.
- `cechTermFunctor i`: the functor of Čech i-cochains. `extendXIso_naturality` is the naturality of the identification of a complex extended by zero from ℕ to ℤ with the original one in degrees from ℕ.

`comp_iso_inv_eq` and `comp_inv_eq_inv_comp` turn a commutative square with invertible sides into one with their inverses.

## Watch for

The module docstring announces the two augmentations α and β into the total Čech complex, their quasi-isomorphy, the comparison at a resolution and the functorial quasi-isomorphism of Tag 01EN; the file holds none of them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 VIII 1.4 | `ι'_comp_resolutionMap` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/QuasiIsoToDerivedCechCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 80 declarations of the source file 21 are kept. The 59 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
