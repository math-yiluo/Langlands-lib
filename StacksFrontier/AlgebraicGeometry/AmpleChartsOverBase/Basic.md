# Affine charts of an ample invertible module over a base

Module `StacksFrontier.AlgebraicGeometry.AmpleChartsOverBase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L` be an ample invertible module on `X` and `f : X ⟶ S` a morphism of schemes. By `exists_pos_affine_nvOpen_le_preimage`, every point `x` lies in an affine nonvanishing open `X_s` of a global section `s` of `L ^⊗ n` with `n ≥ 1`, such that `X_s ⊆ f⁻¹(V)` for an affine open `V` of `S`: first choose an affine `V ∋ f(x)`, then use that the affine nonvanishing opens form a basis of `X`.

`exists_generating_family_over_of_isAmple` gives `N ≥ 1` and global sections `s₀, …, sₙ` of `L ^⊗ N` that generate every stalk, whose nonvanishing opens are affine and each lie in the preimage of an affine open of `S`. Quasi-compactness of `X` gives a finite subcover; raising sections to powers puts them in one common degree without changing their nonvanishing opens; the last index carries the zero section, whose nonvanishing open is empty. If `f` is locally of finite type, `exists_generating_family_finiteType_of_isAmple` adds that each ring map `𝒪_S(Vᵢ) → 𝒪_X(X_{sᵢ})` (`f.appLE`) is of finite type, by Mathlib's `HasRingHomProperty.appLE`.

This supplies the chart refinement and finite-type input in the proof of [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS), not an immersion into projective space. The morphism to `ℙⁿ_S` defined by the family, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleChartsOverBase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmpleChartsOverBase.exists_generating_hom_over_of_isAmple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
