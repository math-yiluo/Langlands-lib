# The geometric affine case of flattening at fixed generic rank

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupIntegralFibresGeometric`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_idealSheafData_forall_blowUp_exists_free_of_rank` is the scheme-level form of Tag 0810. Let S be affine, s ∈ Γ(S, ⊤), r ∈ ℕ, and f : X → S affine, flat, of finite presentation, with geometrically integral fibres. Let F be a quasi-coherent module of finite type on X, of finite presentation on f⁻¹(D(s)), whose stalk at every point x that is generic in its fibre and lies over D(s) is free of rank r over 𝒪_{X,x}. Then there is an ideal sheaf ℐ on S whose ideal of global sections is finitely generated and whose support is the complement of D(s), such that over every point z of the blowup of S along ℐ some point of X ×_S Bl_ℐ(S) lies above z and has an open neighbourhood on which the strict transform of F is free of rank r. Freeness on the whole base change is not asserted.

The proof turns the hypotheses into those of the ring-level result `exists_fg_ideal_forall_blowup_chart_exists_away_basis` for Γ(S, ⊤) → Γ(X, ⊤) and Γ(F, ⊤), takes ℐ to be the ideal sheaf of the ideal that result produces, and transports its chartwise conclusion back to sheaves. Two lemmas of the file do the translation:

- `AlgebraicGeometry.nonempty_free_localizedModule_of_stalk_rank`: for S and X affine and f flat, the generic point of the fibre over a prime p of Γ(S, ⊤) is the point of the extended prime p·Γ(X, ⊤), so the stalk hypothesis gives freeness of rank r of Γ(F, ⊤) localized at p·Γ(X, ⊤), for p not containing s and p·Γ(X, ⊤) prime.
- `AlgebraicGeometry.exists_free_open_of_chart_at`: for X affine mapping into an affine open U of S, a ∈ ℐ(U), and Γ(X, ⊤) flat over Γ(S, U) with geometrically integral fibres, if for every prime of the affine blowup algebra the torsion quotient of the base-changed module becomes free of rank r after inverting some element outside the extended prime, then every point of the chart at a has a point of the base change above it with a neighbourhood on which the strict transform of F is free of rank r. The extended prime is prime by `Ideal.isPrime_map_comap_includeRight`, and the chart comparisons of the blowup turn localized freeness of sections into a trivialization on a basic open.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0810](https://stacks.math.columbia.edu/tag/0810) | `exists_idealSheafData_forall_blowUp_exists_free_of_rank` | the scheme-level form |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresGeometric.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
