# The universal zero scheme of a linear system

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFamilyDivisors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Bertini.baseRingHom` is the ring map `k → Γ(X, ⊤)` induced by a morphism `X ⟶ Spec k`, and `Stacks.Bertini.globalSections` makes `Γ(L, ⊤)` a `k`-module by restricting scalars along it.

The structure `FamilyDivisors` fixes a field `k`, a scheme `X` with `toBase : X ⟶ Spec k`, an invertible module `L`, a finite-dimensional `k`-vector space `V` with a basis `v₁, …, v_r` indexed by `Fin (finrank k V)`, and a `k`-linear map `ψ : V → Γ(X, L)`; `sectionOf v` is `ψ(v)`. On the parameter space `𝔸(basisIndex; X)`, where `basisIndex` is the basis index lifted to the universe of `X`, `universalSection` is `Σᵢ xᵢ ψ(vᵢ)`, with `xᵢ` the coordinate functions and `ψ(vᵢ)` pulled back along the projection to `X`, and `universalDivisor` is its zero scheme. For a field extension `K/k` and a tuple `a : Fin r → K`, `specializedSection` is `Σᵢ aᵢ ψ(vᵢ)` on the base change `baseChange K = X ×_k K`, and `specializedDivisor` is its zero scheme.

`specializedDivisor_eq_comap` proves that this ideal sheaf is the inverse image (`IdealSheafData.comap`) of `universalDivisor` along `fibreParameterMap K a`, the morphism over `X` that sends `xᵢ` to `aᵢ`. It is an instance of `zeroScheme_sum_smul_comap`: if `f : B ⟶ A` lies over `Y` and carries coefficients `cᵢ` to `rᵢ`, the zero scheme of `Σᵢ rᵢ sᵢ` on `B` is the inverse image along `f` of that of `Σᵢ cᵢ sᵢ` on `A`, the sections `sᵢ` of `L` being pulled back. That lemma combines the base change of a zero scheme with its invariance under the isomorphism comparing iterated pullbacks.

`ForGeneral P` asks for one nonempty open `U` of `𝔸(basisIndex; Spec k)` such that, for every field extension `K/k` in the universe of `X` and every tuple `a` whose `K`-point `parameterPoint a` lands in `U`, `P` holds at the vector `Σᵢ vᵢ ⊗ aᵢ` of `V ⊗_k K`.

Nothing requires `ψ` to be injective, and the zero schemes are ideal sheaves; nothing here says they are effective Cartier divisors.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G47](https://stacks.math.columbia.edu/tag/0G47) | `FamilyDivisors` | the standing situation |
| [0G47](https://stacks.math.columbia.edu/tag/0G47) | `universalSection` | the universal section |
| [0G47](https://stacks.math.columbia.edu/tag/0G47) | `universalDivisor` | the universal divisor |
| [0G47](https://stacks.math.columbia.edu/tag/0G47) | `specializedSection` | the section attached to a vector over an extension field |
| [0G47](https://stacks.math.columbia.edu/tag/0G47) | `specializedDivisor` | the divisor attached to a vector over an extension field |
| [0G47](https://stacks.math.columbia.edu/tag/0G47) | `specializedDivisor_eq_comap` | the fibre of the universal divisor |
| [0G47](https://stacks.math.columbia.edu/tag/0G47) | `ForGeneral` | holding for general vectors |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.2.5 | `globalSections` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFamilyDivisors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
