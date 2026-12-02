# Coefficients of an irreducible unitary representation through one local occurrence

In the setting below, suppose an irreducible admissible representation `ρ` of `Gv` occurs in `π`.
If `y` and `z` are each fixed by an open subgroup of `Gv` under `π ∘ ι`, then
`g ↦ ⟪y, π (ι g) z⟫` belongs to the span of the coefficients of `ρ` with smooth vectors and
smooth functionals. The module `Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients`
contains three theorems and one definition, all derived from the Library results named below.

## Setting

`A` is a group, `E` a complex Hilbert space and `π : A →* (E →L[ℂ] E)` an action that preserves
inner products and has no closed invariant subspaces other than `⊥` and `⊤`. `Gv` is a
Hausdorff, locally compact, totally disconnected, second countable topological group with its
Borel σ-algebra, and `ι : Gv →* A` a homomorphism such that

* every `a ∈ A` is `ι y * c` with `c` commuting with every `ι y'` (`hsplit`), and
* the orbit maps `y ↦ π (ι y) x` are continuous (`hcont`).

`ρ` is a representation of `Gv` on a complex vector space `V`. This is the setting of
`exists_occurrence_decomposition` in `Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction`.

## Declarations

| Declaration | Kind |
| --- | --- |
| `Langlands.GodementJacquet.biSmoothMatrixCoefficients_comp` | theorem |
| `Langlands.TraceFormula.IsotypicTrace.hasSum_starProjection_of_isHilbertSum` | theorem |
| `Langlands.TraceFormula.IsotypicTrace.occurrenceForm` | definition |
| `Langlands.TraceFormula.IsotypicTrace.inner_mem_biSmoothMatrixCoefficients` | theorem |

- `biSmoothMatrixCoefficients_comp`: for an isomorphism of topological groups `e : H ≃ₜ* G`, a
  representation `ρ` of `G` and `f ∈ biSmoothMatrixCoefficients ρ`, the function `h ↦ f (e h)`
  is in `biSmoothMatrixCoefficients (ρ.comp e.toMonoidHom)`. Here `biSmoothMatrixCoefficients ρ`
  (module `Langlands.Representation.GodementJacquet.Zeta`) is the complex span of the
  coefficients `g ↦ ℓ (ρ g v)` with `ℓ` a smooth linear form and `v` a smooth vector.
  Proof: the composition `f ↦ f ∘ e` is linear (`LinearMap.funLeft`), so it suffices to treat a
  generator `g ↦ ℓ (ρ g v)`. Its composition with `e` is the coefficient of `ρ ∘ e` for the same
  `ℓ` and `v`, which are smooth for `ρ ∘ e` by `isSmoothVector_dual_comp_continuousMulEquiv_iff`
  and `isSmoothVector_comp_continuousMulEquiv_iff`
  (module `Langlands.Representation.Smooth.Transfer.GroupEquivalence`).
- `hasSum_starProjection_of_isHilbertSum`: if the complete subspaces `W i` of a Hilbert space
  form an internal Hilbert sum (`IsHilbertSum`), then every `x` is the sum of its orthogonal
  projections `(W i).starProjection x`. Proof: `x` is the sum of the components
  `hW.linearIsometryEquiv x i` (Mathlib's `IsHilbertSum.hasSum_linearIsometryEquiv_symm`).
  Applying the continuous projection to `W i` to this sum gives a sum whose only nonzero term is
  the `i`-th component, by orthogonality of the family, so that component is the projection.
- `occurrenceForm`: for an injective linear map `j : V → E` with `j (ρ g v) = σ g (j v)`, where
  `σ : Gv →* (E →L[ℂ] E)` preserves inner products, the invariant positive form
  `(u, v) ↦ ⟪j u, j v⟫` on `V` (`InvariantPositiveForm ρ`, module
  `Langlands.Representation.Unitary.Basic`). Definiteness is the injectivity of `j`; invariance
  is the equivariance of `j` and the unitarity of `σ`.
- `inner_mem_biSmoothMatrixCoefficients`: in the setting above, let `ρ` be admissible and
  irreducible, and let `j₀ : V →ₗ[ℂ] E` be nonzero with `j₀ (ρ g v) = π (ι g) (j₀ v)`. Let
  `y`, `z ∈ E` be fixed by `π (ι k)` for `k` in open subgroups `Ky`, `Kz` of `Gv`. Then the
  function `g ↦ ⟪y, π (ι g) z⟫` on `Gv` is in `biSmoothMatrixCoefficients ρ`.

## Proof of `inner_mem_biSmoothMatrixCoefficients`

Write `σ = π ∘ ι` and `K = Ky ⊓ Kz`, so that `y` and `z` are fixed by `σ k` for `k ∈ K`.

1. **Decomposition.** `exists_occurrence_decomposition` gives a family `J_P : V →ₗ[ℂ] E`
   (indexed by a set `𝒜` of subspaces) of injective equivariant maps such that the closures
   `W_P` of their ranges form an internal Hilbert sum. The map `j₀` is injective
   (`injective_of_isIrreducible`, module `Langlands.TraceFormula.IsotypicTrace.OccurrenceClosure`).
2. **The finite-dimensional space `M`.** The space `S = V^K` of `K`-fixed vectors of `ρ` is
   finite-dimensional, by admissibility. For `u ∈ V` let `coef u : S →ₗ[ℂ] (Gv → ℂ)` send `v` to
   `g ↦ ⟪j₀ u, σ g (j₀ v)⟫`. Let `M` be the sum of the ranges of `coef (b i)` over a basis `b`
   of `S`; it is finite-dimensional. Every `coef u v` with `u ∈ S` lies in `M`, by expanding
   `u` in the basis (the inner product is conjugate-linear in `u`).
3. **`M` consists of coefficients of `ρ`.** For `u ∈ S` and `v ∈ S`, the linear form
   `ℓ = ⟪j₀ u, j₀ ·⟫` on `V` is fixed by `K` under the contragredient action, since `u` is
   `K`-fixed and `σ` preserves inner products, and `v` is a smooth vector. By the equivariance
   of `j₀`, `coef u v` is the coefficient `g ↦ ℓ (ρ g v)`. So
   `M ≤ biSmoothMatrixCoefficients ρ`.
4. **Each projection gives an element of `M`.** Fix `P`. The orthogonal projection to `W_P`
   commutes with every `σ g` (`starProjection_closureRange_commute`, module
   `Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace`), so the projections of `y` and `z`
   to `W_P` are fixed by `K`. By `exists_fixed_preimage_of_mem_closure` (module
   `OccurrenceClosure`, with a Haar measure on `Gv`), they are `J_P u` and `J_P v` for some
   `u`, `v ∈ S`. The invariant positive forms `occurrenceForm` of `J_P` and of `j₀` differ by a
   positive real factor `a` (`InvariantPositiveForm.exists_pos_rescale_eq`, module
   `Langlands.Representation.Unitary.AdmissibleFormUniqueness`; its hypothesis that open
   subgroups contain compact open subgroups comes from van Dantzig's theorem,
   `Langlands.Topology.LocallyProfiniteProof.vanDantzig`). Since the projection is self-adjoint
   and `σ g (J_P v) = J_P (ρ g v)` lies in `W_P`,
   `⟪y, σ g (P_W z)⟫ = ⟪P_W y, J_P (ρ g v)⟫ = ⟪J_P u, J_P (ρ g v)⟫ = a ⟪j₀ u, σ g (j₀ v)⟫`,
   which is `coef (a • u) v`, an element of `M`.
5. **Passage to the limit.** By `hasSum_starProjection_of_isHilbertSum`, `z` is the sum of its
   projections to the `W_P`. Applying the continuous linear form `⟪y, σ g ·⟫` shows that, for
   every `g`, `⟪y, σ g z⟫` is the sum over `P` of the terms of step 4. So the function
   `g ↦ ⟪y, σ g z⟫` is the limit, in the product topology of `Gv → ℂ`, of finite sums of
   elements of `M`. A finite-dimensional subspace of `Gv → ℂ` is closed
   (`Submodule.closed_of_finiteDimensional`), so the limit lies in `M`, hence in
   `biSmoothMatrixCoefficients ρ`.

The theorems depend on the standard axioms `propext`, `Classical.choice` and `Quot.sound` only.
