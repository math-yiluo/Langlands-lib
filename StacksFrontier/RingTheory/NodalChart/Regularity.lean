module

public import StacksFrontier.RingTheory.Blowup.Defs
public import StacksFrontier.RingTheory.Derivation.Regularity
import all StacksFrontier.RingTheory.Derivation.Regularity
public import StacksFrontier.AlgebraicGeometry.Properties.RegularLocus
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Regularity of the standard nodal model `R[x, y]/(xy - πⁿ)`

Over a discrete valuation ring `R` with uniformizer `π` the standard nodal model
`R[x, y]/(xy - πⁿ)` is regular exactly when `n ≤ 1`. The threshold is the origin, the closed
point cut out by `(π, x, y)`: the nodal equation `xy - πⁿ` lies in the square of that maximal
ideal precisely when `n ≥ 2`, and away from the origin one of the two partial derivatives of the
equation is invertible.

The two halves are proved from one criterion for a hypersurface quotient `A ⧸ (f)` of a regular
ring, applied at each prime: the quotient of a regular local ring by a nonzerodivisor `f` is
regular when `f ∉ 𝔪²` and is *never* regular when `f ∈ 𝔪²`. The second direction is the
embedding-dimension count in the form that avoids computing either side: cutting by an element of
`𝔪²` cannot lower the minimal number of generators of the maximal ideal (Nakayama), while it does
lower the Krull dimension by one.

## Main results

* `Stacks.spanFinrank_maximalIdeal_le_of_ker_le_sq` — a surjection of local rings whose kernel
  lies in `𝔪²` does not decrease the minimal number of generators of the maximal ideal.
* `Stacks.not_isRegularLocalRing_quotient_span_singleton_of_mem_sq` — a regular local ring cut by
  a nonzerodivisor inside `𝔪²` is not regular.
* `Stacks.notMem_sq_of_derivation` — the derivation criterion for `f ∉ 𝔪ₚ²`.
* `Stacks.isRegularRing_quotient_span_singleton_of_forall_notMem_sq` and
  `Stacks.not_isRegular_spec_quotient_span_singleton_of_mem_sq` — the two directions of the
  hypersurface criterion, the second stated for the affine scheme.
* `Stacks.nodalOriginIdeal` and `Stacks.isMaximal_nodalOriginIdeal` — the origin `(π, x, y)`.
* `Stacks.isRegularRing_nodalChartRing` — `R[x, y]/(xy - π)` is a regular ring.
* `Stacks.isRegular_spec_nodalChartRing_pow_one` — the standard model with exponent one is a
  regular scheme.
* `Stacks.not_isRegular_spec_nodalChartRing_pow_of_one_lt` — the standard model with exponent
  greater than one is not.
* `Stacks.isRegular_spec_nodalXChart`, `Stacks.isRegular_spec_nodalYChart` — the two outer charts
  of the blowup at the origin are regular, because they are the exponent one model.

## Implementation notes

The regularity criterion is applied prime by prime. For a prime `p` of `R[x, y]` containing
`xy - πⁿ` there are three cases. If `x ∉ p` or `y ∉ p` then `∂/∂y` resp. `∂/∂x` sends the
equation outside `p`, and a derivation taking a value outside `p` certifies `f ∉ 𝔪ₚ²`; this is
where the exponent plays no role. If both `x ∈ p` and `y ∈ p` then `π ∈ p` as well, so `p`
contains — hence, the origin ideal being maximal, equals — `(π, x, y)`. There the computation is
the only place the uniformizer is used: `π ∉ 𝔪²` because evaluation of both coordinates at zero
carries `(π, x, y)` into `(π)` and is the exact preimage of `(π)`, so a relation `s·π ∈ (π, x, y)²`
with `s ∉ (π, x, y)` would give `π ∈ (π²)` in `R`.

For `n ≥ 2` the equation lies in the square of the origin ideal, which is what the negative
direction consumes; the scheme-level statement is obtained at the point of `Spec` given by the
image of the origin, whose stalk is the localization by
`AlgebraicGeometry.StructureSheaf.stalkIso`.

The localization plumbing — that `Localization.AtPrime q` of `A ⧸ (f)` is the quotient of
`Localization.AtPrime p` by `(f)`, for `p` the contraction of `q` — is shared by both directions
and isolated in a private lemma.

## References

* [Stacks Project, Tag 0CDC](https://stacks.math.columbia.edu/tag/0CDC)
* [Stacks Project, Tag 07PF](https://stacks.math.columbia.edu/tag/07PF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u

namespace Stacks

/-! ### Minimal numbers of generators under a quotient -/

private theorem nakayama_maximalIdeal_le {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {N : Ideal A} (h : maximalIdeal A ≤ N ⊔ maximalIdeal A ^ 2) :
    maximalIdeal A ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
  refine h.trans (sup_le_sup_left (le_of_eq ?_) N)
  rw [Ideal.smul_eq_mul, pow_two]

/-- **Cutting by an element of `𝔪²` does not lower the embedding dimension.** If the kernel of a
surjection of local rings is contained in the square of the maximal ideal, then the minimal
number of generators of the maximal ideal does not drop. -/
public theorem spanFinrank_maximalIdeal_le_of_ker_le_sq
    {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsNoetherianRing A]
    [IsLocalRing B] (φ : A →+* B) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ ≤ maximalIdeal A ^ 2) :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank := by
  classical
  let _ := IsLocalHom.of_surjective φ hφ
  let _ : IsNoetherianRing B := isNoetherianRing_of_surjective A B φ hφ
  obtain ⟨t, htcard, htspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (maximalIdeal B))
  obtain ⟨s, hscard, hs⟩ :
      ∃ s : Finset A, s.card ≤ t.card ∧ φ '' (↑s : Set A) = (↑t : Set B) := by
    refine ⟨t.image (Function.surjInv hφ), Finset.card_image_le, ?_⟩
    rw [Finset.coe_image, ← Set.image_comp]
    exact (Set.image_congr' (fun b ↦ Function.surjInv_eq hφ b)).trans (Set.image_id _)
  obtain ⟨N, hN⟩ : ∃ N : Ideal A, N = Ideal.span (↑s : Set A) := ⟨_, rfl⟩
  have hmapN : Ideal.map φ N = maximalIdeal B := by
    rw [hN, Ideal.map_span, hs]
    exact htspan
  have hmA : Ideal.comap φ (maximalIdeal B) = maximalIdeal A := maximalIdeal_comap φ
  have hcomap : N ⊔ RingHom.ker φ = maximalIdeal A := by
    rw [← hmA, ← hmapN, Ideal.comap_map_of_surjective φ hφ]
    rfl
  have hNle : N ≤ maximalIdeal A := le_sup_left.trans hcomap.le
  have hsup : maximalIdeal A ≤ N ⊔ maximalIdeal A ^ 2 :=
    hcomap.ge.trans (sup_le le_sup_left (hker.trans le_sup_right))
  have heq : maximalIdeal A = N := le_antisymm (nakayama_maximalIdeal_le hsup) hNle
  calc (maximalIdeal A).spanFinrank
      = (Ideal.span (↑s : Set A)).spanFinrank := by rw [heq, hN]
    _ ≤ (↑s : Set A).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet
    _ = s.card := Set.ncard_coe_finset _
    _ ≤ t.card := hscard
    _ = (maximalIdeal B).spanFinrank := htcard

/-! ### The hypersurface criterion -/

/-! ### The origin of the standard nodal model -/

variable {R : Type u} [CommRing R]

/-! ### The nodal equation at a prime -/

/-! ### Regularity of the standard model at exponent one -/

variable [IsDomain R] [IsDiscreteValuationRing R]

/-! ### The outer charts of the blowup at the origin -/

/-! ### Non-vacuity

The hypothesis set — a discrete valuation ring with an irreducible element — is inhabited by the
`2`-adic integers, and the two statements above are instantiated there. They have opposite
truth values at `n = 1` and `n = 2` over the *same* ring, so neither is vacuous and the exponent
threshold is a property of the models, not an artifact of the hypotheses. -/

end Stacks

end
