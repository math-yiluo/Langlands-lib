import Langlands.TraceFormula.Ordinary.OutsideTranslation
import Langlands.TraceFormula.Ordinary.OutsideSplitWeyl

/-! Imaginary norm twists and Weyl transport on the split rank-one torus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.GMFamily
open scoped RealInnerProductSpace
open Langlands.Global Langlands.KazhdanPatterson Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V : Finset (FinitePlace K)} (h : ramified χ ⊆ V)

/-- Twist in the coordinate of the diagonal entry of the split Levi. -/
def twist (u : ℝ) : HeckeCharacter K := χ * HeckeCharacter.unitaryNormPower K u

theorem twist_unitary (hu : χ.IsUnitary) (u : ℝ) : (twist χ u).IsUnitary := by
  intro a
  change ‖(χ a : ℂ) * (HeckeCharacter.unitaryNormPower K u a : ℂ)‖ = 1
  rw [norm_mul, hu, HeckeCharacter.unitaryNormPower_isUnitary K u a, mul_one]

theorem ramified_twist (u : ℝ) : ramified (twist χ u) = ramified χ := by
  ext v
  simp only [ramified, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_iff_not]
  constructor
  · intro ht a ha
    have e := ht a ha
    change χ.finiteComponent v a * (HeckeCharacter.unitaryNormPower K u).finiteComponent v a = 1 at e
    rwa [HeckeCharacter.unitaryNormPower_isUnramifiedAt K u v a ha, mul_one] at e
  · intro ht a ha
    change χ.finiteComponent v a * (HeckeCharacter.unitaryNormPower K u).finiteComponent v a = 1
    rw [HeckeCharacter.unitaryNormPower_isUnramifiedAt K u v a ha, mul_one, ht a ha]

include h in
theorem twist_good (u : ℝ) : ramified (twist χ u) ⊆ V := by
  rw [ramified_twist]
  exact h

theorem upper_coord (β : chamber) (u : ℝ) : coord axis u β = 2 * u := by
  have hb : β.val = 2 := Finset.mem_singleton.mp β.property
  have hr : (restrictedRoot axis (2 : ℝ) : ℝ) = 2 := by
    rw [restrictedRoot, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff]
    exact Submodule.mem_top
  rw [coord, hb, hr, Real.inner_apply, mul_comm]

theorem translatedFactors (u : ℝ) (ht : ramified (twist χ u) ⊆ V) :
    Satake.TranslatedFactors axis (upperWeight K) (family χ V h) (family (twist χ u) V ht) u := by
  intro β v hv z
  rw [upper_coord]
  unfold upperWeight
  rw [(upper_line (twist χ u) (1 / 2) (by norm_num) ht).block_eq hv,
    (upper_line χ (1 / 2) (by norm_num) h).block_eq hv,
    Hecke.factor_zero, Hecke.factor_zero, twist, HeckeCharacter.unitaryNormPower_eq_normPower,
    finiteTateFactor_mul_normPower]
  congr 1
  simp only [weight, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_mul]
  ring

variable {L : Submodule ℝ ℝ}

theorem coefficient_twist (u : ℝ) (ht : ramified (twist χ u) ⊆ V)
    (hL : L ∈ leviSpaces roots axis) (x : ↥(axis ⊓ Lᗮ)) :
    coefficient (twist χ u) ht L x =
      coefficient χ h L (x + (axis ⊓ Lᗮ).orthogonalProjectionOnto u) :=
  Satake.r_translate root_set axis_levi upper_chamber (order χ h) (order (twist χ u) ht)
    (translatedFactors χ h u ht) hL x

theorem coefficient_at_zero (hL : L ∈ leviSpaces roots axis) (x : ↥(axis ⊓ Lᗮ)) :
    coefficient (twist χ x) (twist_good χ h x) L 0 = coefficient χ h L x := by
  rw [coefficient_twist χ h x _ hL, zero_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem coefficient_congr (ψ : HeckeCharacter K) (g : ramified ψ ⊆ V)
    (he : ∀ v (hv : v ∉ V), (family χ V h).value v hv = (family ψ V g).value v hv) :
    coefficient χ h = coefficient ψ g := by
  have e : family χ V h = family ψ V g := by
    apply family_unique ψ g
    intro v hv x
    rw [he, eval_family]
  suffices ∀ (p q : (spectrum K).Family V) (hp : Satake.FiniteOrder (upperWeight K) p)
      (hq : Satake.FiniteOrder (upperWeight K) q), p = q →
      Satake.r roots axis (upperWeight K) p hp = Satake.r roots axis (upperWeight K) q hq from
    this _ _ (order χ h) (order ψ g) e
  rintro p _ hp hq rfl
  rfl

/-- The family after absorbing the imaginary parameter of the relative quotient. -/
def twistedFamily (h : ramified χ ⊆ V) (u : ℝ) : (spectrum K).Family V :=
  family (twist χ u) V (twist_good χ h u)

theorem coefficient_transport (ψ : HeckeCharacter K) (g : ramified ψ ⊆ V)
    (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) (x y : ↥(axis ⊓ Lᗮ))
    (he : (∀ v (hv : v ∉ V), (twistedFamily ψ g y).value v hv =
        (twistedFamily χ h x).value v hv) ∨
      (∀ v (hv : v ∉ V), (twistedFamily ψ g y).value v hv =
        reflection ((twistedFamily χ h x).value v hv))) :
    coefficient ψ g L y = coefficient χ h L x := by
  rw [← coefficient_at_zero ψ g hL y, ← coefficient_at_zero χ h hL x]
  rcases he with he | he
  · rw [coefficient_congr _ (twist_good ψ g y) _ (twist_good χ h x) he]
  · have hi : ramified (twist χ x)⁻¹ ⊆ V := by
      rw [ramified_inv]
      exact twist_good χ h x
    rw [coefficient_congr _ (twist_good ψ g y) _ hi (fun v hv =>
      (he v hv).trans (family_inv _ (twist_good χ h x) hi v hv).symm),
      coefficient_inv _ (twist_good χ h x) hi (twist_unitary χ hu x) hL, neg_zero]

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
