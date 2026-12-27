import Langlands.TraceFormula.Ordinary.HeightCutoff
import Langlands.TraceFormula.Ordinary.CentralAction

/-! # Product coordinates on full local points -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000

open Langlands.Global Langlands.GMFamily MeasureTheory
open scoped Classical RealInnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.FullAxes.HeightSection

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {N : S.Levi}
  {W : L.SpectralOperators.{0,r}} {H : D.HeightPairing} {X : D.FullAxes H W}
  (s : X.HeightSection N)

/-- The twisting characters separate the split height coordinates from the height domain. -/
theorem zero_of_mem {Y : X.Height N} (hy : s.point Y ∈ L.domain N) : Y = 0 := by
  by_contra h
  obtain ⟨τ,hτ⟩ := (X.chart N).surjective ((2 * ‖Y‖ ^ 2)⁻¹ • Y)
  have he := L.twist_trivial N τ ⟨s.point Y, hy⟩
  change L.twist N τ (s.point Y) = 1 at he
  rw [X.eval, s.height, hτ] at he
  change Circle.exp ⟪(2 * ‖Y‖ ^ 2)⁻¹ • Y, (2 * Real.pi) • Y⟫ = 1 at he
  have ha : ⟪(2 * ‖Y‖ ^ 2)⁻¹ • Y, (2 * Real.pi) • Y⟫ = Real.pi := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hn := norm_ne_zero_iff.mpr h
    field_simp
  rw [ha] at he
  exact Circle.exp_pi_ne_one he

/-- Conditions on a central height section that covers the quotient by the height domain. -/
structure Splits : Prop where
  continuous : Continuous s.point
  add : ∀ Y Z, s.point (Y + Z) = s.point Y * s.point Z
  central : ∀ Y (x : L.domain N), Commute (s.point Y) x.val
  covers : ∀ g : L.LocalPoints N, ∃ Y, ∃ x : L.domain N, s.point Y * x.val = g

namespace Splits

variable {s} (h : s.Splits)

include h in
theorem point_zero : s.point 0 = 1 := by
  exact mul_left_cancel ((h.add 0 0).symm.trans (by rw [add_zero, mul_one]))

/-- Multiplication in the split coordinates. -/
def product : Multiplicative (X.Height N) × L.domain N →ₜ* L.LocalPoints N where
  toFun p := s.point p.1.toAdd * p.2.val
  map_one' := by change s.point 0 * 1 = 1; rw [h.point_zero, one_mul]
  map_mul' p q := by
    change s.point (p.1.toAdd + q.1.toAdd) * (p.2.val * q.2.val) =
      s.point p.1.toAdd * p.2.val * (s.point q.1.toAdd * q.2.val)
    rw [h.add, mul_assoc, ← mul_assoc (s.point q.1.toAdd), (h.central _ _).eq,
      mul_assoc, mul_assoc]
  continuous_toFun := (h.continuous.comp (show Continuous (fun p : Multiplicative (X.Height N) ×
      L.domain N => p.1.toAdd) from continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)

theorem bijective : Function.Bijective h.product := by
  constructor
  · apply (injective_iff_map_eq_one h.product).mpr
    rintro ⟨Y,x⟩ he
    change s.point Y.toAdd * x.val = 1 at he
    have hy := s.zero_of_mem (Y := Y.toAdd) (by
      rw [eq_inv_of_mul_eq_one_left he]
      exact (L.domain N).inv_mem x.property)
    rw [hy, h.point_zero, one_mul] at he
    exact Prod.ext (show Y = 1 from congrArg Multiplicative.ofAdd hy) (Subtype.ext he)
  · intro g
    obtain ⟨Y,x,hg⟩ := h.covers g
    exact ⟨(Multiplicative.ofAdd Y,x),hg⟩

theorem isOpenMap : IsOpenMap h.product := by
  have : LocallyCompactSpace (L.LocalPoints N) := by
    have hi : Function.LeftInverse (atPlaces F (B.group N).G (L.atLevi N).V)
        (ofPlaces F (B.group N).G (L.atLevi N).V) := atPlaces_ofPlaces _ _ _
    exact (hi.isClosedEmbedding (atPlaces F _ _).continuous
      (ofPlaces F _ _).continuous).locallyCompactSpace
  have : LocallyCompactSpace (L.domain N) := (W.measures N).lc
  have : SecondCountableTopology (L.domain N) := (L.atLevi N).secondCountableDomain
  exact h.product.toMonoidHom.isOpenMap_of_sigmaCompact h.bijective.2 h.product.continuous

/-- Split height followed by the local height-domain factor. -/
def coordinates : L.LocalPoints N ≃ₜ* Multiplicative (X.Height N) × L.domain N :=
  ContinuousMulEquiv.symm {
    toMulEquiv := MulEquiv.ofBijective h.product.toMonoidHom h.bijective
    continuous_toFun := h.product.continuous
    continuous_invFun := by
      let e := MulEquiv.ofBijective h.product.toMonoidHom h.bijective
      have hq : IsOpenQuotientMap e := ⟨e.surjective, h.product.continuous, h.isOpenMap⟩
      exact hq.continuous_comp_iff.mp (show Continuous (e.symm ∘ e) by simpa using
        (continuous_id : Continuous (id : Multiplicative (X.Height N) × L.domain N → _))) }

theorem coordinates_mul (Y : X.Height N) (x : L.domain N) :
    h.coordinates (s.point Y * x.val) = (Multiplicative.ofAdd Y, x) :=
  h.coordinates.apply_symm_apply (Multiplicative.ofAdd Y, x)

theorem coordinates_point (Y : X.Height N) :
    h.coordinates (s.point Y) = (Multiplicative.ofAdd Y, 1) := by
  simpa using h.coordinates_mul Y 1

theorem coordinates_domain (x : L.domain N) : h.coordinates x.val = (1, x) := by
  have he := h.coordinates_mul 0 x
  rw [h.point_zero, one_mul] at he
  exact he

end Splits
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.FullAxes.HeightSection
