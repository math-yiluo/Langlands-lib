import Langlands.TraceFormula.Ordinary.HeightProduct
import Langlands.TraceFormula.Ordinary.SectionAction

/-! # Extending a section action in the split height direction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000

open MeasureTheory Langlands.GMFamily Langlands.QuotientIntegration
open scoped Classical InnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.FullAxes.HeightSection.Splits

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {N : S.Levi}
  {W : L.SpectralOperators.{0,r}} {H : D.HeightPairing} {X : D.FullAxes H W}
  {s : X.HeightSection N} (h : s.Splits)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (R : (L.atLevi N).SectionAction V) (τ : L.Twists N)

/-- Extend by the twisting character on the split height factor. -/
def full : Representation ℂ (L.LocalPoints N) V where
  toFun g := (L.twist N τ g : ℂ) • R.ρ (h.coordinates g).2
  map_one' := by simp
  map_mul' x y := by
    ext v
    change (L.twist N τ (x * y) : ℂ) • R.ρ (h.coordinates (x * y)).2 v =
      (L.twist N τ x : ℂ) • R.ρ (h.coordinates x).2
        ((L.twist N τ y : ℂ) • R.ρ (h.coordinates y).2 v)
    rw [map_mul, map_mul, Prod.snd_mul, map_mul, Module.End.mul_apply, Circle.coe_mul,
      map_smul, smul_smul]

theorem full_apply (g : L.LocalPoints N) (v : V) :
    h.full R τ g v = (L.twist N τ g : ℂ) • R.ρ (h.coordinates g).2 v := rfl

theorem restrict (x : L.domain N) (v : V) : h.full R τ x.val v = R.ρ x v := by
  rw [full_apply, h.coordinates_domain, L.twist_trivial, Circle.coe_one, one_smul]

theorem scalar (Y : X.Height N) (v : V) :
    h.full R τ (s.point Y) v = (L.twist N τ (s.point Y) : ℂ) • v := by
  rw [full_apply, h.coordinates_point]
  change _ • R.ρ 1 v = _
  rw [map_one, Module.End.one_apply]

theorem unique (π : Representation ℂ (L.LocalPoints N) V)
    (hr : ∀ (x : L.domain N) v, π x.val v = R.ρ x v)
    (hs : ∀ Y v, π (s.point Y) v = (L.twist N τ (s.point Y) : ℂ) • v) :
    π = h.full R τ := by
  ext g v
  obtain ⟨Y,x,rfl⟩ := h.covers g
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hs, hr, h.scalar, h.restrict]

theorem continuous_full (v : V) : Continuous fun g => h.full R τ g v := by
  have ht : Continuous (L.twist N τ) := τ.continuous.comp (L.continuous_reducedHeight N)
  exact (continuous_subtype_val.comp ht).smul ((R.continuous v).comp h.coordinates.continuous.snd)

theorem norm_full (hu : ∀ x v, ‖R.ρ x v‖ = ‖v‖) (g : L.LocalPoints N) (v : V) :
    ‖h.full R τ g v‖ = ‖v‖ := by
  rw [full_apply, norm_smul, Circle.norm_coe, one_mul, hu]

variable (b : ContDiffBump (0 : X.Height N)) (f : L.Tests N) (u v : V)

/-- The matrix integrand of the product extension in split coordinates. -/
def kernel (Y : X.Height N) (q : LeftQuotient (L.atLevi N).centre) : ℂ :=
  (b Y : ℂ) * f.val q.out * ⟪u, h.full R τ (s.point Y * q.out.val) v⟫_ℂ

theorem kernel_eq (Y : X.Height N) (q : LeftQuotient (L.atLevi N).centre) :
    h.kernel R τ b f u v Y q = (L.twist N τ (s.point Y) : ℂ) * (b Y : ℂ) * R.matrix f u v q := by
  have he : R.matrix f u v q = f.val q.out * ⟪u, R.ρ q.out v⟫_ℂ := by
    conv => lhs; rw [← Quotient.out_eq q, CentralDatum.Level.SectionAction.matrix_mk]
  rw [kernel, map_mul, Module.End.mul_apply, h.scalar, h.restrict, inner_smul_right, he]
  ring

theorem kernel_integrable [CompleteSpace V] :
    letI := (W.measures N).quot
    Integrable (Function.uncurry (h.kernel R τ b f u v)) (volume.prod (W.measures N).dq) := by
  let _ := (W.measures N).quot
  have ht : Continuous (L.twist N τ) := τ.continuous.comp (L.continuous_reducedHeight N)
  have hb : Integrable (fun Y => (L.twist N τ (s.point Y) : ℂ) * (b Y : ℂ)) :=
    ((continuous_subtype_val.comp (ht.comp h.continuous)).mul
      (Complex.continuous_ofReal.comp b.continuous)).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  exact (hb.mul_prod (R.matrix_integrable (W.measures N) f u v)).congr
    (Filter.Eventually.of_forall fun p => (h.kernel_eq R τ b f u v p.1 p.2).symm)

theorem integral_kernel :
    letI := (W.measures N).quot
    (∫ Y, ∫ q, h.kernel R τ b f u v Y q ∂(W.measures N).dq) =
      X.cutoff N b τ * ∫ q, R.matrix f u v q ∂(W.measures N).dq := by
  let _ := (W.measures N).quot
  refine Eq.trans ?_ (s.integral b (W.measures N).dq (fun q => q.out) (R.matrix f u v) τ)
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => integral_congr_ae
    (Filter.Eventually.of_forall fun q => ?_))
  dsimp only
  rw [h.kernel_eq, map_mul, L.twist_trivial, mul_one]

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.FullAxes.HeightSection.Splits
