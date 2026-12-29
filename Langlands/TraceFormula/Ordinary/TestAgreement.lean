import Langlands.TraceFormula.Ordinary.SectionSpectrum

/-! # Weighted trace comparison on the image of a single test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

universe u v w

namespace WeightedOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (T : WeightedOperators.{u} V) (U : WeightedOperators.{v} V)

/-- After identifying the spaces, the actions at `f` differ by `c`.
Agreement of the weights is required only on the first action's image. -/
def AgreesAt (f : V) (c : ℂ) : Prop :=
  ∃ e : T.space ≃ₗᵢ[ℂ] U.space,
    (∀ x, U.action f (e x) = c • e (T.action f x)) ∧
    ∀ y ∈ Set.range (T.action f), U.weight (e y) = e (T.weight y)

variable {T U}

theorem AgreesAt.trace {f : V} {c : ℂ} (h : T.AgreesAt U f c) :
    U.trace f = c * T.trace f := by
  obtain ⟨e, ha, hw⟩ := h
  have he : U.weight ∘L U.action f = c • isometryConj e (T.weight ∘L T.action f) := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [ContinuousLinearMap.comp_apply, ha, map_smul, hw _ ⟨x, rfl⟩,
      _root_.smul_apply, isometryConj_apply, ContinuousLinearMap.comp_apply]
  rw [trace_apply, he, operatorTrace_smul _ _ (isTraceClass_isometryConj e _ (T.traceClass_comp f)),
    operatorTrace_isometryConj _ _ (T.traceClass_comp f), trace_apply]

end WeightedOperators

namespace LeviInputs.Level.OutsideData.LocalSpectrum

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {H : D.HeightPairing}
  (J : D.LocalSpectrum.{w,u} H) {W : L.SpectralOperators.{0,v}} (X : D.FullAxes H W)
  {N K : S.Levi} (f : L.Tests N) (b : ContDiffBump (0 : X.Height N))

/-- Comparison on almost every ambient twist at a fixed relative parameter. -/
theorem fibre_of_agreesAt (k : K < N) (π : L.Rep K) (ψ : L.RelativeTwists k.le)
    (h : ∀ᵐ τ ∂W.dξ N, ((J.chambers N K k π ψ).op 1).AgreesAt
      (W.op N K k π (X.join k.le (ψ, τ))) f (X.cutoff N b τ)) :
    X.fibre k π f ψ = ((J.chambers N K k π ψ).op 1).trace f := by
  unfold FullAxes.fibre
  refine (integral_congr_ae (h.mono fun _ ha => ha.trace)).trans ?_
  rw [integral_mul_const, X.integral_cutoff, one_mul]

/-- The comparison needed at one test for the inducing spectrum.
The relative family can use a test-dependent extension of its weights. -/
theorem compatible (a : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))
    (hd : J.measures N = W.measures N)
    (h : ∀ K (k : K < N) (π : P.spectrum K), ∀ᵐ ψ ∂P.axis k.le, ∀ᵐ τ ∂W.dξ N,
      ((J.chambers N K k π.val ψ).op 1).AgreesAt
        (W.op N K k π.val (X.join k.le (ψ, τ))) f (X.cutoff N b τ)) :
    ∀ K (k : K ≤ N) (π : P.spectrum K),
      (J.operators a).weighted N K k π.val f = W.weighted N K k π.val f := by
  intro K k π
  rcases k.eq_or_lt with rfl | hk
  · rw [SpectralOperators.weighted_self, SpectralOperators.weighted_self,
      SpectralOperators.ordinary, SpectralOperators.ordinary, CentralDatum.Level.ordinaryTrace_apply,
      CentralDatum.Level.ordinaryTrace_apply]
    change operatorTrace (CentralDatum.Level.action (J.measures _) π.val f) = _
    rw [hd]
  rw [J.weighted a hk, X.proper_eq J.axes hk]
  exact integral_congr_ae ((h K hk π).mono fun ψ hψ =>
    (J.fibre_of_agreesAt X f b hk π.val ψ hψ).symm)

end LeviInputs.Level.OutsideData.LocalSpectrum
end Langlands.TraceFormula.Ordinary
