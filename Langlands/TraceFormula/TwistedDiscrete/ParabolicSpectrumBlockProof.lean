import Langlands.TraceFormula.TwistedDiscrete.ParabolicSpectrumBlockStatement
import Langlands.TraceFormula.TwistedDiscrete.ParabolicSpectrumInvariance
import Langlands.TraceFormula.TwistedDiscrete.ParabolicSpectrumPullbackProof
import Langlands.TraceFormula.TwistedDiscrete.CanonicalTwistProof
import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.Global.AdelicSpectralDecompositionProof
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction

/-! # Parabolic blocks of a twisted convolution operator -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme ProperLevi

/-- Equal closed subspaces have equal orthogonal projections. -/
theorem starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K K' : Submodule ℂ E} [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection]
    (h : K = K') : K.starProjection = K'.starProjection := by
  subst h
  rfl

/-- If a linear isometric equivalence `U` satisfies `f ∈ V ↔ U f ∈ W`, then it intertwines the
orthogonal projections onto `V` and `W`. -/
theorem starProjection_map_of_mem_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) (V W : Submodule ℂ E)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : ∀ f, f ∈ V ↔ U f ∈ W)
    (x : E) : W.starProjection (U x) = U (V.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (h _).mp (V.starProjection_apply_mem x)
  · intro w hw
    have hw' : U.symm w ∈ V := (h _).mpr (by rw [LinearIsometryEquiv.apply_symm_apply]; exact hw)
    rw [← U.apply_symm_apply w, ← map_sub, LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_left_of_mem_orthogonal hw' (V.sub_starProjection_mem_orthogonal x)

/-- The block statement follows from the transport of parabolic spectra and right actions by
twisted pullback. -/
theorem parabolicSpectrumBlock_of_pullback (hpb : ParabolicSpectrumPullbackStatement) :
    ParabolicSpectrumBlockStatement := by
  intro F _ _ G N P₀ _ _ _ _ _ _ D p₀ _ Y hmin hK₀ hstd ρ W
  have : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  -- the projection onto `W` commutes with right translation
  have hinv : ∀ (g : AdelicGroupPoints F G), ∀ x ∈ W, ρ g x ∈ W := fun g _ hx =>
    parabolicSpectrum_rightAction_mem p₀ Y hmin hK₀ hstd g hx
  have hρ : ∀ g v, W.starProjection (ρ g v) = ρ g (W.starProjection v) := fun g v =>
    Langlands.Analysis.starProjection_map_comm ρ (norm_canonicalL2RightAction D.hG) hinv g v
  refine ⟨hρ, ?_⟩
  intro f hf R
  -- hence with the integrated action, which lies in the bicommutant
  have hR : W.starProjection ∘L R = R ∘L W.starProjection :=
    (canonicalIntegratedAction_mem_bicommutant D.hG f hf W.starProjection hρ).eq.symm
  refine ⟨hR, ?_⟩
  intro M _ _ D' X τ e m u hp hl hu hK χ hχ hΓ U T V
  have : CompleteSpace V := Submodule.topologicalClosure.completeSpace _
  obtain ⟨-, hpb'⟩ := hpb X Y τ e m hp hl
  obtain ⟨-, hmem, hcov⟩ := hpb' u hu hK χ hχ hΓ
  -- twisted covariance of the pullback
  have hTw : TwistCovariant ρ (adelicPointsIso F τ).toMulEquiv χ U := by
    intro g x
    have h := hcov ((adelicPointsIso F τ).toMulEquiv g) x
    have hg : AdelicGroupPoints.map F G G τ.inv ((adelicPointsIso F τ).toMulEquiv g) = g := by
      change AdelicGroupPoints.map F G G τ.inv (AdelicGroupPoints.map F G G τ.hom g) = g
      rw [AdelicGroupAutomorphism.map_comp_apply, τ.hom_inv_id,
        AdelicGroupAutomorphism.map_id_apply]
    rw [hg] at h
    exact h
  -- the pullback carries the projection onto `V` to the projection onto `W`
  have hUP : ∀ x, W.starProjection (U x) = U (V.starProjection x) :=
    starProjection_map_of_mem_iff U V W hmem
  have hWT : W.starProjection ∘L T = T ∘L V.starProjection := by
    refine ContinuousLinearMap.ext fun x => ?_
    change W.starProjection (R (U x)) = R (U (V.starProjection x))
    rw [← hUP]
    exact congrArg (fun A => A (U x)) hR
  refine ⟨hTw, hWT, ?_⟩
  intro L _ _ Z hstdZ B assoc
  have : CompleteSpace B := Submodule.topologicalClosure.completeSpace _
  -- spectral decomposition: equal or orthogonal parabolic spectra
  have hdec := (Global.spectralDecomposition F G D.hG D.K D.rho D.hsmooth D.hcalc D.hmax D.hrho
    P₀ p₀ hmin hK₀).2 Y.P N Y.U Y.A Y.p Y.iU Y.l Y.a Y.r Y.hA Y.hT hstd Y.hUR Y.hK
  have hdec' := hdec.2 Z.P L Z.U Z.A Z.p Z.iU Z.l Z.a Z.r Z.hA Z.hT hstdZ Z.hUR Z.hK
  refine ⟨fun hass => ?_, fun hass => ?_⟩
  · have hWB : W = B := hdec'.1 hass
    rw [starProjection_congr hWB.symm]
    exact hWT
  · have hWB : W ⟂ B := hdec'.2 hass
    refine ContinuousLinearMap.ext fun x => ?_
    change B.starProjection (T (V.starProjection x)) = 0
    have hx : T (V.starProjection x) = W.starProjection (T x) :=
      (congrArg (fun A => A x) hWT).symm
    rw [hx]
    exact congrArg (fun A => A (T x)) hWB.symm.starProjection_comp_starProjection

/-- Right translation and convolution commute with the projections onto standard parabolic
spectra, and twisted convolution has zero block between the source and every standard
parabolic outside the association class of its transported target. -/
theorem parabolicSpectrumBlock : ParabolicSpectrumBlockStatement :=
  parabolicSpectrumBlock_of_pullback parabolicSpectrumPullback

end Langlands.TraceFormula.TwistedDiscrete
