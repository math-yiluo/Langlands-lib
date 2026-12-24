import Langlands.TraceFormula.Ordinary.RelativeIntegral

/-! # Full and relative twist integrals for a local weighted character -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

open MeasureTheory Langlands.GMFamily
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  normed inner finite measurable borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C}
  (H : D.HeightPairing) (W : L.SpectralOperators.{0,v})

/-- Coordinates for the full local twist groups in the same height pairing
as the relative axes. `z` represents the central height subspace. -/
structure FullAxes where
  z : Submodule ℝ D.E
  central : ∀ M, z ≤ D.a M
  chart : ∀ M, L.Twists M ≃ᵐ ↥(D.a M ⊓ zᗮ)
  normalized : ∀ M, MeasurePreserving (chart M) (W.dξ M) volume
  eval : ∀ M (ξ : L.Twists M) (x : L.LocalPoints M),
    L.twist M ξ x = Circle.exp ⟪(chart M ξ).val, H.height M x⟫

namespace FullAxes

variable {H W} (A : FullAxes H W) {K N : S.Levi}

/-- Join a twist relative to `N` and a full twist of `N`. -/
def join (k : K ≤ N) : (L.RelativeTwists k × L.Twists N) ≃ᵐ L.Twists K :=
  ((D.parameter k).prodCongr (A.chart N)).trans
    ((RelativeAxes.join (D.antitone_a k) (A.central N)).trans (A.chart K).symm)

theorem chart_join (k : K ≤ N) (ψ : L.RelativeTwists k) (τ : L.Twists N) :
    (A.chart K (A.join k (ψ, τ))).val = (D.parameter k ψ).val + (A.chart N τ).val := by
  simp only [join, MeasurableEquiv.trans_apply, MeasurableEquiv.apply_symm_apply]
  rfl

theorem twist_join (k : K ≤ N) (ψ : L.RelativeTwists k) (τ : L.Twists N)
    (x : L.LocalPoints K) :
    L.twist K (A.join k (ψ, τ)) x = Circle.exp ⟪(D.parameter k ψ).val, H.height K x⟫ *
      L.twist N τ (L.betweenPlaces k x) := by
  rw [A.eval, A.chart_join, inner_add_left, Circle.exp_add, A.eval, H.between,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (A.chart N τ).property.1]

theorem on_relative (k : K ≤ N) (ψ : L.RelativeTwists k) (τ : L.Twists N)
    (x : L.relativeDomain k) :
    L.twist K (A.join k (ψ, τ)) x.val = L.relativeTwist k ψ x := by
  rw [A.twist_join, H.eval]
  have ht := L.twist_trivial N τ ⟨_, (L.mem_relativeDomain k x.val).mp x.property⟩
  exact (congrArg (_ * ·) ht).trans (mul_one _)

theorem preserving (hn : D.NormalizedAxes) (k : K ≤ N) :
    MeasurePreserving (A.join k) ((P.axis k).prod (W.dξ N)) (W.dξ K) := by
  have hm : MeasurePreserving (A.join k).symm (W.dξ K) ((P.axis k).prod (W.dξ N)) :=
    ((hn k).symm.prod (A.normalized N).symm).comp
      ((RelativeAxes.volume_join (D.antitone_a k) (A.central N)).symm.comp (A.normalized K))
  exact hm.symm

include A in
theorem sFinite (N : S.Levi) : SFinite (W.dξ N) := by
  rw [← (A.normalized N).symm.map_eq]
  infer_instance

/-- The trace on the relative fibre after Fourier restriction in the
remaining ambient directions. -/
def fibre (k : K < N) (π : L.Rep K) (f : L.Tests N) (ψ : L.RelativeTwists k.le) : ℂ :=
  ∫ τ, (W.op N K k π (A.join k.le (ψ, τ))).trace f ∂W.dξ N

theorem integrable_fibre (hn : D.NormalizedAxes) (k : K < N) (π : L.Rep K) (f : L.Tests N) :
    Integrable (A.fibre k π f) (P.axis k.le) := by
  have := A.sFinite N
  exact ((A.preserving hn k.le).integrable_comp_of_integrable
    (W.integrable N K k π f)).integral_prod_left

theorem proper_eq (hn : D.NormalizedAxes) (k : K < N) (π : L.Rep K) (f : L.Tests N) :
    W.weighted N K k.le π f = ∫ ψ, A.fibre k π f ψ ∂P.axis k.le := by
  have := A.sFinite N
  have := D.axis_sFinite hn k.le
  have hp := A.preserving hn k.le
  rw [W.weighted_proper N K k, W.proper_apply]
  change (∫ ξ, (W.op N K k π ξ).trace f ∂W.dξ K) = _
  rw [← hp.integral_comp' (fun ξ => (W.op N K k π ξ).trace f)]
  exact integral_prod _ (hp.integrable_comp_of_integrable (W.integrable N K k π f))

end FullAxes
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData
