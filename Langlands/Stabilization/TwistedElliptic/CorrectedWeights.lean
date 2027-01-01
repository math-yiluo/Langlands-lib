import Langlands.Stabilization.TwistedElliptic.WeightedFamily
import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization

/-! # Coefficient conversions for the full corrected stable distribution -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer Endoscopy Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient CoefficientConversion OrbitalAverage

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{0}}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {ω : Character G} {J : MW.Frame L} {Q : Set (EllipticEndoscopy L)}
  {M : EllipticMeasures hG θ} {N : StableMeasures hG θ}
  {m : (A : Q) → Corrected.Measures hG D ω J A.val ha}
  {Γ : Set (EllipticPoint hG θ)} {f : Test G} {g : (A : Q) → A.val.FunctionSpace D}

namespace Corrected

/-- The two coefficient conventions on the same stable distributions, including
all additional conorms and both requirements on the inner series. -/
def Normalized (Y : NormalizedExpansion.Family B Q) (M : EllipticMeasures hG θ)
    (N : StableMeasures hG θ) (m : (A : Q) → Measures hG D ω J A.val ha)
    (f : Test G) (g : (A : Q) → A.val.FunctionSpace D) (Γ : Set (EllipticPoint hG θ)) : Prop :=
  (∀ A : Q, (m A).Averaged M N f (g A)) ∧
  (Summable fun p : Γ => M.term ω f p.val) ∧
  (∀ A : Q, Summable ((m A).base.term (g A)) ∧ Summable ((m A).term (g A))) ∧
  HasSum (fun A : Q => (ksCoefficient (Y.model A) : ℂ) * (m A).ST (g A))
    (M.ellipticTrace Γ ω f) ∧
  HasSum (fun A : Q => (mwCoefficient (Y.model A) : ℂ) * (m A).ST (g A))
    (∑' p : Γ, M.term ω f p.val)

variable (Y : NormalizedExpansion.Family B Q) (hB : B.toMatrixLGroup.IsReductiveModel)
  (hwit : ∀ A : Q, ComparisonWitness hG (m A).base (Y.model A))

/-- The measures defining the coefficient are the unchanged base measures. -/
def weights (m : (A : Q) → Measures hG D ω J A.val ha)
    (Y : NormalizedExpansion.Family B Q) (hB : B.toMatrixLGroup.IsReductiveModel)
    (hwit : ∀ A : Q, ComparisonWitness hG (m A).base (Y.model A)) :
    WeightedFamily hG D ha B Q where
  endoscopy := Subtype.val
  meas A := (m A).base
  cocycle := Y.cocycle
  datum := Y.datum
  model := Y.model
  reductive := hB
  witness := hwit

private theorem identity_iff (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (m : (A : Q) → Measures hG D ω J A.val ha) (f : Test G)
    (g : (A : Q) → A.val.FunctionSpace D) (Γ : Set (EllipticPoint hG θ)) :
    Identity M N m f g Γ ↔
    (∀ A : Q, Summable ((m A).base.term (g A)) ∧ Summable ((m A).term (g A))) ∧
    HasSum (fun A : Q => ((m A).base.coefficient M N : ℂ) * (m A).ST (g A))
      (M.ellipticTrace Γ ω f) := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨h.summable, h.tsum_eq.symm⟩⟩
  rw [h.2]
  exact h.1.hasSum

include hB hwit in
/-- Conversion at a fixed family in both directions, without a universal
stabilization hypothesis. -/
theorem comparison_iff (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hw : TrivialOnRational ω) (hf : IsTest hG f) :
    Comparison M N m f g Γ ↔ Normalized Y M N m f g Γ := by
  rw [Comparison, identity_iff, Normalized]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ((weights m Y hB hwit).trace_iff M N (fun A => (m A).ST (g A)) hθ hr hΓ hw hf).2

include hB hwit in
/-- Change the moving Haar measure while keeping the split-central averages. -/
theorem comparison_iff_movingHaar (hr : SplitRegular θ)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : MovingHaar.Space θ ≃ₗ[ℝ] E)
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    Comparison M N m f g Γ ↔
    (∀ A : Q, (m A).Averaged M N f (g A)) ∧
    (Summable fun p : Γ => M.term ω f p.val) ∧
    (∀ A : Q, Summable ((m A).base.term (g A)) ∧ Summable ((m A).term (g A))) ∧
    HasSum (fun A : Q => (mwCoefficient (Y.model A) : ℂ) * (m A).ST (g A))
      ((MovingHaar.ratio e ν hr : ℂ) * M.ellipticTrace Γ ω f) := by
  rw [Comparison, identity_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact (weights m Y hB hwit).moving_haar_iff M N (fun A => (m A).ST (g A)) hr e ν _

end Corrected

namespace MatrixPairing

/-- A single aligned resolution and the arithmetic tests on the marked
embeddings suffice for the conversion on the whole corrected family. -/
theorem NormMark.corrected_iff [IsTopologicalGroup W] [BaireSpace W]
    {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} {A₀ : EllipticEndoscopy L}
    {P₀ : MatrixPairing A₀.E.torus A₀.M.group U} {p : EllipticPoint hG θ}
    {R : Kappa.Resolution p} (h₀ : P₀.NormMark) (r : A₀.E.torus.InnerTorusAlignment D R)
    (hB : B.toMatrixLGroup.IsReductiveModel) {a : Q → W → ComplexGL B.n}
    {d : ∀ A, EndoscopicDatum B (a A)}
    (P : ∀ A : Q, MatrixPairing A.val.E.torus A.val.M.group (d A))
    (agree : ∀ A, P₀.CompatibleEmbedding (P A)) (marks : ∀ A, (P A).AmbientMarking)
    (functorial : ∀ A : Q, A.val.I.Functorial A.val.I)
    (tests : ∀ A, ∃ level : (P A).ArithmeticLevel, (P A).ArithmeticTests (P A) level)
    (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ) (hΓ : IsGamma hG θ Γ)
    (hw : TrivialOnRational ω) (hf : IsTest hG f) :
    Corrected.Comparison M N m f g Γ ↔ Corrected.Normalized (family P) M N m f g Γ := by
  let Y := h₀.weightedFamily (A := fun A : Q => A.val) r hB M P agree
    (fun A => (m A).base) marks functorial tests
  exact Corrected.comparison_iff (family P) hB Y.witness hθ hr hΓ hw hf

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
