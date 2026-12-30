import Langlands.Stabilization.TwistedElliptic.IntrinsicTraceProduct
import Langlands.Stabilization.TwistedElliptic.TraceDensityGram

/-! # A product of gauge measures specified by a rational tangent frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u v

namespace TraceDensity

/-- One identity chart with the prescribed tangent matrices and the parameter
    volume as its first-order mass. -/
def LocalGaugeMeasure {B : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
    {K : Type u} [NontriviallyNormedField K] {d n : ℕ} (S : Subgroup B)
    (M : B → Matrix (Fin n) (Fin n) K) (X : Fin d → Matrix (Fin n) (Fin n) K)
    (vol : ℕ → ℝ → ℝ) (m : Measure S) : Prop :=
  ∃ c : Chart S M d, c.tangent = X ∧
    Tendsto (fun r => (m (Subtype.val ⁻¹' c.tube {1} r)).toReal / vol d r) (𝓝[>] 0) (𝓝 1)

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {n d : ℕ}

/-- Use a single family of rational matrices at all completions. -/
def GaugeMeasureAt (S : Subgroup (AdelicGroupPoints F A)) (ρ : MatrixRepresentation A (Fin n))
    (X : Fin d → Matrix (Fin n) (Fin n) F) (vol : Place F → ℕ → ℝ → ℝ)
    (dm : ∀ p, Measure (atOnly S p)) : Place F → Prop
  | .inl w =>
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    LocalGaugeMeasure (K := w.Completion) (atOnly S (.inl w))
      (fun g => (ρ.affineMatrix (CommAlgCat.of F w.Completion)
        (AdelicGroupPoints.atInfinitePlace F A w g)).val)
      (fun i => (algebraMap F w.Completion).mapMatrix (X i)) (vol (.inl w)) (dm (.inl w))
  | .inr v =>
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    LocalGaugeMeasure (K := FiniteCompletion F v) (atOnly S (.inr v))
      (fun g => (ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))
        (AdelicGroupPoints.atFinitePlace F A v g)).val)
      (fun i => (algebraMap F (FiniteCompletion F v)).mapMatrix (X i)) (vol (.inr v)) (dm (.inr v))

/-- A product on the full adelic group in rational tangent coordinates. -/
def IsGaugeProduct (ρ : MatrixRepresentation A (Fin n)) (vol : Place F → ℕ → ℝ → ℝ)
    (da : AdelicMeasure A) : Prop :=
  ∃ (d : ℕ) (X : Fin d → Matrix (Fin n) (Fin n) F), (gramOf X).det ≠ 0 ∧
    ∃ (m : Measure (⊤ : Subgroup (AdelicGroupPoints F A)))
      (dm : ∀ p, Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p)) (b : BoxMeasures m dm),
      m.IsHaarMeasure ∧ m.map Subtype.val = da ∧ (∀ p, GaugeMeasureAt ⊤ ρ X vol dm p) ∧ b.UnitLimit

end TraceDensity

/-- The connected cohomological covolume is realized by a gauge product whose
    parameter volumes are common to a geometric character module. -/
def RationalGaugeProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∃ vol : Place F → ℕ → ℝ → ℝ,
    ∀ {A : GroupScheme (Spec (CommRingCat.of F))} (hA : IsConnectedReductive A),
      SameCharacters G A → ∀ (v : ℝ), 0 < v → HasConnectedOrder hA v →
    ∀ (n : ℕ) (ρ : MatrixRepresentation A (Fin n)), IsClosedSubgroup ρ →
    ∃ da : AdelicMeasure A, IsCovolume da v ∧ IsGaugeProduct ρ vol da

/-- Rational gauge coordinates suffice for the trace product formula. -/
def IntrinsicTraceProductReductionStatement : Prop :=
  RationalGaugeProductStatement.{u} → IntrinsicTraceProductStatement.{u}

end Langlands.Stabilization.TwistedElliptic
