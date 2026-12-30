import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReduction
import Langlands.Stabilization.TwistedElliptic.TraceDensityInsertion
import Langlands.GroupScheme.Rational.CharacterGaloisAction

/-! # A trace product criterion for the connected Tamagawa normalization -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u v

namespace TraceDensity

/-- The small ball mass relative to the common parameter volume recovers
    the trace density. At least one nonsingular chart must exist. -/
def LocalTraceMeasure {B : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
    {K : Type u} [NontriviallyNormedField K] {n : ℕ} (S : Subgroup B)
    (M : B → Matrix (Fin n) (Fin n) K) (mult : ℕ) (vol : ℕ → ℝ → ℝ) (m : Measure S) : Prop :=
  (∃ (d : ℕ) (c : Chart S M d), c.gram.det ≠ 0) ∧
  ∀ (d : ℕ) (c : Chart S M d), c.gram.det ≠ 0 →
    Tendsto (fun r => (m (Subtype.val ⁻¹' c.tube {1} r)).toReal / vol d r)
      (𝓝[>] 0) (𝓝 (c.density mult))

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}

/-- Local trace normalization with the multiplicity used in `RatioAt`. -/
def TraceMeasureAt (S : Subgroup (AdelicGroupPoints F H)) (ρ : MatrixRepresentation H (Fin n))
    (vol : Place F → ℕ → ℝ → ℝ) (dm : ∀ p, Measure (atOnly S p)) : Place F → Prop
  | .inl w =>
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    LocalTraceMeasure (K := w.Completion) (atOnly S (.inl w))
      (fun g => (ρ.affineMatrix (CommAlgCat.of F w.Completion)
        (AdelicGroupPoints.atInfinitePlace F H w g)).val) w.mult (vol (.inl w)) (dm (.inl w))
  | .inr v =>
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    LocalTraceMeasure (K := FiniteCompletion F v) (atOnly S (.inr v))
      (fun g => (ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))
        (AdelicGroupPoints.atFinitePlace F H v g)).val) 1 (vol (.inr v)) (dm (.inr v))

/-- The product of normalized local measures away from a growing finite set
    has mass tending to one on a compact identity neighborhood. -/
def BoxMeasures.UnitLimit {S : Subgroup (AdelicGroupPoints F H)}
    {m : Measure S} {dm : ∀ p, Measure (atOnly S p)} (b : BoxMeasures m dm) : Prop :=
  ∃ C : Set (AdelicGroupPoints F H), IsCompact C ∧ C ∈ 𝓝 1 ∧
    Tendsto (fun s => (b.away s (Subtype.val ⁻¹' C)).toReal) atTop (𝓝 1)

/-- A product presentation of a measure supported on a closed adelic subgroup. -/
def IsTraceProduct (S : Subgroup (AdelicGroupPoints F H)) (ρ : MatrixRepresentation H (Fin n))
    (vol : Place F → ℕ → ℝ → ℝ) (ν₀ : AdelicMeasure H) : Prop :=
  ∃ (m : Measure S) (dm : ∀ p, Measure (atOnly S p)) (b : BoxMeasures m dm),
    m.IsHaarMeasure ∧ m.map Subtype.val = ν₀ ∧
    (∀ p, TraceMeasureAt S ρ vol dm p) ∧ b.UnitLimit

/-- Equivalence of geometric character lattices with their coefficient actions. -/
def SameCharacters {F : Type u} [Field F] (G A : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∃ e : rationalCharacters (overClosure G) ≃+ rationalCharacters (overClosure A),
    ∀ (σ : Gal F) (χ : rationalCharacters (overClosure G)),
      e (rationalCharacters.galoisRepresentation F (AlgebraicClosure F) G σ χ) =
        rationalCharacters.galoisRepresentation F (AlgebraicClosure F) A σ (e χ)

end TraceDensity

/-- A single choice of parameter volumes for a fixed geometric character module
    gives the cohomological covolume on each connected reductive group. -/
def ConnectedTraceProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∃ vol : Place F → ℕ → ℝ → ℝ,
    ∀ {A : GroupScheme (Spec (CommRingCat.of F))} (hA : IsConnectedReductive A),
      SameCharacters G A → ∀ (v : ℝ), 0 < v → HasConnectedOrder hA v →
    ∀ {H : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive H →
    ∀ (a : A ⟶ H), IsClosedSubgroup a →
    ∀ (n : ℕ) (ρ : MatrixRepresentation H (Fin n)), IsClosedSubgroup ρ →
    ∃ da : AdelicMeasure A, IsCovolume da v ∧
      IsTraceProduct (adelicImage a) ρ vol (da.map (AdelicGroupPoints.map F A H a))

/-- Passage from a group product formula to diagonal stabilizer transport. -/
def InnerTamagawaDensityReductionStatement : Prop :=
  ConnectedTraceProductStatement.{u} → InnerTamagawaDensityStatement.{u}

end Langlands.Stabilization.TwistedElliptic
