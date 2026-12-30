import Langlands.Stabilization.TwistedElliptic.RationalGaugeProduct
import Langlands.Stabilization.TwistedElliptic.TraceDensityChartField
import Langlands.GroupScheme.Lie.RepresentationDifferential

/-! # Finite products in a rational Lie basis and relative Tamagawa numbers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F]

/-- A fixed additive reference measure in each parameter dimension. -/
def additiveBall (K : Type u) [NontriviallyNormedField K] [ProperSpace K]
    (d : ℕ) (r : ℝ) : ℝ :=
  letI := borel (Fin d → K)
  letI : BorelSpace (Fin d → K) := ⟨rfl⟩
  (Measure.addHaar (Metric.ball (0 : Fin d → K) r)).toReal

/-- Coordinate volumes before convergence factors. -/
def gaugeBall : Place F → ℕ → ℝ → ℝ
  | .inl w =>
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    letI := (ChartField.infinitePlace w).1
    additiveBall w.Completion
  | .inr v =>
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    letI := (ChartField.finitePlace v).1
    additiveBall (FiniteCompletion F v)

/-- A compact rectangle, an adelic measure of known positive strip covolume
and local Haar measures in rational coordinates. No product law is assumed. -/
structure GaugeLevel (A : GroupScheme (Spec (CommRingCat.of F))) (d : ℕ) where
  reductive : IsConnectedReductive A
  n : ℕ
  ρ : MatrixRepresentation A (Fin n)
  closed : IsClosedSubgroup ρ
  X : Fin d → Matrix (Fin n) (Fin n) F
  basis : letI := reductive.isAffineHom
          ∃ b : Module.Basis (Fin d) F (Additive (lieKernel A F)),
            X = fun i => ρ.kernelDifferential F (b i)
  K : Set (AdelicGroupPoints F A)
  compact : IsCompact K
  nhds : K ∈ 𝓝 1
  rectangle : ∃ U : ∀ p, Set (PlaceGroupPoints F A p),
    ∀ x, x ∈ K ↔ ∀ p, AdelicGroupPoints.atPlace F A p x ∈ U p
  m : Measure (⊤ : Subgroup (AdelicGroupPoints F A))
  haar : m.IsHaarMeasure
  t : ℝ
  strip : IsCovolume (m.map Subtype.val) t
  dm : ∀ p, Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p)
  slice : ∀ p, (dm p).IsHaarMeasure
  gauge : ∀ p, GaugeMeasureAt ⊤ ρ X gaugeBall dm p

/-- The strip mass after replacing the mass of the rectangle by its finite
product of local masses. -/
def GaugeLevel.volume {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}
    (a : GaugeLevel A d) (s : Finset (Place F)) : ℝ :=
  a.t * (∏ p ∈ s, sliceMass a.dm p a.K) / ((a.m.map Subtype.val) a.K).toReal

/-- The group `C` is a simply connected cover of the derived group of `A`. -/
def CoversDerived (C A : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ A) (π : C ⟶ D),
    IsDerivedSubgroup i ∧ IsSimplyConnectedCover π

end TraceDensity

/-- The equal-dimensional ratio form of the simply connected volume theorem. -/
def SimplyConnectedGaugeRatioStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A B : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ}, IsSimplyConnected A → IsSimplyConnected B →
    ∀ (a : GaugeLevel A d) (b : GaugeLevel B d),
      Tendsto (fun s => a.volume s / b.volume s) atTop (𝓝 1)

/-- The relative Tamagawa formula in equal dimensions with isomorphic
geometric character modules, keeping the two simply connected factors. -/
def RelativeGaugeRatioStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A B : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel A d) (b : GaugeLevel B d), SameCharacters A B →
    ∀ (v w : ℝ), 0 < v → 0 < w → HasConnectedOrder a.reductive v →
      HasConnectedOrder b.reductive w →
    ∃ (C D : GroupScheme (Spec (CommRingCat.of F))) (e : ℕ)
      (c : GaugeLevel C e) (f : GaugeLevel D e), CoversDerived C A ∧ CoversDerived D B ∧
      Tendsto (fun s => (a.volume s / b.volume s) / (c.volume s / f.volume s)) atTop (𝓝 (v / w))

/-- Common local normalizations from the relative formula and the simply
connected volume ratio. -/
def RationalGaugeProductReductionStatement : Prop :=
  SimplyConnectedGaugeRatioStatement.{u} → RelativeGaugeRatioStatement.{u} →
    RationalGaugeProductStatement.{u}

end Langlands.Stabilization.TwistedElliptic
