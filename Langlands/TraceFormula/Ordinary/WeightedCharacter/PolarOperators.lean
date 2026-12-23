import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisRatio
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularNormalization
import Langlands.Representation.Plancherel.UnramifiedOperatorFamilies

/-! # Analytic normalization of a rank-one pair of rational operators -/

noncomputable section
open Langlands.Plancherel
open scoped NNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open UnramifiedOperatorFamily
universe u u' v w

/-- The value of a regular fraction on a complex parameter line. -/
def lineFraction {G : Type u} [Group G] [TopologicalSpace G] {κ : Type u'}
    {ν : κ → (G →* ℝ≥0ˣ)} (χ : ℂ → unramifiedCharacters ν)
    (n d : unramifiedRegularFunctions ν) (z : ℂ) : ℂ :=
  n.val (χ z) / d.val (χ z)

/-- The common clearing divides the inverse scalar numerator twice. -/
def SquareClearing {G : Type u} [Group G] [TopologicalSpace G] {κ : Type u'}
    {ν : κ → (G →* ℝ≥0ˣ)} (q n : unramifiedRegularFunctions ν) : Prop :=
  q ^ 2 ∣ n

/-- A rational presentation for `q J` with denominator regular and nonzero
throughout the imaginary axis. The uncleared operator `J` is only given on `D`. -/
def ClearedLine {G : Type u} [Group G] [TopologicalSpace G] {κ : Type u'}
    {ν : κ → (G →* ℝ≥0ˣ)} (χ : ℂ → unramifiedCharacters ν)
    (q : unramifiedRegularFunctions ν) {D : Set ℝ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] (J : D → V →ₗ[ℂ] W) : Prop :=
  ∃ (b : unramifiedRegularFunctions ν) (N : unramifiedCharacters ν → V →ₗ[ℂ] W),
    (∀ t, b.val (χ (axis t)) ≠ 0) ∧
    IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
    ∀ t : D, N (χ (axis t)) = b.val (χ (axis t)) • q.val (χ (axis t)) • J t

/-- The forward and reverse normalized intertwiners on a parameter line. -/
def HasPolarOperators {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {D : Set ℝ} (J : D → V →ₗ[ℂ] W) (J' : D → W →ₗ[ℂ] V) (μ : ℂ → ℂ) : Prop :=
  ∃ (r s : ℂ → ℂ) (U : ℝ → V ≃ₗᵢ[ℂ] W),
    IsOppositePair r s ∧
    (∀ t, μ (axis t) ≠ 0 →
      RegularFactors (fun x => r (axis (t + x))) (fun x => s (axis (t + x)))
        (fun x => μ (axis (t + x)))) ∧
    (∀ t : D, (U t).toLinearIsometry.toLinearMap = (r (axis t))⁻¹ • J t ∧
      (U t).symm.toLinearIsometry.toLinearMap = (s (axis t))⁻¹ • J' t) ∧
    (∀ z, AnalyticOnNhd ℝ (fun t => U t z) Set.univ) ∧
    (∀ z, AnalyticOnNhd ℝ (fun t => (U t).symm z) Set.univ)

/-- A common clearing for the two rational operators and the inverse
round-trip scalar gives analytic isometric equivalences on the entire axis. -/
def PolarOperatorsStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {κ : Type u'} {ν : κ → (G →* ℝ≥0ˣ)}
    (χ : ℂ → unramifiedCharacters ν),
    (∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation ν g (χ z)) Set.univ) →
    ∀ q n d : unramifiedRegularFunctions ν,
    SquareClearing q n → (∀ t, d.val (χ (axis t)) ≠ 0) →
    (∃ C : ℝ, ∀ t, ‖q.val (χ (axis t))‖ ^ 2 * ‖d.val (χ (axis t))‖ ≤
      C * ‖n.val (χ (axis t))‖) →
    (∀ t, lineFraction χ n d (axis t) = (‖lineFraction χ n d (axis t)‖ : ℂ)) →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (D : Set ℝ), Dense D → (∀ t : D, n.val (χ (axis t)) ≠ 0) →
    ∀ (J : D → V →ₗ[ℂ] W) (J' : D → W →ₗ[ℂ] V),
    ClearedLine χ q J → ClearedLine χ q J' →
    (∀ t : D, ∀ z, ‖lineFraction χ n d (axis t)‖ * ‖J t z‖ ^ 2 = ‖z‖ ^ 2) →
    (∀ t : D, ∀ z, lineFraction χ n d (axis t) • J t (J' t z) = z) →
    HasPolarOperators J J' (lineFraction χ n d)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
