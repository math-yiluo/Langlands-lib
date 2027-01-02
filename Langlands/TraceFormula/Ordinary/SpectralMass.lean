import Langlands.TraceFormula.Ordinary.CanonicalSections

/-! # A majorant for the invariant spectral expansion at fixed radius -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open MeasureTheory
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.CanonicalSections

open LeviSystem SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {H : D.HeightPairing}
  {W : L.CharacterData.{0,v}} {Q : B.Spectra.{u}} {N : S.Levi} {f : L.Tests N}
  (X : CanonicalSections H W Q f)

/-- Sum of the original absolute integrals with the measure weights of (3.11). -/
def weightedMass (K : S.Levi) : ℝ :=
  if k : K ≤ N then ∑ M, if i : M ≤ K then ‖S.weight K M‖ * X.mass i k else 0 else 0

variable (Z : ∀ N (g : L.Tests N), CanonicalSections H W Q g)

/-- Replace local subtractions by additions, using the same lifted tests. -/
def invariantMass (K : S.Levi) : ∀ N, L.Tests N → ℝ :=
  wellFounded_lt.fix (C := fun N => L.Tests N → ℝ) fun N prev g =>
    (Z N g).weightedMass K + ∑ R : S.Levi, if h : R < N then prev R h (W.lift N R h g) else 0

theorem invariantMass_eq (K N : S.Levi) (g : L.Tests N) :
    invariantMass Z K N g = (Z N g).weightedMass K + ∑ R : S.Levi,
      if h : R < N then invariantMass Z K R (W.lift N R h g) else 0 := by
  unfold invariantMass
  rw [WellFounded.fix_eq]

/-- The outer Weyl factors in (3.13) act after the local recurrence. -/
def totalMass (N : S.Levi) (g : L.Tests N) : ℝ :=
  ∑ K, ‖S.weight N K‖ * invariantMass Z K N g

omit [NumberField F] in
private theorem weight_norm (K M : S.Levi) : (S.measureWeight K M).toReal = ‖S.weight K M‖ := by
  have h := congrArg norm (S.measureWeight_smul K M 1)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    norm_one, mul_one] using h

variable (hp : ∀ M, (C.component M).FiniteProfiles t)
  {V : S.Levi → Type} [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
  [∀ N, MeasurableSpace (V N)] [∀ N, FiniteDimensional ℝ (V N)] [∀ N, BorelSpace (V N)]
  [∀ N, MeasurableEq (L.Rep N)] {Y : D.InductionParameters V} (hy : Y.Separated)

include X hp hy in
theorem weighted_integrable (K : S.Levi) (k : K ≤ N) :
    Integrable (fun π => Y.coefficient K π * W.weighted N K k π f) (P.spectralMeasure K) :=
  ((X.blocks hp).comparison hp hy).integrable K k

include X hp hy in
theorem weighted_bound (K : S.Levi) :
    (∫ π, ‖Y.coefficient K π * weightedTerm W.values N K π f‖ ∂P.spectralMeasure K) ≤
      X.weightedMass K := by
  by_cases k : K ≤ N
  · simp only [weightedTerm, CharacterData.values, weightedMass, dite_eq_left k]
    have hi := (X.weighted_integrable hp hy K k).norm
    unfold InducingFamilies.spectralMeasure at hi ⊢
    rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
    refine Finset.sum_le_sum fun M _ => ?_
    by_cases i : M ≤ K
    · rw [InducingFamilies.part, dite_eq_left i, dite_eq_left i, integral_smul_measure,
        smul_eq_mul, weight_norm]
      exact mul_le_mul_of_nonneg_left (X.induced_bound hp hy i k) (norm_nonneg _)
    · simp [InducingFamilies.part, i]
  · simp [weightedTerm, weightedMass, k]

private theorem norm_sub_integral {I A : Type*} [Fintype I] [MeasurableSpace A]
    {μ : Measure A} {g : A → ℂ} {b : I → A → ℂ} (hg : Integrable g μ)
    (hb : ∀ i, Integrable (b i) μ) :
    (∫ x, ‖g x - ∑ i, b i x‖ ∂μ) ≤ (∫ x, ‖g x‖ ∂μ) + ∑ i, ∫ x, ‖b i x‖ ∂μ := by
  rw [← integral_finsetSum _ (fun i _ => (hb i).norm),
    ← integral_add hg.norm (integrable_finsetSum _ fun i _ => (hb i).norm)]
  exact integral_mono (hg.sub (integrable_finsetSum _ fun i _ => hb i)).norm
    (hg.norm.add (integrable_finsetSum _ fun i _ => (hb i).norm)) fun x =>
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

include Z hp hy in
theorem invariant_bound (K N : S.Levi) (g : L.Tests N) :
    (∫ π, ‖Y.coefficient K π * invariantCharacterOn W N K π g‖ ∂P.spectralMeasure K) ≤
      invariantMass Z K N g := by
  have hi : ∀ A M (h : M ≤ A) (u : L.Tests A),
      Integrable (fun π => Y.coefficient M π * W.values A M h π u) (P.spectralMeasure M) :=
    fun A M h u => (Z A u).weighted_integrable hp hy M h
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    let b (R : S.Levi) (π : L.Rep K) := Y.coefficient K π *
      (if h : R < N then localTerm W.lift W.values R K π (W.lift N R h g) else 0)
    have hb : ∀ R, Integrable (b R) (P.spectralMeasure K) := by
      intro R
      by_cases h : R < N
      · simp only [b, dite_eq_left h]
        exact integrable_localTerm W.lift W.values P.spectralMeasure Y.coefficient hi R K _
      · simp [b, h]
    rw [invariantMass_eq]
    simp only [invariantCharacterOn, localTerm_eq W.lift W.values N, mul_sub, Finset.mul_sum]
    refine (norm_sub_integral (integrable_weightedTerm W.values P.spectralMeasure
      Y.coefficient hi N K g) hb).trans (add_le_add ((Z N g).weighted_bound hp hy K) ?_)
    refine Finset.sum_le_sum fun R _ => ?_
    by_cases h : R < N
    · simp only [b, dite_eq_left h]
      exact ih R h _
    · simp [b, h]

include Z hp hy in
/-- The absolute integral sum in the invariant expansion is bounded by
original full-axis masses evaluated along the finite descent. -/
theorem expansion_bound (g : L.Tests S.ambient) :
    (invariantAt W.transforms Q t g = ∑ K, S.weight S.ambient K *
      ∫ π, Y.coefficient K π * invariantCharacter W K π g ∂P.spectralMeasure K) ∧
    (∀ K, Integrable (fun π => ‖Y.coefficient K π‖ * ‖invariantCharacter W K π g‖)
      (P.spectralMeasure K)) ∧
    (∑ K, ‖S.weight S.ambient K‖ *
      ∫ π, ‖Y.coefficient K π‖ * ‖invariantCharacter W K π g‖ ∂P.spectralMeasure K) ≤
      totalMass Z S.ambient g := by
  have e := BlockSections.expansion hp hy (fun N f => (Z N f).blocks hp) g
  refine ⟨e.1, e.2, Finset.sum_le_sum fun K _ => ?_⟩
  simp only [← norm_mul]
  exact mul_le_mul_of_nonneg_left (invariant_bound Z hp hy K S.ambient g) (norm_nonneg _)

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.CanonicalSections
