import Langlands.TraceFormula.Ordinary.IntertwiningBounds
import Langlands.TraceFormula.Ordinary.BranchIntegral

/-! # Passage from the projected global operator sum to the invariant expansion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

open LeviSystem

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (W : L.CharacterData.{0,v})
  {N : S.Levi} (f : L.Tests N)

/-- Analytic and representation-theoretic inputs to splitting the operator
expansion of one test. The induced models can be chosen at its level. -/
structure IntertwiningComparison where
  pairing : D.HeightPairing
  axes : D.NormalizedAxes
  model : ∀ (M : S.Levi) (h : M ≤ N), IntertwiningData.{v,w} C h
  ramified : ∀ M h (σ : (C.component M).support t), ¬ (C.level M).Unramified σ.val →
    ∀ᵐ η ∂P.axis h, ((model M h).induced σ η).action f = 0
  split : ∀ M h (σ : C.Spherical M), ∀ᵐ η ∂P.axis h,
    ((model M h).induced σ.val η).weight = ∑ K, (model M h).piece D σ η K
  bounds : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    (model M (i.trans k)).DerivativeBounds D f i k σ
  support : ∀ M K (i : M ≤ K) (k : K ≤ N),
    {σ : C.Spherical M | ∃ η, ((model M (i.trans k)).induced σ.val η).action f ≠ 0}.Finite ∨
      Summable (fun σ => (bounds M K i k σ).cost pairing)
  fibre : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M), ∀ᵐ ξ ∂P.axis i,
    (∫ ψ, (model M (i.trans k)).localTrace f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
      W.weighted N K k (P.branch i (C.inside M σ) ξ) f
  countable : ∀ M : S.Levi, M ≤ N → Countable (C.Spherical M)
  regular : ∀ M K (i : M ≤ K), K ≤ N → ∀ ρ : P.disc M,
    ∀ᵐ ξ ∂P.axis i, D.Regular i ρ ξ (P.branch i ρ ξ)
  measurable : ∀ K (k : K ≤ N),
    StronglyMeasurable (fun π => spectralCoefficient D K π * W.weighted N K k π f)

namespace IntertwiningComparison

/-- One contribution to the measure on `K`, without either Weyl weight. -/
def pairIntegral (M K : S.Levi) : ℂ :=
  if i : M ≤ K then ∫ π, spectralCoefficient D K π * weightedTerm W.values N K π f ∂P.induced i
  else 0

variable {D W f} (T : IntertwiningComparison D W f)

/-- The right hand side of (3.14) on the given induced models. -/
def globalSum : ℂ := ∑ M : S.Levi, S.weight N M * if h : M ≤ N then
  ∑' σ, ∫ η, (T.model M h).globalTerm f σ η ∂P.axis h else 0

include T in
theorem branch (M K : S.Levi) (i : M ≤ K) (k : K ≤ N) :
    C.BranchComparison i (fun π => spectralCoefficient D K π * W.weighted N K k π f)
      (D.branchTerm i (fun π => W.weighted N K k π f)) := by
  refine D.branchComparison i _ (T.measurable K k) (T.countable M (i.trans k))
    (T.regular M K i k) ?_ ?_
  · intro σ
    refine (OutsideData.integrable_fibre T.pairing i k σ _ T.axes
      ((T.bounds M K i k σ).integrable T.pairing)).congr ?_
    filter_upwards [T.fibre M K i k σ] with ξ he
    rw [he, OutsideData.branchTerm]
  · rcases T.support M K i k with hf | hs
    · exact (T.model M (i.trans k)).summable_orbit_of_finite D f i k W (T.fibre M K i k) hf
    · exact (T.model M (i.trans k)).summable_orbit D f i k T.pairing T.axes W
        (T.bounds M K i k) (T.fibre M K i k) hs

include T in
theorem integrable (K : S.Levi) (k : K ≤ N) :
    Integrable (fun π => spectralCoefficient D K π * W.weighted N K k π f)
      (P.spectralMeasure K) :=
  P.integrable_iff.mpr fun M i => (T.branch M K i k).integrable

include T in
theorem hasSum_pair (M K : S.Levi) :
    HasSum (D.splitTerm W N M f K) (pairIntegral D W f M K) := by
  by_cases i : M ≤ K
  · by_cases k : K ≤ N
    · unfold OutsideData.splitTerm
      simpa only [pairIntegral, weightedTerm, CharacterData.values, dite_eq_left i, dite_eq_left k,
        OutsideData.branchTerm] using (T.branch M K i k).hasSum
    · unfold OutsideData.splitTerm
      simp [pairIntegral, weightedTerm, i, k]
  · unfold OutsideData.splitTerm
    simp [pairIntegral, i]

include T in
theorem hasSum_global (M : S.Levi) (h : M ≤ N) :
    HasSum (fun σ => ∫ η, (T.model M h).globalTerm f σ η ∂P.axis h)
      (∑ K, pairIntegral D W f M K) := by
  apply (hasSum_subtype_iff_of_support_subset (f := fun σ =>
    ∫ η, (T.model M h).globalTerm f σ η ∂P.axis h)
    (s := {σ : (C.component M).support t | (C.level M).Unramified σ.val}) ?_).mp
  · refine (hasSum_sum (s := Finset.univ) (f := fun K => D.splitTerm W N M f K)
      (fun K _ => T.hasSum_pair M K)).congr_fun fun σ => ?_
    exact ((T.model M h).integral_globalTerm D W f T.pairing T.axes
      (fun K i k τ => (T.bounds M K i k τ).integrable T.pairing)
      (fun K i k => T.fibre M K i k) σ (T.split M h σ))
  · intro σ hσ
    by_contra hr
    exact hσ ((T.model M h).ramified_zero f σ (T.ramified M h σ hr))

theorem globalSum_eq : T.globalSum = ∑ M, S.weight N M * ∑ K, pairIntegral D W f M K := by
  unfold globalSum
  refine Finset.sum_congr rfl fun M _ => congrArg (S.weight N M * ·) ?_
  by_cases h : M ≤ N
  · rw [dite_eq_left h, (T.hasSum_global M h).tsum_eq]
  · rw [dite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases i : M ≤ K
    · have k : ¬ K ≤ N := fun hk => h (i.trans hk)
      simp [pairIntegral, weightedTerm, i, k]
    · simp [pairIntegral, i]

include T in
theorem intermediate (K : S.Levi) :
    (∫ π, spectralCoefficient D K π * weightedTerm W.values N K π f ∂P.spectralMeasure K) =
      ∑ M, S.weight K M * pairIntegral D W f M K := by
  by_cases k : K ≤ N
  · simp only [weightedTerm, CharacterData.values, dite_eq_left k]
    rw [P.integral_spectralMeasure (T.integrable K k)]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases i : M ≤ K
    · simp only [pairIntegral, dite_eq_left i, weightedTerm, dite_eq_left k, CharacterData.values]
      rw [P.integral_induced i (T.branch M K i k).integrable]
    · simp [i, pairIntegral]
  · rw [show (fun π => spectralCoefficient D K π * weightedTerm W.values N K π f) =
        (fun _ => 0) from by ext; simp [weightedTerm, k], integral_zero]
    symm
    refine Finset.sum_eq_zero fun M _ => ?_
    by_cases i : M ≤ K <;> simp [pairIntegral, weightedTerm, i, k]

theorem weighted : T.globalSum = spectralSum P.spectralMeasure (spectralCoefficient D)
    (weightedTerm W.values) N f := by
  rw [T.globalSum_eq, spectralSum]
  simp_rw [T.intermediate, Finset.mul_sum, ← mul_assoc, LeviSystem.weight_mul]
  exact Finset.sum_comm

variable (U : ∀ (N : S.Levi) (f : L.Tests N), IntertwiningComparison D W f)
  (Q : B.Spectra) (hJ : ∀ N (f : L.Tests N),
    (B.group N).JAt (Q N) (L.atLevi N) t f = (U N f).globalSum)

include U in
theorem absolute (M : S.Levi) (g : L.Tests S.ambient) :
    Integrable (fun π => ‖spectralCoefficient D M π‖ * ‖invariantCharacter W M π g‖)
      (P.spectralMeasure M) :=
  integrable_norm_invariantCharacter W P.spectralMeasure (spectralCoefficient D)
    (fun J K k x => (U J x).integrable K k) M g

include hJ in
theorem invariant (g : L.Tests S.ambient) :
    invariantAt W.transforms Q t g = ∑ M, S.weight S.ambient M *
      ∫ π, spectralCoefficient D M π * invariantCharacter W M π g ∂P.spectralMeasure M :=
  invariantAt_expansion W P.spectralMeasure (spectralCoefficient D)
    (fun J K k x => (U J x).integrable K k) Q t
    (fun J x => (hJ J x).trans (U J x).weighted) g

open OutsideData in
include hJ in
theorem invariant_split (g : L.Tests S.ambient)
    (hg : (C.component S.ambient).Estimated t
      ((C.level S.ambient).lift (componentTest C S.ambient g)))
    (htr : ∀ σ : C.Spherical S.ambient, σ.val.val.character (C.component S.ambient).dg
      ((C.level S.ambient).lift (componentTest C S.ambient g)).val =
        W.ordinary S.ambient (C.inside S.ambient σ).val g) :
    invariantAt W.transforms Q t g =
      (C.component S.ambient).discreteAt t (C.level S.ambient) (componentTest C S.ambient g) +
      (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        pairIntegral D W g M S.ambient) +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∫ π, spectralCoefficient D M π * invariantCharacter W M π g ∂P.spectralMeasure M := by
  rw [invariantAt_split W P.spectralMeasure (spectralCoefficient D)
    (fun J K k x => (U J x).integrable K k) Q t (fun J x => (hJ J x).trans (U J x).weighted) g]
  have he := (U S.ambient g).intermediate S.ambient
  simp only [weightedTerm, dite_eq_left le_rfl, CharacterData.values,
    SpectralOperators.weighted_self] at he
  have hd := ((U S.ambient g).hasSum_pair S.ambient S.ambient).unique
    (D.discrete_part W S.ambient g (componentTest C S.ambient g) hg htr)
  rw [unitaryContribution, he, ← Finset.add_sum_erase _ _ (Finset.mem_univ S.ambient),
    LeviSystem.weight_self, one_mul, hd]

end IntertwiningComparison
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
