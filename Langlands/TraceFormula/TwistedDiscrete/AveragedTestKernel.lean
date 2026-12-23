import Langlands.TraceFormula.TwistedDiscrete.TranslatedRestriction
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass
import Langlands.Global.InfiniteAdelicRestrictionSmooth
import Langlands.Global.AdelicInducedInnerProductIntegrable

/-! # Averaging translated discrete kernels over an auxiliary compact space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InducedInnerProductIntegrable

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {K U : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  (ν : Measure K) [IsProbabilityMeasure ν] (α : Measure U) [IsFiniteMeasure α]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Operators

omit [CompleteSpace E] in
private theorem norm_sq_integral_le {g : U → E} (hg : Continuous g) :
    ‖∫ u, g u ∂α‖ ^ 2 ≤ α.real univ * ∫ u, ‖g u‖ ^ 2 ∂α := by
  have hi : MemLp g 2 α := hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := α) Real.HolderConjugate.two_two
    (f := fun u => ‖g u‖) (g := fun _ => (1 : ℝ)) (by simpa using hi.norm) (by simp [memLp_const])
  have hnorm : ‖∫ u, g u ∂α‖ ≤
      Real.sqrt (∫ u, ‖g u‖ ^ 2 ∂α) * Real.sqrt (α.real univ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa [Real.rpow_two, Real.sqrt_eq_rpow, smul_eq_mul] using h
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (by positivity), mul_comm]

private theorem adjoint_integral_apply {A : U → E →L[ℂ] E} (hA : Continuous A) (v : E) :
    (∫ u, A u ∂α).adjoint v = ∫ u, (A u).adjoint v ∂α := by
  let L : (E →L[ℂ] E) →L⋆[ℂ] (E →L[ℂ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hi : Integrable A α := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ u, (A u).adjoint ∂α) = (∫ u, A u ∂α).adjoint :=
    L.integral_comp_commSL (by simp) hi
  rw [← h]
  exact ContinuousLinearMap.integral_apply (L.integrable_comp hi) v

/-- Integrate the operator entries of a continuous kernel over a finite measure
on a compact parameter space. The measure need not be normalized. -/
def averagedKernel (A : C((K × K) × U, E →L[ℂ] E)) : C(K × K, E →L[ℂ] E) where
  toFun p := ∫ u, A (p, u) ∂α
  continuous_toFun := by
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (f := fun p u => A (p, u)) isCompact_univ
      A.continuous.continuousOn (fun _ u _ h => (h (mem_univ u)).elim)


omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
/-- Evaluate an averaged entry and transport the result by a bounded linear map. -/
theorem map_averagedKernel_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (A : C((K × K) × U, E →L[ℂ] E)) (L : E →L[ℂ] V)
    (p : K × K) (v : E) : L (averagedKernel α A p v) = ∫ u, L (A (p, u) v) ∂α := by
  have ha : Continuous fun u => A (p, u) := A.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun u => A (p, u)) α :=
    ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun u => A (p, u) v) α :=
    (ha.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change L ((∫ u, A (p, u) ∂α) v) = _
  rw [ContinuousLinearMap.integral_apply hi, ← L.integral_comp_comm hv]

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
/-- A uniform finite sum bound for the squared adjoint rows survives integration,
with a factor of the squared mass. -/
theorem averagedKernel_adjoint_sq (A : C((K × K) × U, E →L[ℂ] E))
    (s : Set E) (b : HilbertBasis s ℂ E) (C : ℝ)
    (h : ∀ z, ∀ t : Finset s, ∑ i ∈ t, ‖(A z).adjoint (b i)‖ ^ 2 ≤ C)
    (p : K × K) (t : Finset s) :
    ∑ i ∈ t, ‖(averagedKernel α A p).adjoint (b i)‖ ^ 2 ≤ α.real univ * (α.real univ * C) := by
  have ha : Continuous fun u => A (p, u) := A.continuous.comp (continuous_const.prodMk continuous_id)
  have hc (i : s) : Continuous fun u => (A (p, u)).adjoint (b i) :=
    (ContinuousLinearMap.adjoint.continuous.comp ha).clm_apply continuous_const
  have hi (i : s) : Integrable (fun u => ‖(A (p, u)).adjoint (b i)‖ ^ 2) α :=
    ((hc i).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∑ i ∈ t, α.real univ * ∫ u, ‖(A (p, u)).adjoint (b i)‖ ^ 2 ∂α := by
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖(∫ u, A (p, u) ∂α).adjoint (b i)‖ ^ 2 ≤ _
      rw [adjoint_integral_apply α ha]
      exact norm_sq_integral_le α (hc i)
    _ = α.real univ * ∫ u, ∑ i ∈ t, ‖(A (p, u)).adjoint (b i)‖ ^ 2 ∂α := by
      rw [← Finset.mul_sum, integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [integral_const, smul_eq_mul] using integral_mono
        (integrable_finsetSum t (fun i _ => hi i)) (integrable_const C) (fun u => h (p, u) t)

end Operators

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {e : ℕ}
  {hs : SmoothOfRelativeDimension e M.X.hom}
  {ρ : Representation ℂ (AdelicGroupPoints F M) E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) Measure.haar)
  {W : Submodule ℂ E} [CompleteSpace W]

/-- The averaged compact picture kernel is Hilbert–Schmidt on the full `L²`
space of functions valued in an invariant subspace of the discrete part. -/
theorem CountedDiscreteSpectrum.isHilbertSchmidt_averagedKernel
    (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (hle : W ≤ discretePart ρ)
    (R : CountedDiscreteSpectrum hs ρ) {q : (K × K) × U → CompactTest F M}
    (hq : IsEllipticTestFamily hs R.X q) :
    IsHilbertSchmidt (continuousOperatorKernel ν (averagedKernel α
      (⟨fun z => testCompression hρ hm W (q z), hq.continuous hρ hm⟩ :
        C((K × K) × U, W →L[ℂ] W)))) := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ W
  obtain ⟨C, hC⟩ := R.uniform_adjoint_sq hρ hm hW hle hq s b
  let A : C((K × K) × U, W →L[ℂ] W) :=
    ⟨fun z => testCompression hρ hm W (q z), hq.continuous hρ hm⟩
  exact isHilbertSchmidt_continuousOperatorKernel ν (averagedKernel α A) s b
    (α.real univ * (α.real univ * C)) (fun x y => averagedKernel_adjoint_sq α A s b C hC (x, y))

variable {hM : IsConnectedReductive M}
local notation "H" => AdelicGroupPoints F M
local notation "L²" => Lp ℂ 2 (canonicalMeasure F M)
local notation "Disc" => discreteSpectrum F M hM
local notation "π₀" => canonicalL2RightAction F M centralSplitTorusCharacter hM

/-- On the ordinary discrete subspace the averaged kernel has the expected
iterated integral, computed in the ambient canonical quotient. -/
theorem CanonicalDiscreteTraceClass.exists_averagedKernel (ht : CanonicalDiscreteTraceClass hM)
    (hs : SmoothOfRelativeDimension e M.X.hom) (q : (K × K) × U → CompactTest F M)
    (hq : ∀ {n : ℕ} (X : Fin n → smoothModel F e), IsEllipticTestFamily hs X q) :
    ∃ A : C(K × K, Disc →L[ℂ] Disc), IsHilbertSchmidt (continuousOperatorKernel ν A) ∧
      ∀ p (v : Disc), (A p v : L²) = ∫ u, ∫ m, (q (p, u)).val m • π₀ m (v : L²)
        ∂(Measure.haar : Measure H) ∂α := by
  obtain ⟨R⟩ := (nonempty_countedSpectrum_iff_canonicalTraceClass (hG := hM) hs).mpr ht
  have hπ := norm_canonicalL2RightAction hM
  have hm : ∀ x, AEStronglyMeasurable (fun m => π₀ m x) (Measure.haar : Measure H) :=
    fun x => (continuous_canonicalL2RightAction_orbit hM x).aestronglyMeasurable
  let A : C((K × K) × U, Disc →L[ℂ] Disc) :=
    ⟨fun z => testCompression hπ hm (Disc) (q z), (hq R.X).continuous hπ hm⟩
  refine ⟨averagedKernel α A, R.isHilbertSchmidt_averagedKernel (W := Disc) ν α hπ hm
    (discretePart_invariant π₀ hπ) le_rfl (hq R.X), fun p v => ?_⟩
  change (Disc).subtypeL (averagedKernel α A p v) = _
  rw [map_averagedKernel_apply α A (Disc).subtypeL p v]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
    coe_canonicalDiscreteIntegratedAction (q (p, u)).val (q (p, u)).integrable v)

variable {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] {d : ℕ}

/-- Pulling a complex parameter power back along a group scheme map gives a
smooth adelic weight. Every compact open finite subgroup works on the right. -/
theorem isAdelicSmoothFunction_parameterPower_map (l : M ⟶ P) (lam : ComplexCharacterParameter F P) :
    IsAdelicSmoothFunction F M (fun m => parameterPower F P lam (map F M P l m)) := by
  refine ⟨(continuous_parameterPower lam).comp (map F M P l).continuous, fun y => ?_, ?_⟩
  · let c := parameterPower F P lam (map F M P l (ofFinite F M y))
    have he : functionInfiniteSlice F M (fun m => parameterPower F P lam (map F M P l m)) y =
        c • (fun x => parameterPower F P lam (map F M P l (ofInfinite F M x))) := by
      funext x
      have hp : pair F M x y = ofFinite F M y * ofInfinite F M x := by
        rw [ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, one_mul, mul_one]
      simp only [functionInfiniteSlice, hp, map_mul, parameterPower_mul, Pi.smul_apply, smul_eq_mul, c]
    rw [he]
    exact Submodule.smul_mem _ c (parameterPower_map_ofInfinite_mem_infinitePlotSmoothFunctions l lam)
  · obtain ⟨V, hV⟩ := FiniteAdelicGroupPoints.exists_isCompact_openSubgroup F M
    have hv := compactSubgroup_le_normOneSubgroup F M (finiteLevel V) (finiteLevel_compact hV)
    exact ⟨V.toSubgroup, V.isOpen, fun y hy m => parameterPower_map_mul_right lam l
      (hv (show ofFinite F M y ∈ finiteLevel V from ⟨y, hy, rfl⟩)) m⟩

/-- Kernel on the compact picture with a Levi parameter power. Both translating
points can vary with the auxiliary variable and with both compact arguments. -/
theorem CanonicalDiscreteTraceClass.exists_parameterKernel (ht : CanonicalDiscreteTraceClass hM)
    (hG : SmoothOfRelativeDimension d G.X.hom) (hs : SmoothOfRelativeDimension e M.X.hom)
    (j : M ⟶ G) [IsClosedImmersion j.hom.hom.left] (l : M ⟶ P) (lam : ComplexCharacterParameter F P)
    (f : CompactTest F G) {a b : (K × K) × U → AdelicGroupPoints F G} (ha : Continuous a)
    (hb : Continuous b) :
    ∃ A : C(K × K, Disc →L[ℂ] Disc), IsHilbertSchmidt (continuousOperatorKernel ν A) ∧
      ∀ p (v : Disc), (A p v : L²) = ∫ u, ∫ m,
        (parameterPower F P lam (map F M P l m) *
          f.val (a (p, u) * map F M G j m * b (p, u))) • π₀ m (v : L²)
          ∂(Measure.haar : Measure H) ∂α := by
  obtain ⟨q, hq, hx⟩ := exists_translatedRestriction_family j f ha hb
    (isAdelicSmoothFunction_parameterPower_map l lam) hG hs
  obtain ⟨A, hA, he⟩ := ht.exists_averagedKernel ν α hs q hx
  refine ⟨A, hA, fun p v => ?_⟩
  simpa only [hq, translatedRestriction] using he p v

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
