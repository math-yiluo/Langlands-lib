import Langlands.TraceFormula.Ordinary.CompactOperatorKernel
import Langlands.TraceFormula.TwistedDiscrete.InducedHilbertSchmidt
import Langlands.TraceFormula.TwistedDiscrete.LeviSectionSpectrumProof

/-! # Compactness of test operators under parabolic induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped NNReal CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints.ParabolicIwasawaMeasure
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F]
  {G M P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

/-- Compactness of each smooth compact test on the canonical discrete spectrum. -/
def CanonicalCompactTests (hM : IsConnectedReductive M) : Prop :=
  ∀ f : CompactTest F M,
    IsCompactOperator (canonicalDiscreteIntegratedAction F M hM f.val f.integrable)

section Parameter

variable {K U : Type*} [TopologicalSpace K] [TopologicalSpace U] [CompactSpace K]
  [CompactSpace U] [MeasurableSpace U] [BorelSpace U] (α : Measure U) [IsFiniteMeasure α]
  {hM : IsConnectedReductive M} [IsAffine G.X.left] {d e : ℕ}

local notation "B" => AdelicGroupPoints F M
local notation "Disc" => discreteSpectrum F M hM
local notation "L²" => Lp ℂ 2 (canonicalMeasure F M)
local notation "π₀" => canonicalL2RightAction F M centralSplitTorusCharacter hM

/-- Averaging a continuous family of translated restrictions with the Levi
parameter weight gives a continuous kernel with compact entries. -/
theorem CanonicalCompactTests.exists_parameterKernel (ht : CanonicalCompactTests hM)
    (hG : SmoothOfRelativeDimension d G.X.hom) (hs : SmoothOfRelativeDimension e M.X.hom)
    (j : M ⟶ G) [IsClosedImmersion j.hom.hom.left] (l : M ⟶ P) (lam : ComplexCharacterParameter F P)
    (f : CompactTest F G) {a b : (K × K) × U → AdelicGroupPoints F G} (ha : Continuous a)
    (hb : Continuous b) :
    ∃ T : C(K × K, Disc →L[ℂ] Disc), HasCompactValues T ∧
      ∀ p (v : Disc), (T p v : L²) = ∫ u, ∫ m,
        (parameterPower F P lam (map F M P l m) *
          f.val (a (p, u) * map F M G j m * b (p, u))) • π₀ m (v : L²)
          ∂(Measure.haar : Measure B) ∂α := by
  obtain ⟨q, hq, hx⟩ := exists_translatedRestriction_family j f ha hb
    (isAdelicSmoothFunction_parameterPower_map l lam) hG hs
  have hn := norm_canonicalL2RightAction hM
  have hm : ∀ x, AEStronglyMeasurable (fun m => π₀ m x) (Measure.haar : Measure B) :=
    fun x => (continuous_canonicalL2RightAction_orbit hM x).aestronglyMeasurable
  let A : C((K × K) × U, Disc →L[ℂ] Disc) :=
    ⟨fun z => testCompression hn hm (Disc) (q z), (hx (n := 0) Fin.elim0).continuous hn hm⟩
  refine ⟨averagedKernel α A, fun p => ?_, fun p v => ?_⟩
  · exact compact_integral α (A := fun u => A (p, u)) (fun u => ht (q (p, u)))
  · change (Disc).subtypeL (averagedKernel α A p v) = _
    rw [map_averagedKernel_apply α A (Disc).subtypeL p v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact (coe_canonicalDiscreteIntegratedAction (q (p, u)).val (q (p, u)).integrable v).trans
      (by rw [hq]; rfl)

end Parameter

open ProperLevi ProperLevi.InducingParabolic

attribute [local instance] radical_closed radical_lc compact_K second_K compact_either

variable [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "rad" => SubgroupFunctor.range (X.iU ≫ X.p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G rad
local notation "incl" => map F M G (X.l ≫ X.p)
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G rad
local notation "red" => X.r.isCompatible.levi.isConnectedReductive
local notation "Disc" => discreteSpectrum F M red
local notation "L²" => Lp ℂ 2 (canonicalMeasure F M)
local notation "π₀" => canonicalL2RightAction F M centralSplitTorusCharacter red

/-- The normalized parabolic kernel acts compactly on the full compact picture. -/
theorem exists_compact_parabolicKernel (ht : CanonicalCompactTests red)
    (lam : ComplexCharacterParameter F X.P) (f : CompactTest F G) :
    ∃ T : C(D.K × D.K, Disc →L[ℂ] Disc), IsCompactOperator (continuousOperatorKernel dk T) ∧
      ∀ p (v : Disc), (T p v : L²) = X.parabolicKernelEntry lam f p v := by
  let : IsClosedImmersion (X.l ≫ X.p).hom.hom.left :=
    X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
  let : IsLocallyFiniteMeasure dn := Measure.isLocallyFiniteMeasure_smul Measure.haar
    (AdelicSubgroupPoints.quotientMassNormalizer_ne_top F G rad)
  obtain ⟨S, hS, _, _, h⟩ := X.exists_compact_kernel_support f
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hs : MeasurableSet S := hS.isClosed.measurableSet
  let α := (dn).comap (Subtype.val : S → N)
  let : IsFiniteMeasure α := ⟨by
    unfold α
    rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  let c := Measure.haarScalarFactor X.μM (Measure.haar : Measure B)
  have hc : X.μM = c • (Measure.haar : Measure B) := Measure.isMulLeftInvariant_eq_smul _ _
  let a : (D.K × D.K) × S → A := fun z => z.1.1.val⁻¹ * z.2.val.val
  let b : (D.K × D.K) × S → A := fun z => z.1.2.val
  have ha : Continuous a := (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv.mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hb : Continuous b := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  obtain ⟨_, hM⟩ := (red).exists_smoothOfRelativeDimension
  obtain ⟨T, hT, he⟩ := ht.exists_parameterKernel (c • α) D.hsmooth hM (X.l ≫ X.p) X.l
    (lam - halfModulusParameter F X.P) f ha hb
  refine ⟨T, compact_continuousOperatorKernel dk T hT, fun p v => (he p v).trans ?_⟩
  let g : N → B → L² := fun u m =>
    (parameterPower F X.P (lam - halfModulusParameter F X.P) (map F M X.P X.l m) *
      f.val (p.1.val⁻¹ * u.val * incl m * p.2.val)) • π₀ m (v : L²)
  change (∫ u : S, ∫ m, g u.val m ∂Measure.haar ∂(c • α)) = ∫ u, ∫ m, g u m ∂X.μM ∂dn
  rw [hc, integral_smul_nnreal_measure, integral_subtype_comap hs (fun u => ∫ m, g u m ∂Measure.haar)]
  simp only [integral_smul_nnreal_measure]
  change (c : ℝ) • _ = ∫ u, (c : ℝ) • (∫ m, g u m ∂Measure.haar) ∂dn
  rw [integral_smul]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hz (m : B) : f.val (p.1.val⁻¹ * u.val * incl m * p.2.val) = 0 :=
    Classical.byContradiction fun hn => hu (h p.1 p.2 u m hn).1
  simp only [g, hz, mul_zero, zero_smul, integral_zero]

/-- Compactness of smooth discrete tests on the Levi suffices at parameter zero. -/
theorem compact_inducedTestOperator {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}
    (hρ : X.IsRightAction ρ) (ht : CanonicalCompactTests red) (f : CompactTest F G) :
    IsCompactOperator (X.inducedTestOperator hρ f) := by
  obtain ⟨T, hT, he⟩ := exists_compact_parabolicKernel X ht 0 f
  obtain ⟨J, hJ⟩ := X.exists_kernel_compression
    (fun hφ k => X.leviSection_mem_discreteSpectrum hφ k) hρ f T he
  rw [hJ]
  exact (hT.comp_clm J.toContinuousLinearMap).clm_comp J.toContinuousLinearMap.adjoint

end Langlands.TraceFormula.Ordinary
