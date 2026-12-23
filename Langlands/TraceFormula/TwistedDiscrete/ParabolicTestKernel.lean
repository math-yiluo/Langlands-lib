import Langlands.TraceFormula.TwistedDiscrete.AveragedTestKernel
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.Global.AdelicAdjunctionIwasawaMeasure

/-! # Discrete Levi kernels in the measures of parabolic induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.Global.RestrictionSplitCentre
open Langlands.Global.AdelicGroupPoints.ParabolicIwasawaMeasure
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

private theorem integrate_restricted_factor {U H E : Type*} [MeasurableSpace U] [MeasurableSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (α : Measure U) (ν : Measure H) (c : ℝ≥0)
    {S : Set U} (hS : MeasurableSet S) (g : U → H → E) (hg : ∀ u, u ∉ S → ∀ m, g u m = 0) :
    (∫ u : S, ∫ m, g u m ∂ν ∂(c • α.comap (Subtype.val : S → U))) =
      ∫ u, ∫ m, g u m ∂(c • ν) ∂α := by
  rw [integral_smul_nnreal_measure, integral_subtype_comap hS (fun u => ∫ m, g u m ∂ν)]
  simp only [integral_smul_nnreal_measure]
  change (c : ℝ) • _ = ∫ u, (c : ℝ) • (∫ m, g u m ∂ν) ∂α
  rw [integral_smul]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by simp [hg u hu]

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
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

local instance radical_closed : IsClosed (N : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (X.iU ≫ X.p)
local instance radical_lc : LocallyCompactSpace N := (radical_closed X).locallyCompactSpace
local instance compact_K : CompactSpace D.K := isCompact_iff_compactSpace.mp D.hmax.1
local instance second_K : SecondCountableTopology D.K :=
  inferInstanceAs (SecondCountableTopology (D.K : Set A))

/-- The radical and Levi variables in the translated test have simultaneous
compact support, uniformly in the two compact arguments. -/
theorem exists_compact_kernel_support (f : CompactTest F G) :
    ∃ S : Set N, IsCompact S ∧ ∃ T : Set B, IsCompact T ∧
      ∀ k k' : D.K, ∀ u : N, ∀ m : B,
        f.val ((k.val)⁻¹ * u.val * incl m * k'.val) ≠ 0 → u ∈ S ∧ m ∈ T := by
  let := X.hMul
  let c : (D.K × D.K) × A → A := fun p => p.1.1.val * p.2 * (p.1.2.val)⁻¹
  have hc : Continuous c := ((continuous_subtype_val.comp
    (continuous_fst.comp continuous_fst)).mul continuous_snd).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inv
  let C := c '' (univ ×ˢ tsupport f.val)
  have hC : IsCompact C := (isCompact_univ.prod f.property.2.1.isCompact).image hc
  let e := coordinates X.p X.iU X.l X.hUR
  let V : Set (N × B) := e ⁻¹' (map F X.P G X.p ⁻¹' C)
  have hV : IsCompact V := e.isCompact_preimage.mpr
    ((isClosedEmbedding_map F X.P G X.p).isCompact_preimage hC)
  refine ⟨_, hV.image continuous_fst, _, hV.image continuous_snd, fun k k' u m h => ?_⟩
  have hm : (u, m) ∈ V := by
    change (map F X.P G X.p).toMonoidHom (coordinates X.p X.iU X.l X.hUR (u, m)) ∈ C
    rw [map_coordinates]
    refine ⟨((k, k'), _), ⟨mem_univ _, subset_tsupport _ h⟩, ?_⟩
    simp only [c, InducedInnerProductIntegrable.map_comp_apply, ← mul_assoc,
      mul_inv_cancel, one_mul, mul_inv_cancel_right]
    rfl
  exact ⟨mem_image_of_mem _ hm, mem_image_of_mem _ hm⟩

/-- A compact-picture entry at complex parameter `lam`. The action on the
canonical Levi quotient is right translation. The inverse half modulus combines
the Iwasawa density with the inducing transformation law. -/
def parabolicKernelEntry (lam : ComplexCharacterParameter F X.P) (f : CompactTest F G)
    (p : D.K × D.K) (v : Disc) : L² :=
  ∫ u : N, ∫ m : B, (parameterPower F X.P (lam - halfModulusParameter F X.P) (map F M X.P X.l m) *
    f.val (p.1.val⁻¹ * u.val * incl m * p.2.val)) • π₀ m (v : L²) ∂X.μM ∂dn

/-- The parabolic kernel with the specified Levi and radical Haar measures
defines a Hilbert–Schmidt operator on the full discrete compact picture. -/
theorem exists_hilbertSchmidt_parabolicKernel (ht : CanonicalDiscreteTraceClass red)
    (lam : ComplexCharacterParameter F X.P) (f : CompactTest F G) :
    ∃ T : C(D.K × D.K, Disc →L[ℂ] Disc), IsHilbertSchmidt (continuousOperatorKernel dk T) ∧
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
  obtain ⟨T, hT, he⟩ := ht.exists_parameterKernel dk (c • α) D.hsmooth hM (X.l ≫ X.p) X.l
    (lam - halfModulusParameter F X.P) f ha hb
  refine ⟨T, hT, fun p v => (he p v).trans ?_⟩
  unfold parabolicKernelEntry
  rw [hc]
  refine integrate_restricted_factor (dn) Measure.haar c hs (fun u m =>
    (parameterPower F X.P (lam - halfModulusParameter F X.P) (map F M X.P X.l m) *
      f.val (p.1.val⁻¹ * u.val * incl m * p.2.val)) • π₀ m (v : L²)) ?_
  intro u hu m
  have hz : f.val (p.1.val⁻¹ * u.val * incl m * p.2.val) = 0 :=
    Classical.byContradiction fun hn => hu (h p.1 p.2 u m hn).1
  rw [hz, mul_zero, zero_smul]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
