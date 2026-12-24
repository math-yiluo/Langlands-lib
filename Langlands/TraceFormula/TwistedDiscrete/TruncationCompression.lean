import Langlands.TraceFormula.TwistedDiscrete.BoundedProjectedTests
import Langlands.Global.CanonicalSmoothingGrowth
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicNormOneCanonicalGram
import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction
import Langlands.Global.ArthurIwasawaTruncationRapidDecayProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding

/-! # Compressed smooth tests on the range of Arthur truncation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "U" => canonicalNormOnePullback hG
local notation "eQ" => canonicalNormOneQuotientHomeomorph F G hG

/-- The orthogonal projection onto `S` realizes Arthur's truncation after
pullback to the norm-one quotient, on every locally bounded measurable representative. -/
def IsCanonicalTruncation (Tp : V T) (S : Submodule ℂ E) [CompleteSpace S] : Prop :=
  ∀ (v : E) (f : Q → ℂ), Measurable f →
    (∀ C : Set Q, IsCompact C → ∃ B : ℝ, ∀ x ∈ C, ‖f x‖ ≤ B) →
    (U v : Q → ℂ) =ᵐ[m] f →
    (U (S.starProjection v) : Q → ℂ) =ᵐ[m] fun q => normOneTruncation hG hi D hK hρ Tp
      (fun x => f (LeftCosetSpace.mk Γ x)) q.out

omit [IsAffineHom G.X.hom] in
private theorem onto_pullback : Function.Surjective (U) := by
  intro w
  obtain ⟨v, _, hv, _, _⟩ := exists_canonicalL2_pairing_of_normOne hG (Lp.memLp w) (Lp.memLp w)
  exact ⟨v, Lp.ext ((canonicalNormOnePullback_ae hG v).trans hv)⟩

omit [IsAffineHom G.X.hom] in
private theorem pullback_projection (P : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (hP : IsStarProjection P) :
    ∃ (S : Submodule ℂ E) (_ : CompleteSpace S), ∀ v : E,
      U (S.starProjection v) = P (U v) := by
  let S := P.range.comap (U).toLinearMap
  have hcl := ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.1
  let : CompleteSpace S := (hcl.preimage (U).continuous).completeSpace_coe
  let : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  obtain ⟨horth, he⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  refine ⟨S, inferInstance, fun v => ?_⟩
  have h : P.range.starProjection (U v) = U (S.starProjection v) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact S.starProjection_apply_mem v
    · intro w hw
      obtain ⟨z, rfl⟩ := onto_pullback hG w
      rw [← map_sub, LinearIsometry.inner_map_map]
      exact Submodule.starProjection_inner_eq_zero v z (show z ∈ S from hw)
  exact h.symm.trans (DFunLike.congr_fun he.symm _)

include hν in
/-- Arthur's projection gives a closed subspace of the canonical Hilbert space. -/
theorem exists_isCanonicalTruncation :
    ∃ c : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      ∃ (S : Submodule ℂ E) (_ : CompleteSpace S), IsCanonicalTruncation hG hi D hK hρ Tp S := by
  obtain ⟨c, hc⟩ := exists_isOrthogonalL2Extension_of_isIwasawaCompact hG hi hν D hK hρ
  refine ⟨c, fun Tp hTp => ?_⟩
  obtain ⟨P, hP, hp⟩ := (hc Tp hTp).1
  obtain ⟨S, hS, h⟩ := pullback_projection hG P hP
  refine ⟨S, hS, fun v f hf hb hv => ?_⟩
  have hl := (Lp.memLp (U v)).ae_eq hv
  have he : U v = hl.toLp f := Lp.ext (hv.trans hl.coeFn_toLp.symm)
  rw [h v, he]
  exact hp f hl hf hb

include hν in
private theorem bounded_of_decay {N : ℕ} (rho : MatrixRepresentation G (Fin N)) {g : A → ℂ}
    (hg : IsRapidlyDecreasing hG hi hK hρ rho g)
    (hinv : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ x, g (a * x) = g x) :
    ∃ B : ℝ, ∀ x : H, ‖g x.val‖ ≤ B := by
  obtain ⟨C, T₁, hC, hcover⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  obtain ⟨B, hB⟩ := hg C hC T₁ 0
  refine ⟨B, fun x => ?_⟩
  let Δ := simpleFinset ν hG hi
  have hx : x.val ∈ (parabolicRationalImage (Standard.parabolicHom i ν (Δ : Set (characterLattice T))) : Set A) *
      siegelSet hi hK hρ C Δ T₁ :=
    (hcover Δ (Finset.mem_powerset.mpr (subset_refl Δ))).symm ▸ Set.mem_univ _
  obtain ⟨a, ha, y, hy, hay⟩ := Set.mem_mul.mp hx
  obtain ⟨aR, _, rfl⟩ := ha
  have hy₁ : y ∈ H := ((normOneSubgroup F G).mul_mem_cancel_left
    (rationalSubgroup_le_normOneSubgroup F G aR.property)).mp (hay.symm ▸ x.property)
  rw [← hay]
  change ‖g (aR.val * y)‖ ≤ B
  rw [hinv _ aR.property]
  simpa using hB y hy hy₁

omit [IsAffineHom G.X.hom] in
private theorem bounded_of_pullback {w : E} {B : ℝ} (hw : ∀ᵐ q ∂m, ‖U w q‖ ≤ B) :
    ∀ᵐ x ∂μ, ‖w x‖ ≤ B := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let e := (eQ).toMeasurableEquiv
  have he : MeasurePreserving e m μ := measurePreserving_canonicalNormOneQuotientHomeomorph F G hG
  have ha : ∀ᵐ x ∂(m).map e, ‖w x‖ ≤ B := by
    apply e.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hw, canonicalNormOnePullback_ae hG w] with q hq hq'
    exact (congrArg norm hq').symm.trans_le hq
  rwa [he.map_eq] at ha

include hν in
/-- On every sufficiently regular truncation range the projected smoothed
vectors are essentially bounded. The threshold is independent of the test and vector. -/
theorem exists_boundedProjectedTests_of_truncation :
    ∃ c : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      ∀ (S : Submodule ℂ E) [CompleteSpace S], IsCanonicalTruncation hG hi D hK hρ Tp S →
        HasBoundedProjectedTests hG S := by
  let hs := hG.smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hs
  obtain ⟨_, ρ, hρ'⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  obtain ⟨_, rho, hN, hclosed, _⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ hρ' hs hcalc
  obtain ⟨cr, hr⟩ := iwasawaTruncationRapidDecay F G T i ν hG hi hν D K hK hρ rho hs hN hclosed
  obtain ⟨ca, ha⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cr ca, fun Tp hTp S _ hS k v => ?_⟩
  let f := canonicalSmoothRational hG hs k.property v
  let φ := canonicalL2Smoothing k.val v
  let w := canonicalL2IntegratedAction hG k.val k.integrable v
  let ψ := fun q : Q => φ (eQ q).out
  have hc : Continuous φ := f.val.property
  have hmk (x : H) : ψ (LeftCosetSpace.mk Γ x) = φ x.val := by
    dsimp only [ψ]
    rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]
    exact out_mk_eq (canonicalL2Smoothing_mul k.val v) x.val
  have hψ : Continuous ψ := by
    rw [LeftCosetSpace.continuous_iff Γ]
    simpa only [Function.comp_def, hmk] using hc.comp (continuous_subtype_val (p := fun x => x ∈ H))
  have hrp : (U w : Q → ℂ) =ᵐ[m] ψ := (canonicalNormOnePullback_ae hG w).trans
    ((measurePreserving_canonicalNormOneQuotientHomeomorph F G hG).quasiMeasurePreserving.ae_eq_comp
      (canonicalL2IntegratedAction_ae_eq hG k.val k.integrable v))
  have hproj := hS w ψ hψ.measurable (fun C hC => by
    obtain ⟨B, hB⟩ := (hC.image hψ.norm).bddAbove
    exact ⟨B, fun q hq => hB ⟨q, hq, rfl⟩⟩) hrp
  have hφ : IsLocallyBoundedInvariant (AdelicGroupPoints.rationalSubgroup F G) φ := by
    refine ⟨hc.measurable, fun C hC => ?_, fun a ha x => ?_⟩
    · obtain ⟨B, hB⟩ := (hC.image hc.norm).bddAbove
      exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
    · exact canonicalL2Smoothing_mul k.val v a (principal_le_rationalSubgroup F G
        (canonicalRestrictionTorus F G) (canonicalRestrictionComponent F G) ha) x
  have hg := ((ha Tp (fun β hβ => (le_max_right _ _).trans_lt (hTp β hβ))).1 φ hφ).1
  have hdec := hr Tp (fun β hβ => (le_max_left _ _).trans_lt (hTp β hβ)) f
    (canonicalSmoothRational_uniformGrowth hG hs hcalc rho hN hclosed k.property v)
  obtain ⟨B, hB⟩ := bounded_of_decay hG hi hν hK hρ rho hdec hg.2.2
  refine ⟨B, bounded_of_pullback hG (w := S.starProjection w) ?_⟩
  filter_upwards [hproj] with q hq
  rw [hq, show (fun x => ψ (LeftCosetSpace.mk Γ x)) = (fun x : H => φ x.val) from funext hmk,
    normOneTruncation_restrict hG hi D hK hρ hν]
  exact hB q.out

include hν in
/-- For every sufficiently regular parameter, Arthur truncation gives a
closed subspace with trace-class compressions of all smooth tests. -/
theorem exists_traceClassCompressions_truncation :
    ∃ c : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      ∃ (S : Submodule ℂ E) (_ : CompleteSpace S), IsCanonicalTruncation hG hi D hK hρ Tp S ∧
        HasTraceClassCompressions hG S := by
  obtain ⟨a, ha⟩ := exists_isCanonicalTruncation hG hi hν D hK hρ
  obtain ⟨b, hb⟩ := exists_boundedProjectedTests_of_truncation hG hi hν D hK hρ
  refine ⟨max a b, fun Tp hTp => ?_⟩
  obtain ⟨S, hS, h⟩ := ha Tp (fun β hβ => (le_max_left _ _).trans_lt (hTp β hβ))
  exact ⟨S, hS, h, (hb Tp (fun β hβ =>
    (le_max_right _ _).trans_lt (hTp β hβ)) S h).traceClassCompressions⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
