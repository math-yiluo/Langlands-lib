import Langlands.TraceFormula.TwistedDiscrete.GrowingExtension
import Langlands.TraceFormula.TwistedDiscrete.RayBlend
import Langlands.Global.ArthurNormOneTruncationProjectionPairing

/-! # Square-integrable representatives of rank-one radial modifications -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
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
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "U" => canonicalNormOnePullback hG
local notation "eQ" => canonicalNormOneQuotientHomeomorph F G hG
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "pr" => canonicalNormOneProjection hG
local notation "Λ" => truncation hG hi D hK hρ
local notation "Δ" => simpleRelativeRoots i ν
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "LI" => IsLocallyBoundedInvariant R
local notation "res" => normOneRationalRestriction
open Langlands.Analysis RepresentationGrowth

open private rapidlyDecreasing_on_representatives isLocallyBoundedInvariant_evaluate from
  Langlands.Global.ArthurNormOneTruncationProjectionPairing
open private truncation_locallyBounded from Langlands.Global.ArthurTruncationSelfAdjointProof

/-- Transport from the norm-one quotient to the canonical quotient. -/
def normOneLift (y : Lp ℂ 2 m) : E := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  exact Lp.compMeasurePreserving _ ((measurePreserving_canonicalNormOneQuotientHomeomorph F G hG).symm
    (e := (eQ).toMeasurableEquiv)) y

omit [IsAffineHom G.X.hom] in
theorem normOneLift_pullback (y : Lp ℂ 2 m) : U (normOneLift hG y) = y := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  have hp := measurePreserving_canonicalNormOneQuotientHomeomorph F G hG
  have hq := hp.symm (e := (eQ).toMeasurableEquiv)
  apply Lp.ext
  refine (canonicalNormOnePullback_ae hG _).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving y hq)).trans ?_
  refine Eventually.of_forall fun x => ?_
  change y ((eQ).symm (eQ x)) = y x
  rw [Homeomorph.symm_apply_apply]

include hν in
/-- The base threshold for square integrability is independent of the input
function of uniform moderate growth. -/
theorem exists_truncation_memLp {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hN : 0 < N) (hClosed : IsClosedSubgroup rho) :
    ∃ a : ℝ, ∀ Tp : V T, (∀ β ∈ Δ, a < eval T β Tp) →
    ∀ f : FinitePlotSmoothRationalFunctions F G,
    HasAdelicUniformModerateGrowth F G rho hs (adelicDifferentialCommutator_of_smooth F G hs) f →
    MemLp (res (Λ Tp (evaluate F G f.val))) 2 m := by
  obtain ⟨a, h⟩ := iwasawaTruncationRapidDecay F G T i ν hG hi hν D K hK hρ rho hs hN hClosed
  refine ⟨a, ?_⟩
  intro Tp hT f hf
  let φ := Λ Tp (evaluate F G f.val)
  have hφ : LI φ := truncation_locallyBounded hG hi hν D hK hρ Tp (isLocallyBoundedInvariant_evaluate f)
  have hinv (g : H) (hg : g ∈ Γ) (x : H) : φ (g * x).val = φ x.val :=
    hφ.2.2 _ (mem_rationalSubgroup_of_mem_rationalNormOne hg) _
  have hm : Measurable (res φ) := LeftCosetSpace.measurable_out_of_invariant_complex Γ
    (hφ.1.comp continuous_subtype_val.measurable) hinv
  obtain ⟨B, -, hB⟩ := rapidlyDecreasing_on_representatives hG hi hν hK hρ rho hN
    (h Tp hT f hf) 0 le_rfl
  let : IsFiniteMeasure m := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  refine MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun q => ?_)
  obtain ⟨x, rfl, hx⟩ := hB q
  change ‖φ (LeftCosetSpace.mk Γ x).out.val‖ ≤ B
  rw [show φ (LeftCosetSpace.mk Γ x).out.val = φ x.val from
    LeftCosetSpace.apply_out_mk Γ (f := fun y : H => φ y.val) hinv x]
  simpa only [Real.rpow_zero, mul_one] using hx

variable {hG hi D hK hρ} {Tp v : V T} {α : characterLattice T} {f : AdelicGroupPoints F G → ℂ}
  {c : ℂ} {g : ℝ → ℂ} {e : Lp ℂ 2 (canonicalMeasure F G)}
local notation "extn" => rayExtension hG hi D hK hρ α Tp v f

include hν in
theorem rayExtension.exists_representative (hr : Δ = {α}) (hv : 0 < ω α v)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) (hf : LI f) (c : ℂ)
    (hc : Continuous g) (hg : ∀ t, 2 < t → g t = 0)
    (h0 : MemLp (res (Λ Tp f)) 2 m) (h2 : MemLp (res (Λ (truncationAlong Tp v 2) f)) 2 m) :
    ∃ e : E, RepresentsRayExtension hG hi D hK hρ α Tp v f c g e := by
  have h := rayExtension.memLp hν hr hv hd hf c hc hg h0 h2
  refine ⟨normOneLift hG (h.toLp _), rayExtension.locallyBounded hν hr hv hd hf c hc hg, ?_⟩
  rw [normOneLift_pullback]
  exact h.coeFn_toLp

/-- The original right invariance inside the Iwasawa compact passes to every
represented radial modification. -/
theorem RepresentsRayExtension.fixed (he : RepresentsRayExtension hG hi D hK hρ α Tp v f c g e)
    {a : A} (ha : a ∈ K) (hf : ∀ x, f (x * a) = f x) : π₀ a e = e := by
  let r := fun t => g t - c
  have heq (x : A) : extn c r (x * a) = extn c r x := by
    rw [rayExtension, rayExtension, hf]
    congr 1
    unfold parabolicRationalPeriodization
    apply tsum_congr
    intro b
    rw [← mul_assoc]
    have hct (y : A) : constantTerm F i ν ∅ f (y * a) = constantTerm F i ν ∅ f y := by
      unfold ArthurTruncation.constantTerm AdelicGroupPoints.subgroupConstantTerm
      congr 1
      funext n
      rw [← mul_assoc, hf]
    simp only [raySection, Idempotence.cutoffKernel, hct, ArthurTruncation.height, hK.height_mul_right _ ha]
  have ha' : (pr a).val = a := congrArg Subtype.val (canonicalNormOneProjection_coe hG
    (⟨a, compactSubgroup_le_normOneSubgroup F G K hK.isCompact ha⟩ : H))
  apply (U).injective
  rw [canonicalNormOnePullback_rightAction]
  apply Lp.ext
  refine (normOneL2RightTranslate_ae_of_invariant hG (pr a) _ he.1.2.2 he.2).trans ?_
  refine EventuallyEq.trans ?_ he.2.symm
  refine Eventually.of_forall fun x => ?_
  change extn c r (x.out.val * (pr a).val) = extn c r x.out.val
  rw [ha', heq]

variable (hG hi D hK hρ)
include hν in
/-- Simultaneous representation for all continuous exterior multipliers
vanishing above two, at every sufficiently high base. -/
theorem exists_rayExtensionL2 (hr : Δ = {α}) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hN : 0 < N) (hClosed : IsClosedSubgroup rho) :
    ∃ a : ℝ, ∀ Tp : V T, (∀ β ∈ Δ, a < eval T β Tp) → ∀ v : V T, (∀ β ∈ Δ, 0 < eval T β v) →
      ∀ f : FinitePlotSmoothRationalFunctions F G,
      HasAdelicUniformModerateGrowth F G rho hs (adelicDifferentialCommutator_of_smooth F G hs) f →
      ∀ (c : ℂ) (g : ℝ → ℂ), Continuous g → (∀ t, 2 < t → g t = 0) →
      ∃ e : E, RepresentsRayExtension hG hi D hK hρ α Tp v (evaluate F G f.val) c g e := by
  obtain ⟨a, ha⟩ := exists_truncation_memLp hG hi hν D hK hρ rho hs hN hClosed
  obtain ⟨a', ha'⟩ := exists_disjointMinimalCutoff hG hi hν D hK hρ hr
  refine ⟨max a a', ?_⟩
  intro Tp hT v hv f hf c g hc hg
  have h0 (β) (hβ : β ∈ Δ) := (le_max_left _ _).trans_lt (hT β hβ)
  have h2 (β) (hβ : β ∈ Δ) : a < eval T β (truncationAlong Tp v 2) := by
    rw [truncationAlong, map_add, map_smul, smul_eq_mul]
    exact (h0 β hβ).trans (lt_add_of_pos_right _ (mul_pos (by norm_num) (hv β hβ)))
  have hω := fullWeight_pos_of_simple_pos hG hi hν D hv
    (show α ∈ Δ from hr.symm ▸ Set.mem_singleton α)
  exact rayExtension.exists_representative hν hr hω
    (ha' Tp (fun β hβ => (le_max_right _ _).trans_lt (hT β hβ))) (isLocallyBoundedInvariant_evaluate f)
    c hc hg (ha _ h0 f hf) (ha _ h2 f hf)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
