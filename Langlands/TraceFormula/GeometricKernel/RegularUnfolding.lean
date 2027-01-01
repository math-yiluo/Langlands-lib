import Langlands.TraceFormula.GeometricKernel.RegularCentralizerBound
import Langlands.TraceFormula.GeometricKernel.RegularExtrapolation

/-! # Absolute unfolding at every truncation parameter for a regular class -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise ENNReal

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer ArthurParabolicSpaces AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "Z" => canonicalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "dₛ" => Subtype.val (regularPoint s)
local notation "Λ" => rationalStabilizer θ (dₛ)
local notation "Q" => LeftCosetSpace (Λ)
local notation "πₛ" => LeftCosetSpace.mk (Λ)
local notation "u" => flagSummand D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "B₀" => LeftCosetSpace.fundamentalDomain (Γ₁) (isDiscrete_rationalNormOneSubgroup F G)
local notation "mH" => (Measure.haar : Measure (H))

/-- The part of the rational orbit with nonvanishing signed weight whose
image modulo the split centre meets the prescribed test region. -/
def regularFlagRegion (p : V D.torus) (Ω : Set (A)) : Set (Q) :=
  {q | W p (dₛ) q.out.val ≠ 0 ∧ ∃ z ∈ Z, z * rationalOrbitMap θ (dₛ) q ∈ Ω}

include hθ hb

set_option maxHeartbeats 1500000 in
/-- Compact representatives for the whole region. The compact set depends
on the regular point, parameter and test region alone for fixed truncation data. -/
theorem regularFlagRegion_cover (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ K : Set (H), IsCompact K ∧ D.regularFlagRegion b s p Ω ⊆ πₛ '' K := by
  let P (f : (H) → ℂ) := ∃ K : Set (H), IsCompact K ∧ ∀ x : H, f x ≠ 0 →
    ∀ z ∈ Z, z * (x.val⁻¹ * (dₛ) * τ x.val) ∈ Ω → ∃ a : Λ, a.val * x ∈ K
  obtain ⟨C₀,T₀,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,hred⟩ := exists_flagReduction D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction C₀ hCK T₀ hθ hb hcov hrel
  have h : P (fun x => W p (dₛ) x.val) := by
    apply D.flagWeight_recover b hθ hb s P _ _ _ c _ p
    · exact ⟨∅,isCompact_empty,fun _ h => (h rfl).elim⟩
    · rintro f g ⟨K,hK,hf⟩ ⟨L,hL,hg⟩
      refine ⟨K ∪ L,hK.union hL,fun x hx z hz h => ?_⟩
      by_cases hfx : f x = 0
      · obtain ⟨a,ha⟩ := hg x (fun hg' => hx (by simp [hfx,hg'])) z hz h
        exact ⟨a,Or.inr ha⟩
      obtain ⟨a,ha⟩ := hf x hfx z hz h
      exact ⟨a,Or.inl ha⟩
    · rintro t f ⟨K,hK,hf⟩
      refine ⟨(fun x => t.val⁻¹ * x) '' K,hK.image (continuous_const.mul continuous_id),
        fun x hx z hz h => ?_⟩
      have he : (t.val * x).val⁻¹ * (dₛ) * τ (t.val * x).val = x.val⁻¹ * (dₛ) * τ x.val :=
        twistedConj_left_mul (τ) (dₛ) ⟨t.val.val,
          (mem_normOneCentralizer θ (regularPoint s) t.val).mp t.property⟩ x.val
      obtain ⟨a,ha⟩ := hf _ hx z hz (by rwa [he])
      have hc : a.val * t.val = t.val * a.val := congrArg Subtype.val
        (regularNormOneCentralizer_comm s ⟨a.val,rationalStabilizer_le θ (regularPoint s) a.property⟩ t)
      exact ⟨a,_,ha,by rw [← mul_assoc a.val,hc,mul_assoc]; exact inv_mul_cancel_left _ _⟩
    · intro t ht
      obtain ⟨E⟩ := hred t (fun a ha => ht ⟨a,ha⟩) Ω hΩ
      obtain ⟨K,hK,hcov'⟩ := E.compact_cover (regularPoint s).property
      refine ⟨K,hK,fun x hx z hz h => ?_⟩
      have hiw : ∀ a ∈ Λ, ∀ y : H, W t (dₛ) (a * y).val = W t (dₛ) y.val := by
        intro a ha y
        have hrat := (mem_rationalNormOneSubgroup_iff_val _).mp ha.1
        have hd : a.val⁻¹ * (dₛ) * (τ) a.val = (dₛ) := ha.2
        rw [Subgroup.coe_mul,flagWeight_mul D.reductive D.maximal D.generic D.reflections b
          D.iwasawa D.restriction hb t (dₛ) hrat,hd]
      have hw : W t (dₛ) (πₛ x).out.val ≠ 0 := by
        rw [LeftCosetSpace.apply_out_mk (Λ) (f := fun y : H => W t (dₛ) y.val) hiw x]
        exact hx
      obtain ⟨y,hy,he⟩ := hcov' _ hw z hz h
      have ha := (LeftCosetSpace.mk_eq_mk_iff (Λ) x y).mp he.symm
      exact ⟨⟨_,ha⟩,by change y * x⁻¹ * x ∈ K; rwa [inv_mul_cancel_right]⟩
  obtain ⟨K,hK,hcov'⟩ := h
  refine ⟨K,hK,?_⟩
  rintro q ⟨hw,z,hz,hz'⟩
  obtain ⟨a,ha⟩ := hcov' q.out hw z hz (by rwa [← rationalOrbitMap_out])
  refine ⟨_,ha,Eq.trans ?_ (show πₛ q.out = q from Quotient.out_eq q)⟩
  rw [LeftCosetSpace.mk_eq_mk_iff,mul_inv_rev,mul_inv_cancel_left]
  exact inv_mem a.property

variable {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  {f : AdelicGroupPoints F G → ℂ}

include hω hΓ

set_option maxHeartbeats 1400000 in
/-- Compact support and absolute integrability for continuous compactly
supported tests, with a bound on the entire quotient. -/
theorem integrable_regularFlagSummand (hf : Continuous f) (hc : HasCompactSupport f)
    (p : V D.torus) :
    let g := fun q : Q => u p ω f (dₛ) q.out.val
    HasCompactSupport g ∧ (∃ M : ℝ, ∀ q, ‖g q‖ ≤ M) ∧ Integrable g (rationalOrbitMeasure θ (dₛ)) := by
  have hsupp := subset_tsupport f
  intro g
  let : IsClosed (Λ : Set H) := Subgroup.isClosed_of_isDiscrete _ (isDiscrete_rationalStabilizer θ (dₛ))
  let : BorelSpace Q := LeftCosetSpace.quotient_borelSpace _
  let : IsLocallyFiniteMeasure (rationalOrbitMeasure θ (dₛ)) :=
    LeftCosetSpace.isLocallyFiniteMeasure_haarQuotientMeasure _ (isDiscrete_rationalStabilizer θ (dₛ))
  have hinv : ∀ a ∈ Λ, ∀ x : H, u p ω f (dₛ) (a * x).val = u p ω f (dₛ) x.val :=
    fun a ha x => flagSummand_invariant D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction hb hΓ p f ⟨a,ha⟩ x
  have hm : Measurable g := LeftCosetSpace.measurable_out_of_invariant (Λ)
    ((measurable_flagSummand D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction p (dₛ) hω hf hc hsupp).comp
      continuous_subtype_val.measurable) hinv
  obtain ⟨Y,hY,hy⟩ := D.regularFlagRegion_cover b hθ hb s p hc
  have hC := hY.image (LeftCosetSpace.continuous_mk (Λ))
  have hs : Function.support g ⊆ LeftCosetSpace.mk (Λ) '' Y := by
    intro q hq
    obtain ⟨z,hz,hz'⟩ := orbitSummand_active hsupp (right_ne_zero_of_mul hq)
    exact hy ⟨left_ne_zero_of_mul hq,z,hz,by rwa [rationalOrbitMap_out]⟩
  have hY' := hY.image (continuous_subtype_val (p := fun x : A => x ∈ H))
  obtain ⟨B,hB⟩ := flagWeight_compact_bound D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction p _ hY'
  obtain ⟨M,hM⟩ := hY'.exists_bound_of_continuousOn
    (continuous_orbitSummand D.reductive θ (dₛ) hω hf hc hsupp).continuousOn
  have hbd (q : Q) : ‖g q‖ ≤ max (B * M) 0 := by
    by_cases hq : g q = 0
    · rw [hq, norm_zero]; exact le_max_right _ _
    obtain ⟨x,hx,rfl⟩ := hs hq
    have hx' : x.val ∈ (fun x : H => x.val) '' Y := ⟨x,hx,rfl⟩
    have hg : g (LeftCosetSpace.mk (Λ) x) = u p ω f (dₛ) x.val :=
      LeftCosetSpace.apply_out_mk (Λ) (f := fun y : H => u p ω f (dₛ) y.val) hinv x
    rw [hg,flagSummand,norm_mul]
    exact (mul_le_mul (hB (dₛ) _ hx') (hM _ hx') (norm_nonneg _) ((norm_nonneg _).trans
      (hB (dₛ) _ hx'))).trans (le_max_left _ _)
  refine ⟨HasCompactSupport.of_support_subset_isCompact hC hs,⟨_,hbd⟩,
    (integrableOn_iff_integrable_of_support_subset hs).mp ?_⟩
  let : IsFiniteMeasure ((rationalOrbitMeasure θ (dₛ)).restrict (LeftCosetSpace.mk (Λ) '' Y)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
  exact Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)

set_option maxHeartbeats 1400000 in
/-- The absolute period is integrable on a rational fundamental domain.
Its signed version integrates to the rational stabilizer integral. -/
theorem unfold_regularFlag (hf : Continuous f) (hc : HasCompactSupport f) (p : V D.torus) :
    let R (x : H) (q : RationalCosets θ (dₛ)) := u p ω f (dₛ) (q.out.val * x.val)
    (∫⁻ x in B₀, ∑' q, ‖R x q‖ₑ ∂mH) ≠ ⊤ ∧
    IntegrableOn (fun x => ∑' q, R x q) (B₀) (mH) ∧
    (∫ x in B₀, ∑' q, R x q ∂mH) = D.regularFlag b ω s f p := by
  intro R
  have hsupp := subset_tsupport f
  have hint := (D.integrable_regularFlagSummand b hθ hb s hω hΓ hf hc p).2.2
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete _ (isDiscrete_rationalSubgroup F G)
  let ρ (q : RationalCosets θ (dₛ)) : H :=
    ⟨q.out.val,rationalSubgroup_le_normOneSubgroup F G q.out.property⟩
  have hρΓ (q) : ρ q ∈ Γ₁ := (mem_rationalNormOneSubgroup_iff_val _).mpr q.out.property
  have hrep (x : H) (hx : x ∈ Γ₁) : ∃! q, x * (ρ q)⁻¹ ∈ Λ := by
    have hm (q) : x * (ρ q)⁻¹ ∈ Λ ↔ x.val * q.out.val⁻¹ ∈ twistedCentralizer (τ) (dₛ) :=
      ⟨fun h => h.2,fun h => ⟨(Γ₁).mul_mem hx ((Γ₁).inv_mem (hρΓ q)),h⟩⟩
    exact (existsUnique_congr hm).mpr (RankinSelbergGlobal.Unfolding.existsUnique_cosetRep
      (twistedCentralizer (τ) (dₛ)) Γ x.val ((mem_rationalNormOneSubgroup_iff_val x).mp hx))
  have hmT := LeftCosetSpace.measurableSet_fundamentalDomain _ (isDiscrete_rationalNormOneSubgroup F G)
  have htT := LeftCosetSpace.fundamentalDomain_unique _ (isDiscrete_rationalNormOneSubgroup F G)
  have hdom : IsFundamentalDomain Λ (⋃ q, ρ q • (B₀)) (mH) :=
    EisensteinConstantTerm.isFundamentalDomain_iUnion_smul
      (show Λ ≤ Γ₁ from inf_le_left) hmT htT ρ hρΓ hrep (mH)
  have hmeas : rationalOrbitMeasure θ (dₛ) = LeftCosetSpace.quotientMeasure Λ (mH) (⋃ q, ρ q • (B₀)) :=
    LeftCosetSpace.discreteQuotientMeasure_eq _ (isDiscrete_rationalStabilizer θ (dₛ)) _ hdom
  let v (x : H) := u p ω f (dₛ) x.val
  have hm : Measurable v := (measurable_flagSummand D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction p (dₛ) hω hf hc hsupp).comp
    continuous_subtype_val.measurable
  have hu (a : Λ) (x : H) : v (a.val * x) = v x :=
    flagSummand_invariant D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction hb hΓ p f a x
  have hfin : (∫⁻ x in B₀, ∑' q, ‖v (ρ q * x)‖ₑ ∂mH) ≠ ⊤ := by
    rw [← EisensteinConstantTerm.lintegral_unfold (mH) hmT htT ρ hρΓ hrep hm hu, ← hmeas]
    exact hint.hasFiniteIntegral.ne
  obtain ⟨_,hi,he⟩ := EisensteinConstantTerm.integral_unfold (mH) hmT htT ρ hρΓ hrep hm hu hfin
  refine ⟨hfin,hi,?_⟩
  rw [regularFlag,flagIntegral,hmeas]
  exact he.symm

variable (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
include hZ

set_option maxHeartbeats 1300000 in
/-- Rational flag formula for a regular class, with absolute convergence,
in every rank at every parameter. -/
theorem integrated_regularFlag_all (f : tests F G) (p : V D.torus) :
    let d := (regularPoint s).val
    let g := fun q : LeftCosetSpace (rationalStabilizer θ d) => u p ω f.val d q.out.val
    HasCompactSupport g ∧ Integrable g (rationalOrbitMeasure θ d) ∧
    (∫⁻ x in B₀, ∑' q : RationalCosets θ d, ‖u p ω f.val d (q.out.val * x.val)‖ₑ ∂mH) ≠ ⊤ ∧
    D.integrated b ω (regularClass s).val f.val p = D.regularFlag b ω s f.val p := by
  have hf := f.property.1.1
  have hc := f.property.2.1
  obtain ⟨hs,-,hint⟩ := D.integrable_regularFlagSummand b hθ hb s hω hΓ hf hc p
  have hfin := (D.unfold_regularFlag b hθ hb s hω hΓ hf hc p).1
  obtain ⟨M⟩ := regularOrbitalMeasures s D.reductive
  have he := (flagIntegral_eq_orbital D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction p (regularPoint s) ω f.val M hb hω hΓ hf hc hint).2
  exact ⟨hs,hint,hfin,(D.integrated_regularFlagOrbital_all b hθ hb s M hω hΓ hZ f p).2.trans he.symm⟩

local notation "X" => CanonicalQuotient F G
local notation "dm" => canonicalMeasure F G
local notation "dm₁" => normOneRationalQuotientHaarMeasure F G
local notation "k'" => quotientRationalDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "I'" => rationalIntegral D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "O" => Subtype.val (regularClass s)

set_option maxHeartbeats 1400000 in
/-- Absolute convergence and identification of the rational diagonal
integral on the canonical quotient. -/
theorem rationalIntegral_regular_all (hf : Continuous f) (hc : HasCompactSupport f) (p : V D.torus) :
    Integrable (k' p ω f (O)) dm ∧ I' p ω f (O) = D.regularFlag b ω s f p := by
  let : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have he : MeasurePreserving e dm₁ dm :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  let g := k' p ω f (O)
  obtain ⟨-,hm,hdiag⟩ := rationalDiagonal_descent D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb p ω hω hΓ hZ f hf hc (regularClass s)
  have hm' : AEStronglyMeasurable (fun q => g (e q)) dm₁ :=
    (hm.comp he.measurable).aestronglyMeasurable
  have hfun : (fun x : H => g (e (LeftCosetSpace.mk (Γ₁) x))) =
      fun x => ∑' q : RationalCosets θ (dₛ), u p ω f (dₛ) (q.out.val * x.val) := by
    funext x
    have hx : e (LeftCosetSpace.mk (Γ₁) x) = LeftCosetSpace.mk (canonicalRationalSubgroup F G) x.val := by
      change canonicalNormOneQuotientHomeomorph F G D.reductive (LeftCosetSpace.mk (Γ₁) x) = _
      rw [coe_canonicalNormOneQuotientHomeomorph]
      rfl
    rw [hx]
    exact (hdiag x.val).trans (rationalDiagonal_regular D.reductive D.maximal D.generic
      D.reflections b D.iwasawa D.restriction hΓ hb p s hf hc x.val)
  obtain ⟨-,hi,hu⟩ := D.unfold_regularFlag b hθ hb s hω hΓ hf hc p
  constructor
  · apply (he.integrable_comp_emb e.measurableEmbedding).mp
    apply (LeftCosetSpace.integrable_quotientMeasure_iff (Γ₁) (mH) (B₀) _ hm').mpr
    rwa [hfun]
  change (∫ q, g q ∂dm) = _
  rw [← he.integral_comp' g]
  refine (LeftCosetSpace.integral_quotientMeasure (Γ₁) (mH) (B₀) _ hm').trans ?_
  rw [hfun]
  exact hu

set_option maxHeartbeats 1000000 in
/-- Both diagonals are integrable and their difference has integral zero
at every parameter for a regular class. -/
theorem integrated_regular_all (f : tests F G) (p : V D.torus) :
    Integrable (D.regularDifference b ω s f.val p) dm ∧
    (∫ q, D.regularDifference b ω s f.val p q ∂dm) = 0 ∧
    Integrable (k' p ω f.val (O)) dm ∧
    D.integrated b ω (O) f.val p = I' p ω f.val (O) := by
  obtain ⟨hi,he⟩ := D.rationalIntegral_regular_all b hθ hb s hω hΓ hZ f.property.1.1 f.property.2.1 p
  have hc := (D.integrated_regularFlag_all b hθ hb s hω hΓ hZ f p).2.2.2.trans he.symm
  have ho : (O) = Set.univ ∨ ∃ o : Classes θ, (O) = o.val := Or.inr ⟨_,rfl⟩
  have h := (D.integrated_polynomial b hθ hb hω hΓ hZ ho f).1 p
  exact ⟨h.sub hi,(integral_sub h hi).trans (sub_eq_zero.mpr hc),hi,hc⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
