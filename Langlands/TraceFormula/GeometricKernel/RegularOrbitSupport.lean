import Langlands.TraceFormula.GeometricKernel.RegularUnfolding
import Langlands.TraceFormula.GeometricKernel.RegularLeviMass

/-! # Compact support on the full regular orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange PositiveRealTorus
  ArthurParabolicSpaces Stabilization.TwistedElliptic AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Data F G} {θ : G ≅ G} {b : BasedAction D.i D.ν θ}
  {hθ : FixesPair D.i D.ν θ} {hb : b.Transports} {s : Regular θ}
  {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
  (T : CentreMeasures D.reductive θ)

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology
attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (fixedPositiveCentre θ)
local notation "τ" => adelicPointsIso F θ
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (τ) (d)
local notation "e" => fullOrbitProduct D.reductive θ (regularPoint s)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "j" => jacobian θ
local notation "Y" => LeftQuotient (C)
local notation "U" => fixedPositiveCentre θ
local notation "Λ" => rationalStabilizer θ (d)
local notation "w" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "g₀" => fun x : H => (Subtype.val x)⁻¹ * (d) * (τ) (Subtype.val x)

variable (D b s) in
/-- Positive central coordinate and norm-one orbit coordinate for which
some translate has nonzero signed weight and some fixed central shift
of the twisted conjugate meets the test region. -/
def regularProductRegion (p : V D.torus) (Ω : Set (A)) : Set ((Q) × (Y)) :=
  {t | (∃ c : C, w p (d) (c.val * t.2.out).val ≠ 0) ∧
    ∃ u : U, u.val.val * ((centreShift θ t.1.out).val * g₀ t.2.out) ∈ Ω}

section Region

variable (D b hθ hb s)

private theorem class_mul {P : Type*} [Group P] (R : Subgroup P) (a : R) (x : P) :
    leftQuotientMap R (a.val * x) = leftQuotientMap R x := by
  apply (LeftCosetSpace.mk_eq_mk_iff R _ _).mpr
  rw [mul_inv_rev,mul_inv_cancel_left]
  exact inv_mem a.property

include hθ hb in
set_option maxHeartbeats 1600000 in
/-- A common compact set for the moving coordinate and a common compact
set of lifts of the norm-one coordinate. -/
theorem regularProductRegion_cover (hr : SplitRegular θ) (p : V D.torus) {Ω : Set (A)}
    (hΩ : IsCompact Ω) :
    ∃ R : Set (Q), IsCompact R ∧ ∃ K : Set (H), IsCompact K ∧
      D.regularProductRegion b s p Ω ⊆ R ×ˢ (leftQuotientMap (C) '' K) := by
  obtain ⟨K,hK,hcov⟩ := D.regularFlagRegion_cover b hθ hb s p hΩ
  let X : Set (Z) := Subtype.val ⁻¹' (Ω * ((g₀) '' K)⁻¹)
  have hg : Continuous (g₀) := (continuous_subtype_val.inv.mul_const (d)).mul
    ((τ).continuous.comp continuous_subtype_val)
  have hX : IsCompact X := isClosed_positiveCentre.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hΩ.mul (hK.image hg).inv)
  let σ := movingShift D.reductive θ hr
  refine ⟨σ.symm '' (leftQuotientMap (U) '' X),
    (hX.image (leftQuotient_isOpenQuotientMap (U)).continuous).image σ.symm.continuous,K,hK,?_⟩
  rintro ⟨q,r⟩ ⟨⟨c,hw⟩,u,hu⟩
  let z := u.val * centreShift θ q.out
  have hz : z.val * (g₀) r.out ∈ Ω := by
    rw [show z.val = u.val.val * (centreShift θ q.out).val from rfl,mul_assoc]
    exact hu
  let x := c.val * r.out
  have hx : (g₀) x = (g₀) r.out := twistedConj_left_mul (τ) (d)
    ⟨c.val.val,(mem_normOneCentralizer θ (regularPoint s) c.val).mp c.property⟩ r.out.val
  have hiw : ∀ a ∈ Λ, ∀ y : H, w p (d) (a * y).val = w p (d) y.val := by
    intro a ha y
    have hrat := (mem_rationalNormOneSubgroup_iff_val _).mp ha.1
    have hd : a.val⁻¹ * (d) * (τ) a.val = (d) := ha.2
    rw [Subgroup.coe_mul,flagWeight_mul D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction hb p (d) hrat,hd]
  have hq : LeftCosetSpace.mk (Λ) x ∈ D.regularFlagRegion b s p Ω := by
    refine ⟨?_,z.val,z.property,?_⟩
    · rw [LeftCosetSpace.apply_out_mk (Λ) (f := fun y : H => w p (d) y.val) hiw x]
      exact hw
    · change z.val * (g₀) x ∈ Ω
      rwa [hx]
  obtain ⟨y,hy,he⟩ := hcov hq
  have hgy : (g₀) y = (g₀) r.out := (congrArg (rationalOrbitMap θ (d)) he).trans hx
  have hzX : z ∈ X := by
    refine Set.mem_mul.mpr ⟨z.val * (g₀) y,by rwa [hgy],((g₀) y)⁻¹,?_,mul_inv_cancel_right _ _⟩
    exact Set.inv_mem_inv.mpr ⟨y,hy,rfl⟩
  have hshift : leftQuotientMap (U) z = σ q := by
    rw [class_mul (U) u (centreShift θ q.out)]
    exact (movingShift_mk D.reductive θ hr q.out).symm.trans
      (congrArg σ (Quotient.out_eq q))
  refine ⟨⟨_,⟨z,hzX,rfl⟩,by rw [hshift,Homeomorph.symm_apply_apply]⟩,y,hy,?_⟩
  have hxy : leftQuotientMap (C) y = leftQuotientMap (C) x :=
    (LeftCosetSpace.mk_eq_mk_iff (C) y x).mpr
      (rationalStabilizer_le θ (regularPoint s) ((LeftCosetSpace.mk_eq_mk_iff (Λ) y x).mp he))
  exact hxy.trans ((class_mul (C) c r.out).trans (Quotient.out_eq r))

end Region

/-- Absolute cell sum on the full adelic orbit. -/
def FlagMeasures.fullLeviMass (p : V D.torus) (q : LeftQuotient (B)) : ℝ :=
  L.leviMass p ((e).symm q).2.out

theorem FlagMeasures.measurable_fullLeviMass (p : V D.torus) : Measurable (L.fullLeviMass p) := by
  let φ := fun q : LeftQuotient (C) => L.leviMass p q.out
  have hw : Measurable φ := by
    apply (measurable_quotient_iff (C)
      (isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _) φ).2
    have he : φ ∘ leftQuotientMap (C) = L.leviMass p := by
      funext x
      exact LeftCosetSpace.apply_out_mk (C) (f := L.leviMass p)
        (fun c hc => L.leviMass_mul p ⟨c,hc⟩) x
    rw [he]
    exact L.measurable_leviMass p
  exact hw.comp (measurable_snd.comp (e).symm.continuous.measurable)

theorem FlagMeasures.fullLeviMass_product (p : V D.torus) (q : Q) (x : H) :
    L.fullLeviMass p ((e) (q,leftQuotientMap (C) x)) = L.leviMass p x := by
  rw [fullLeviMass,Homeomorph.symm_apply_apply]
  exact LeftCosetSpace.apply_out_mk (C) (f := L.leviMass p)
    (fun c hc => L.leviMass_mul p ⟨c,hc⟩) x

/-- Majorant independent of the unitary character. -/
def FlagMeasures.leviMajorant (f : A → ℂ) (p : V D.torus) (q : LeftQuotient (B)) : ℝ :=
  L.fullLeviMass p q * ‖T.fixedAverage f (q.out⁻¹ * (d) * (τ) q.out)‖

theorem FlagMeasures.norm_fullOrbitalFunction_le (ω : A →* Circle) (f : A → ℂ)
    (p : V D.torus) (q : LeftQuotient (B)) :
    ‖L.fullOrbitalFunction T ω f p q‖ ≤ L.leviMajorant T f p q := by
  unfold fullOrbitalFunction leviMajorant fullLeviMass fullHeightWeight
  split
  · rw [norm_mul,norm_mul,Circle.norm_coe,mul_one]
    exact mul_le_mul_of_nonneg_right (L.norm_heightWeight_le 1 p _) (norm_nonneg _)
  rw [norm_zero]
  exact mul_nonneg (L.leviMass_nonneg p _) (norm_nonneg _)

theorem FlagMeasures.leviMajorant_mk (f : A → ℂ) (p : V D.torus) (x : A) :
    L.leviMajorant T f p (leftQuotientMap (B) x) =
      L.fullLeviMass p (leftQuotientMap (B) x) * ‖T.fixedAverage f (x⁻¹ * (d) * (τ) x)‖ := by
  unfold leviMajorant
  congr 3
  exact LeftCosetSpace.apply_out_mk (B) (f := fun y => y⁻¹ * (d) * (τ) y)
    (fun a ha y => twistedConj_left_mul (τ) (d) ⟨a,ha⟩ y) x

theorem FlagMeasures.measurable_leviMajorant {f : A → ℂ} (hf : Continuous f) (p : V D.torus) :
    Measurable (L.leviMajorant T f p) := by
  apply (measurable_quotient_iff (B) (isClosed_twistedCentralizer (τ) (τ).continuous _) _).2
  simp only [Function.comp_def,L.leviMajorant_mk]
  have hu : Continuous (fun x : A => x⁻¹ * (d) * (τ) x) :=
    (continuous_id.inv.mul_const (d)).mul (τ).continuous
  exact ((L.measurable_fullLeviMass p).comp
    (leftQuotient_isOpenQuotientMap (B)).continuous.measurable).mul
    ((T.measurable_fixedAverage hf).comp hu.measurable).norm

set_option maxHeartbeats 900000 in
theorem FlagMeasures.support_leviMajorant {f : A → ℂ} {Ω : Set (A)}
    (hs : Function.support f ⊆ Ω) (p : V D.torus) :
    Function.support (L.leviMajorant T f p) ⊆ (e) '' D.regularProductRegion b s p Ω := by
  intro t ht
  obtain ⟨⟨q,r⟩,rfl⟩ := (e).surjective t
  refine ⟨(q,r),?_,rfl⟩
  have he : (e) (q,r) = leftQuotientMap (B) (q.out.val * r.out.val) := by
    have h := fullOrbitProduct_mk D.reductive θ (regularPoint s) q.out r.out
    rw [Quotient.out_eq,Quotient.out_eq] at h
    exact h
  change L.leviMajorant T f p ((e) (q,r)) ≠ 0 at ht
  rw [he,L.leviMajorant_mk,← he,fullLeviMass,Homeomorph.symm_apply_apply,twistedConj_centre] at ht
  obtain ⟨v,hv⟩ := exists_ne_zero_of_integral_ne_zero (left_ne_zero_of_mul ht)
  obtain ⟨u,hu⟩ := exists_ne_zero_of_integral_ne_zero (norm_ne_zero_iff.mp (right_ne_zero_of_mul ht))
  exact ⟨⟨v.out,right_ne_zero_of_mul (norm_ne_zero_iff.mp hv)⟩,u,hs hu⟩

set_option maxHeartbeats 1000000 in
/-- One compact set works for the majorant and every character for tests
supported in a given compact set. -/
theorem FlagMeasures.leviMajorant_cover (hr : SplitRegular θ) (p : V D.torus)
    {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ K : Set (LeftQuotient (B)), IsCompact K ∧ ∀ f : A → ℂ, Function.support f ⊆ Ω →
      Function.support (L.leviMajorant T f p) ⊆ K ∧ ∀ ω : A →* Circle,
        Function.support (L.fullOrbitalFunction T ω f p) ⊆ K := by
  obtain ⟨R,hR,X,hX,hsub⟩ := D.regularProductRegion_cover b hθ hb s hr p hΩ
  have hK := (hR.prod (hX.image (leftQuotient_isOpenQuotientMap (C)).continuous)).image
    (e).continuous
  refine ⟨_,hK,fun f hf => ?_⟩
  have hm := (L.support_leviMajorant T hf p).trans (Set.image_mono hsub)
  refine ⟨hm,fun ω q hq => hm ?_⟩
  exact ne_of_gt ((norm_pos_iff.mpr hq).trans_le (L.norm_fullOrbitalFunction_le T ω f p q))

theorem FlagMeasures.compactSupport_regular (hr : SplitRegular θ) {f : A → ℂ}
    (hc : HasCompactSupport f) (p : V D.torus) :
    HasCompactSupport (L.leviMajorant T f p) ∧
    ∀ ω : A →* Circle, HasCompactSupport (L.fullOrbitalFunction T ω f p) := by
  let := leftQuotient_t2Space (B) (isClosed_twistedCentralizer (τ) (τ).continuous _)
  obtain ⟨K,hK,h⟩ := L.leviMajorant_cover T hr p hc
  obtain ⟨hm,hf⟩ := h f (subset_tsupport f)
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hm,
    fun ω => HasCompactSupport.of_support_subset_isCompact hK (hf ω)⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
