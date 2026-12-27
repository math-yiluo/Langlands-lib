import Langlands.TraceFormula.GeometricKernel.FlagReduction

/-! # Integration of the flag weight modulo the rational centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise ENNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "w" => flagWeight hG hi D b hK hρ
local notation "H" => normOneSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "u" => flagSummand hG hi D b hK hρ
local notation "B₀" => LeftCosetSpace.fundamentalDomain (Γ₁) (isDiscrete_rationalNormOneSubgroup F G)
local notation "mH" => (Measure.haar : Measure (H))

/-- The integral of the weighted summand on the norm-one group modulo
the rational twisted centralizer, with counting measure on that centralizer. -/
def flagIntegral (p : V T) (ω : A →* Circle) (f : A → ℂ) (d : A) : ℂ :=
  ∫ q : LeftCosetSpace (rationalStabilizer θ d), u p ω f d q.out.val ∂rationalOrbitMeasure θ d

variable {p : V T} {Ω : Set (AdelicGroupPoints F G)} {d : AdelicGroupPoints F G}
  {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}

local notation "Λ" => rationalStabilizer θ d
local notation "Q" => LeftCosetSpace (Λ)

include hν in
theorem flagSummand_invariant (hb : b.Transports) (hΓ : ∀ a ∈ Γ, ω a = 1)
    (p : V T) (f : A → ℂ) (a : Λ) (x : H) :
    u p ω f d (a.val * x).val = u p ω f d x.val := by
  have ha := (mem_rationalNormOneSubgroup_iff_val _).mp a.property.1
  have hd : a.val.val⁻¹ * d * τ a.val.val = d := a.property.2
  unfold flagSummand
  rw [orbitSummand_invariant hG hΓ f a x, Subgroup.coe_mul,flagWeight_mul hG hi hν D b hK hρ hb p d ha,hd]

include hν in
theorem measurable_flagSummand (p : V T) (d : A) (hω : Continuous ω) (hf : Continuous f)
    (hΩ : IsCompact Ω) (hsupp : Function.support f ⊆ Ω) : Measurable (u p ω f d) :=
  (measurable_flagWeight hG hi hν D b hK hρ p d).mul
    (continuous_orbitSummand hG θ d hω hf hΩ hsupp).measurable

variable {hG hi D b hK hρ}

set_option maxHeartbeats 900000 in
/-- A compact set of lifts for the supporting cosets, independent of the
test and character. -/
theorem FlagReduction.compact_cover (E : FlagReduction hG hi D b hK hρ p Ω) (hd : d ∈ Γ) :
    ∃ K : Set (H), IsCompact K ∧ ∀ q : Q, w p d q.out.val ≠ 0 →
      ∀ z ∈ Z, z * rationalOrbitMap θ d q ∈ Ω → q ∈ LeftCosetSpace.mk (Λ) '' K := by
  let J := {e : Γ | e ∈ E.indices ∧ IsTwistedConjugate Γ (τ) d e.val}
  have hJ : J.Finite := E.indices.finite_toSet.subset fun _ h => h.1
  have : Finite J := hJ.to_subtype
  have hex (e : J) : ∃ g : Γ, g.val⁻¹ * d * (τ) g.val = e.val.val := by
    obtain ⟨g,hg,h⟩ := e.property.2
    exact ⟨⟨g,hg⟩,h⟩
  choose g hg using hex
  let ρ (e : J) : H := ⟨(g e).val,rationalSubgroup_le_normOneSubgroup F G (g e).property⟩
  let Y := (fun y : H => y.val) ⁻¹' E.region
  have hY : IsCompact Y := (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal.isCompact_preimage
    E.compact
  refine ⟨⋃ e : J, (fun y : H => ρ e * y) '' Y,
    isCompact_iUnion fun e => hY.image (continuous_const.mul continuous_id), ?_⟩
  intro q hw z hz h
  rw [rationalOrbitMap_out] at h
  obtain ⟨p,hp,e,he,hpe⟩ := E.reduce _ q.out.property d hd hw z hz h
  let j : J := ⟨e,he,p.val,p.property,hpe⟩
  let p₁ : H := ⟨p.val,rationalSubgroup_le_normOneSubgroup F G p.property⟩
  have ha : p₁ * (ρ j)⁻¹ ∈ Λ := by
    refine ⟨(mem_rationalNormOneSubgroup_iff_val _).mpr
      (mul_mem p.property (inv_mem (g j).property)), ?_⟩
    change (p.val * (g j).val⁻¹)⁻¹ * d * (τ) (p.val * (g j).val⁻¹) = d
    calc
      _ = (g j).val * (p.val⁻¹ * d * (τ) p.val) * ((τ) (g j).val)⁻¹ := by
        rw [map_mul,map_inv]; group
      _ = _ := by rw [hpe,show e.val = _ from (hg j).symm]; group
  refine ⟨ρ j * (p₁⁻¹ * q.out), Set.mem_iUnion.mpr ⟨j,p₁⁻¹ * q.out,hp,rfl⟩,?_⟩
  refine Eq.trans ?_ (show LeftCosetSpace.mk (Λ) q.out = q from Quotient.out_eq q)
  rw [LeftCosetSpace.mk_eq_mk_iff]
  convert ha using 1
  group

include hν in
set_option maxHeartbeats 1200000 in
/-- Compact support, boundedness and absolute integrability on the
rational stabilizer quotient for any rational index. -/
theorem FlagReduction.integrable (E : FlagReduction hG hi D b hK hρ p Ω) (hd : d ∈ Γ)
    (hb : b.Transports) (hω : Continuous ω) (hΓ : ∀ a ∈ Γ, ω a = 1)
    (hf : Continuous f) (hΩ : IsCompact Ω) (hsupp : Function.support f ⊆ Ω) :
    let g := fun q : Q => u p ω f d q.out.val
    HasCompactSupport g ∧ (∃ M : ℝ, ∀ q, ‖g q‖ ≤ M) ∧ Integrable g (rationalOrbitMeasure θ d) := by
  intro g
  let : IsClosed (Λ : Set H) := Subgroup.isClosed_of_isDiscrete _ (isDiscrete_rationalStabilizer θ d)
  let : BorelSpace Q := LeftCosetSpace.quotient_borelSpace _
  let : IsLocallyFiniteMeasure (rationalOrbitMeasure θ d) :=
    LeftCosetSpace.isLocallyFiniteMeasure_haarQuotientMeasure _ (isDiscrete_rationalStabilizer θ d)
  have hinv : ∀ a ∈ Λ, ∀ x : H, u p ω f d (a * x).val = u p ω f d x.val :=
    fun a ha x => flagSummand_invariant hG hi hν D b hK hρ hb hΓ p f ⟨a,ha⟩ x
  have hm : Measurable g := LeftCosetSpace.measurable_out_of_invariant (Λ)
    ((measurable_flagSummand hG hi hν D b hK hρ p d hω hf hΩ hsupp).comp
      continuous_subtype_val.measurable) hinv
  obtain ⟨Y,hY,hy⟩ := E.compact_cover hd
  have hC := hY.image (LeftCosetSpace.continuous_mk (Λ))
  have hs : Function.support g ⊆ LeftCosetSpace.mk (Λ) '' Y := by
    intro q hq
    obtain ⟨z,hz,hz'⟩ := orbitSummand_active hsupp (right_ne_zero_of_mul hq)
    exact hy q (left_ne_zero_of_mul hq) z hz (by rwa [rationalOrbitMap_out])
  have hY' := hY.image (continuous_subtype_val (p := fun x : A => x ∈ H))
  obtain ⟨B,hB⟩ := flagWeight_compact_bound hG hi hν D b hK hρ p _ hY'
  obtain ⟨M,hM⟩ := hY'.exists_bound_of_continuousOn
    (continuous_orbitSummand hG θ d hω hf hΩ hsupp).continuousOn
  have hbd (q : Q) : ‖g q‖ ≤ max (B * M) 0 := by
    by_cases hq : g q = 0
    · rw [hq, norm_zero]; exact le_max_right _ _
    obtain ⟨x,hx,rfl⟩ := hs hq
    have hx' : x.val ∈ (fun x : H => x.val) '' Y := ⟨x,hx,rfl⟩
    have hg : g (LeftCosetSpace.mk (Λ) x) = u p ω f d x.val :=
      LeftCosetSpace.apply_out_mk (Λ) (f := fun y : H => u p ω f d y.val) hinv x
    rw [hg,flagSummand,norm_mul]
    exact (mul_le_mul (hB d _ hx') (hM _ hx') (norm_nonneg _) ((norm_nonneg _).trans
      (hB d _ hx'))).trans (le_max_left _ _)
  refine ⟨HasCompactSupport.of_support_subset_isCompact hC hs,⟨_,hbd⟩,
    (integrableOn_iff_integrable_of_support_subset hs).mp ?_⟩
  let : IsFiniteMeasure ((rationalOrbitMeasure θ d).restrict (LeftCosetSpace.mk (Λ) '' Y)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
  exact Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)

include hν in
set_option maxHeartbeats 1200000 in
/-- Absolute convergence and unfolding for a rational flag period. -/
theorem FlagReduction.unfold (E : FlagReduction hG hi D b hK hρ p Ω) (hd : d ∈ Γ)
    (hb : b.Transports) (hω : Continuous ω) (hΓ : ∀ a ∈ Γ, ω a = 1)
    (hf : Continuous f) (hΩ : IsCompact Ω) (hsupp : Function.support f ⊆ Ω) :
    let R (x : H) (q : RationalCosets θ d) := u p ω f d (q.out.val * x.val)
    (∫⁻ x in B₀, ∑' q, ‖R x q‖ₑ ∂mH) ≠ ⊤ ∧
    IntegrableOn (fun x => ∑' q, R x q) (B₀) (mH) ∧
    (∫ x in B₀, ∑' q, R x q ∂mH) = flagIntegral hG hi D b hK hρ p ω f d := by
  intro R
  have hint := (E.integrable hν hd hb hω hΓ hf hΩ hsupp).2.2
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete _ (isDiscrete_rationalSubgroup F G)
  let ρ (q : RationalCosets θ d) : H :=
    ⟨q.out.val,rationalSubgroup_le_normOneSubgroup F G q.out.property⟩
  have hρΓ (q) : ρ q ∈ Γ₁ := (mem_rationalNormOneSubgroup_iff_val _).mpr q.out.property
  have hrep (x : H) (hx : x ∈ Γ₁) : ∃! q, x * (ρ q)⁻¹ ∈ Λ := by
    have hm (q) : x * (ρ q)⁻¹ ∈ Λ ↔ x.val * q.out.val⁻¹ ∈ twistedCentralizer (τ) d :=
      ⟨fun h => h.2,fun h => ⟨(Γ₁).mul_mem hx ((Γ₁).inv_mem (hρΓ q)),h⟩⟩
    exact (existsUnique_congr hm).mpr (RankinSelbergGlobal.Unfolding.existsUnique_cosetRep
      (twistedCentralizer (τ) d) Γ x.val ((mem_rationalNormOneSubgroup_iff_val x).mp hx))
  have hmT := LeftCosetSpace.measurableSet_fundamentalDomain _ (isDiscrete_rationalNormOneSubgroup F G)
  have htT := LeftCosetSpace.fundamentalDomain_unique _ (isDiscrete_rationalNormOneSubgroup F G)
  have hdom : IsFundamentalDomain Λ (⋃ q, ρ q • (B₀)) (mH) :=
    EisensteinConstantTerm.isFundamentalDomain_iUnion_smul
      (show Λ ≤ Γ₁ from inf_le_left) hmT htT ρ hρΓ hrep (mH)
  have hmeas : rationalOrbitMeasure θ d = LeftCosetSpace.quotientMeasure Λ (mH) (⋃ q, ρ q • (B₀)) :=
    LeftCosetSpace.discreteQuotientMeasure_eq _ (isDiscrete_rationalStabilizer θ d) _ hdom
  let v (x : H) := u p ω f d x.val
  have hm : Measurable v := (measurable_flagSummand hG hi hν D b hK hρ p d hω hf hΩ hsupp).comp
    continuous_subtype_val.measurable
  have hu (a : Λ) (x : H) : v (a.val * x) = v x :=
    flagSummand_invariant hG hi hν D b hK hρ hb hΓ p f a x
  have hfin : (∫⁻ x in B₀, ∑' q, ‖v (ρ q * x)‖ₑ ∂mH) ≠ ⊤ := by
    rw [← EisensteinConstantTerm.lintegral_unfold (mH) hmT htT ρ hρΓ hrep hm hu, ← hmeas]
    exact hint.hasFiniteIntegral.ne
  obtain ⟨_,hi,he⟩ := EisensteinConstantTerm.integral_unfold (mH) hmT htT ρ hρΓ hrep hm hu hfin
  refine ⟨hfin,hi,?_⟩
  rw [flagIntegral,hmeas]
  exact he.symm

end Langlands.TraceFormula.GeometricKernel.Adelic
