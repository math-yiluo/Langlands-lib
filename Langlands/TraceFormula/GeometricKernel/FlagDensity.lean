import Langlands.TraceFormula.GeometricKernel.FlagOrbital

/-! # Compact support and local bounds for the centralizer weight -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise ENNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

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
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
variable (p : V T) (d : AdelicGroupPoints.rationalSubgroup F G)
    (ω : AdelicGroupPoints F G →* Circle)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint d)
local notation "Λ" => rationalStabilizer θ d.val
local notation "Δ" => Subgroup.subgroupOf (Γ₁) (C)
local notation "Q" => LeftQuotient (Δ)
local notation "w₀" => flagWeight hG hi D b hK hρ p d.val

/-- Integrand of the centralizer weight, using the quotient representative. -/
def centralizerFlagDensity (x : H) (q : Q) : ℂ :=
  (ω q.out.val.val : ℂ) * w₀ (q.out.val * x).val

local notation "g₀" => centralizerFlagDensity hG hi D b hK hρ p d ω

include hν in
omit [IsAffine G.X.left] in
private theorem centralizerFlag_invariant (hb : b.Transports) (hΓ : ∀ a ∈ Γ, ω a = 1)
    (x : H) (a : Δ) (c : C) :
    (ω (a.val * c).val.val : ℂ) * w₀ ((a.val * c).val * x).val =
    (ω c.val.val : ℂ) * w₀ (c.val * x).val := by
  have ha : a.val.val.val ∈ Γ := (mem_rationalNormOneSubgroup_iff_val _).mp a.property
  have hd : a.val.val.val⁻¹ * d.val * (τ) a.val.val.val = d.val :=
    (mem_normOneCentralizer θ d a.val.val).mp a.val.property
  simp only [Subgroup.coe_mul,map_mul ω,hΓ _ ha,one_mul,mul_assoc,
    flagWeight_mul hG hi hν D b hK hρ hb p d.val ha,hd]

include hν in
omit [IsAffine G.X.left] in
theorem centralizerFlagDensity_mk (hb : b.Transports) (hΓ : ∀ a ∈ Γ, ω a = 1)
    (x : H) (c : C) : g₀ x (leftQuotientMap (Δ) c) = (ω c.val.val : ℂ) * w₀ (c.val * x).val := by
  exact LeftCosetSpace.apply_out_mk (Δ) (f := fun c : C => (ω c.val.val : ℂ) * w₀ (c.val * x).val)
    (fun a ha => centralizerFlag_invariant hG hi hν D b hK hρ p d ω hb hΓ x ⟨a,ha⟩) c

variable {hG hi D b hK hρ p}

include hν in
set_option maxHeartbeats 1400000 in
/-- A single compact set and bound work for all representatives in `S`
and all characters trivial on rational points. -/
theorem FlagReduction.centralizer_compact_bound {S : Set (H)} (hS : IsCompact S)
    (E : FlagReduction hG hi D b hK hρ p ((fun x : H => x.val⁻¹ * d.val * (τ) x.val) '' S))
    (hb : b.Transports) :
    ∃ L : Set (Q), IsCompact L ∧ ∃ B : ℝ, ∀ ω : A →* Circle, (∀ a ∈ Γ, ω a = 1) →
      ∀ x ∈ S, let g := centralizerFlagDensity hG hi D b hK hρ p d ω x
               Function.support g ⊆ L ∧ ∀ q, ‖g q‖ ≤ B := by
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _
  obtain ⟨Y,hY,hcov⟩ := E.compact_cover d.property
  let U : Set (C) := Subtype.val ⁻¹' (Y * S⁻¹)
  have hU : IsCompact U := hC.isClosedEmbedding_subtypeVal.isCompact_preimage (hY.mul hS.inv)
  have hY' := hY.image (continuous_subtype_val (p := fun x : A => x ∈ H))
  obtain ⟨B,hB⟩ := flagWeight_compact_bound hG hi hν D b hK hρ p _ hY'
  refine ⟨leftQuotientMap (Δ) '' U,hU.image (leftQuotient_isOpenQuotientMap (Δ)).continuous,
    max B 0,?_⟩
  intro ω hΓ x hx g
  have hq (q : Q) (hq : g q ≠ 0) : ∃ c : C, c.val * x ∈ Y ∧ leftQuotientMap (Δ) c = q := by
    let t := q.out.val * x
    have hiw : ∀ a ∈ Λ, ∀ y : H, w₀ (a * y).val = w₀ y.val := by
      intro a ha y
      have hrat := (mem_rationalNormOneSubgroup_iff_val _).mp ha.1
      have hd : a.val⁻¹ * d.val * (τ) a.val = d.val := ha.2
      rw [Subgroup.coe_mul,flagWeight_mul hG hi hν D b hK hρ hb p d.val hrat,hd]
    have ht : w₀ (LeftCosetSpace.mk (Λ) t).out.val ≠ 0 := by
      rw [LeftCosetSpace.apply_out_mk (Λ) (f := fun y : H => w₀ y.val) hiw t]
      exact right_ne_zero_of_mul hq
    have he : rationalOrbitMap θ d.val (LeftCosetSpace.mk (Λ) t) = x.val⁻¹ * d.val * (τ) x.val :=
      twistedConj_left_mul (τ) d.val ⟨q.out.val.val,
        (mem_normOneCentralizer θ d q.out.val).mp q.out.property⟩ x.val
    obtain ⟨y,hy,hyq⟩ := hcov _ ht 1 (one_mem _) ⟨x,hx,by rw [one_mul,he]⟩
    have ha : t * y⁻¹ ∈ Λ := (LeftCosetSpace.mk_eq_mk_iff (Λ) y t).mp hyq
    let a : Δ := ⟨⟨_,rationalStabilizer_le θ d ha⟩,ha.1⟩
    refine ⟨a.val⁻¹ * q.out,?_,Eq.trans ?_ (show leftQuotientMap (Δ) q.out = q from Quotient.out_eq q)⟩
    · change (t * y⁻¹)⁻¹ * q.out.val * x ∈ Y
      rwa [mul_assoc,show q.out.val * x = t from rfl,mul_inv_rev,inv_inv,inv_mul_cancel_right]
    · refine (LeftCosetSpace.mk_eq_mk_iff (Δ) _ _).mpr ?_
      rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
      exact a.property
  constructor
  · intro q h
    obtain ⟨c,hc,he⟩ := hq q h
    exact ⟨c,⟨c.val * x,hc,x⁻¹,Set.inv_mem_inv.mpr hx,mul_inv_cancel_right _ _⟩,he⟩
  · intro q
    by_cases h : g q = 0
    · rw [h,norm_zero]; exact le_max_right _ _
    obtain ⟨c,hc,rfl⟩ := hq q h
    dsimp only [g]
    rw [centralizerFlagDensity_mk hG hi hν D b hK hρ p d ω hb hΓ,norm_mul,Circle.norm_coe,one_mul]
    exact (hB d.val _ ⟨_,hc,rfl⟩).trans (le_max_left _ _)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

include hν in
set_option maxHeartbeats 800000 in
theorem measurable_centralizerFlagDensity (hb : b.Transports) (hω : Continuous ω)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (x : H) : Measurable (g₀ x) := by
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _
  let : LocallyCompactSpace (C) := hC.locallyCompactSpace
  let : PolishSpace (C) := hC.polishSpace
  have hΔ : IsDiscrete (Δ : Set (C)) := (isDiscrete_rationalNormOneSubgroup F G).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective
  let u := fun c : C => (ω c.val.val : ℂ) * w₀ (c.val * x).val
  have hu : Measurable u := by
    have h1 : Continuous (fun c : C => (ω c.val.val : ℂ)) :=
      continuous_subtype_val.comp (hω.comp (continuous_subtype_val.comp continuous_subtype_val))
    have h2 : Continuous (fun c : C => (c.val * x).val) :=
      continuous_subtype_val.comp (continuous_subtype_val.mul_const x)
    exact h1.measurable.mul ((measurable_flagWeight hG hi hν D b hK hρ p d.val).comp h2.measurable)
  have hiu := centralizerFlag_invariant hG hi hν D b hK hρ p d ω hb hΓ x
  have he : g₀ x = descend (Δ) u hiu := by
    funext q
    exact congrArg (descend (Δ) u hiu) (Quotient.out_eq q)
  rw [he]
  exact measurable_descend ((Δ).isClosed_of_isDiscrete hΔ) u hu hiu

include hν in
set_option maxHeartbeats 1000000 in
/-- Absolute convergence with an upper bound on the integral of the norm
uniform in a compact set of representatives and in the unitary character. -/
theorem FlagReduction.centralizer_integrable {S : Set (H)} (hS : IsCompact S)
    (E : FlagReduction hG hi D b hK hρ p ((fun x : H => x.val⁻¹ * d.val * (τ) x.val) '' S))
    (hb : b.Transports) (M : OrbitalMeasures θ d) :
    ∃ B : ℝ, ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
      ∀ x ∈ S, let g := centralizerFlagDensity hG hi D b hK hρ p d ω x
               HasCompactSupport g ∧ Integrable g M.rational ∧
               (∫ q, ‖g q‖ ∂M.rational) ≤ B ∧
               ‖centralizerFlagWeight hG hi D b hK hρ p d ω M x‖ ≤ B := by
  obtain ⟨L,hL,B,hB⟩ := FlagReduction.centralizer_compact_bound hν d hS E hb
  have hΔ : IsDiscrete (Δ : Set (C)) := (isDiscrete_rationalNormOneSubgroup F G).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective
  let := leftQuotient_t2Space (Δ) ((Δ).isClosed_of_isDiscrete hΔ)
  let := M.rational_compatible.regular
  have hfin : M.rational L < ⊤ := hL.measure_lt_top
  refine ⟨B * M.rational.real L,?_⟩
  intro ω hω hΓ x hx g
  obtain ⟨hs,hbound⟩ := hB ω hΓ x hx
  have hm : Measurable g := measurable_centralizerFlagDensity hν d ω hb hω hΓ x
  have hint : Integrable g M.rational := by
    let : IsFiniteMeasure (M.rational.restrict L) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact (integrableOn_iff_integrable_of_support_subset hs).mp
      (Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound))
  have hnorm : (∫ q, ‖g q‖ ∂M.rational) ≤ B * M.rational.real L := by
    have hz (q : Q) (hq : q ∉ L) : ‖g q‖ = 0 :=
      norm_eq_zero.mpr (Classical.byContradiction fun h => hq (hs h))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hfin ?_)
    intro q _
    rw [norm_norm]
    exact hbound q
  exact ⟨HasCompactSupport.of_support_subset_isCompact hL hs,hint,hnorm,
    (norm_integral_le_integral_norm g).trans hnorm⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
