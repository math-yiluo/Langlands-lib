import Langlands.TraceFormula.GeometricKernel.RationalOrbits

/-! # Compact support modulo the rational twisted centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints RestrictionSplitCentre ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G

/-- Rational twisted centralizer, viewed in the norm-one adelic group. -/
def rationalStabilizer (θ : G ≅ G) (d : A) : Subgroup H :=
  Γ₁ ⊓ (twistedCentralizer (adelicPointsIso F θ) d).subgroupOf H

variable (θ : G ≅ G) (d : AdelicGroupPoints F G)
local notation "τ" => adelicPointsIso F θ
local notation "Λ" => rationalStabilizer θ d
local notation "Q" => LeftCosetSpace (Λ)

theorem isDiscrete_rationalStabilizer : IsDiscrete (Λ : Set H) :=
  (isDiscrete_rationalNormOneSubgroup F G).mono (show Λ ≤ Γ₁ from inf_le_left)

/-- Quotient of the norm-one Haar measure by counting measure on the stabilizer. -/
def rationalOrbitMeasure : Measure Q :=
  LeftCosetSpace.haarQuotientMeasure (Λ) (isDiscrete_rationalStabilizer θ d)

/-- The orbit map on the quotient by the rational stabilizer. -/
def rationalOrbitMap : Q → A :=
  LeftCosetSpace.lift (Λ) (fun x => x.val⁻¹ * d * (τ) x.val) fun a x =>
    twistedConj_left_mul (τ) d ⟨a.val.val,a.property.2⟩ x.val

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem rationalOrbitMap_out (q : Q) :
    rationalOrbitMap θ d q = q.out.val⁻¹ * d * (τ) q.out.val := by
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
theorem continuous_rationalOrbitMap : Continuous (rationalOrbitMap θ d) := by
  apply (LeftCosetSpace.isQuotientMap_mk (Λ)).continuous_iff.mpr
  exact (continuous_subtype_val.inv.mul_const d).mul ((τ).continuous.comp continuous_subtype_val)

variable {θ d} {s Ω : Set (AdelicGroupPoints F G)}

set_option maxHeartbeats 900000 in
/-- Finitely many transporter translates suffice after passing to the rational
stabilizer, uniformly even in the split central coordinate. -/
theorem EllipticReduction.compact_cover (E : EllipticReduction θ s Ω) (hd : d ∈ Γ) (hs : d ∈ s) :
    ∃ K : Set Q, IsCompact K ∧ ∀ q : Q, ∀ z ∈ Z, z * rationalOrbitMap θ d q ∈ Ω → q ∈ K := by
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
  refine ⟨⋃ e : J, (fun y : H => LeftCosetSpace.mk (Λ) (ρ e * y)) '' Y,
    isCompact_iUnion fun e => hY.image ((LeftCosetSpace.continuous_mk _).comp
      (continuous_const.mul continuous_id)), ?_⟩
  intro q z hz h
  rw [rationalOrbitMap_out] at h
  obtain ⟨p,hp,e,he,_,hpe⟩ := E.reduce _ q.out.property d hd hs z hz h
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
  refine Set.mem_iUnion.mpr ⟨j,p₁⁻¹ * q.out,hp,?_⟩
  refine Eq.trans ?_ (show LeftCosetSpace.mk (Λ) q.out = q from Quotient.out_eq q)
  rw [LeftCosetSpace.mk_eq_mk_iff]
  convert ha using 1
  group

theorem EllipticReduction.isCompact_preimage (E : EllipticReduction θ s Ω) (hΩ : IsCompact Ω)
    (hd : d ∈ Γ) (hs : d ∈ s) : IsCompact (rationalOrbitMap θ d ⁻¹' Ω) := by
  obtain ⟨K,hK,h⟩ := E.compact_cover hd hs
  exact hK.of_isClosed_subset (hΩ.isClosed.preimage (continuous_rationalOrbitMap θ d))
    fun q hq => h q 1 (one_mem _) (by rwa [one_mul])

variable (hG : IsConnectedReductive G) {ω : AdelicGroupPoints F G →* Circle}
  {f : AdelicGroupPoints F G → ℂ}

/-- Integral over the norm-one group modulo the rational twisted centralizer. -/
def rationalOrbitIntegral (θ : G ≅ G) (ω : A →* Circle) (f : A → ℂ) (d : A) : ℂ :=
  ∫ q : LeftCosetSpace (rationalStabilizer θ d), orbitSummand hG θ ω f d q.out.val
    ∂rationalOrbitMeasure θ d

theorem orbitSummand_invariant (hωΓ : ∀ a ∈ Γ, ω a = 1) (f : A → ℂ) (a : Λ) (x : H) :
    orbitSummand hG θ ω f d (a.val * x).val = orbitSummand hG θ ω f d x.val := by
  have ha := hωΓ _ ((mem_rationalNormOneSubgroup_iff_val _).mp a.property.1)
  have ht := twistedConj_left_mul (τ) d ⟨a.val.val,a.property.2⟩ x.val
  simp only [orbitSummand,Subgroup.coe_mul,ht,map_mul ω,ha,one_mul]

theorem continuous_orbitSummand (θ : G ≅ G) (d : A) (hω : Continuous ω) (hf : Continuous f)
    (hΩ : IsCompact Ω) (hsupp : Function.support f ⊆ Ω) : Continuous (orbitSummand hG θ ω f d) := by
  have hc : Continuous (average hG f) :=
    ((centralAverageStatement hG Ω hΩ).2.2 f hf hsupp).2.1.continuous
  exact (continuous_subtype_val.comp hω).mul
    (hc.comp ((continuous_inv.mul_const d).mul (adelicPointsIso F θ).continuous))

theorem EllipticReduction.integrable_orbitSummand (E : EllipticReduction θ s Ω)
    (hd : d ∈ Γ) (hs : d ∈ s) (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    (hf : Continuous f) (hΩ : IsCompact Ω) (hsupp : Function.support f ⊆ Ω) :
    Integrable (fun q : Q => orbitSummand hG θ ω f d q.out.val) (rationalOrbitMeasure θ d) := by
  let : IsClosed (Λ : Set H) := Subgroup.isClosed_of_isDiscrete _ (isDiscrete_rationalStabilizer θ d)
  let : BorelSpace Q := LeftCosetSpace.quotient_borelSpace _
  let : IsLocallyFiniteMeasure (rationalOrbitMeasure θ d) :=
    LeftCosetSpace.isLocallyFiniteMeasure_haarQuotientMeasure _ (isDiscrete_rationalStabilizer θ d)
  have hc : Continuous (fun q : Q => orbitSummand hG θ ω f d q.out.val) := by
    rw [RankinSelbergGlobal.Unfolding.out_eq_lift (Λ) (fun x : H => orbitSummand hG θ ω f d x.val)
      (orbitSummand_invariant (θ := θ) (d := d) hG hωΓ f)]
    apply (LeftCosetSpace.isQuotientMap_mk (Λ)).continuous_iff.mpr
    exact (continuous_orbitSummand hG θ d hω hf hΩ hsupp).comp continuous_subtype_val
  obtain ⟨K,hK,h⟩ := E.compact_cover hd hs
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro q hq
  obtain ⟨z,hz,hz'⟩ := orbitSummand_active hsupp hq
  exact h q z hz (by rwa [rationalOrbitMap_out])

end Langlands.TraceFormula.GeometricKernel.Adelic
