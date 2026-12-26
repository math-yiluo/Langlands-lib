import Langlands.TraceFormula.GeometricKernel.EllipticReduction

/-! # Orbit expansion of the rational diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G

variable (θ : G ≅ G)
local notation "τ" => adelicPointsIso F θ

/-- Left cosets of the rational twisted centralizer in the rational group. -/
abbrev RationalCosets (d : A) := LeftCosetSpace ((twistedCentralizer (τ) d).subgroupOf Γ)

theorem twist_rational {g : A} (hg : g ∈ Γ) : (τ) g ∈ Γ := by
  obtain ⟨q,rfl⟩ := hg
  exact ⟨_,(adelicPointsIso_rational θ q).symm⟩

/-- The rational element represented by a centralizer coset. -/
def orbitIndex (d : Γ) (q : RationalCosets θ d.val) : Γ :=
  ⟨q.out.val⁻¹ * d.val * (τ) q.out.val,
    mul_mem (mul_mem (inv_mem q.out.property) d.property) (twist_rational θ q.out.property)⟩

theorem orbitIndex_mk (d g : Γ) :
    (orbitIndex θ d (LeftCosetSpace.mk _ g)).val = g.val⁻¹ * d.val * (τ) g.val := by
  let q : RationalCosets θ d.val := LeftCosetSpace.mk _ g
  have h : LeftCosetSpace.mk _ g = LeftCosetSpace.mk ((twistedCentralizer (τ) d.val).subgroupOf Γ)
      q.out := (Quotient.out_eq q).symm
  have hm : q.out.val * g.val⁻¹ ∈ twistedCentralizer (τ) d.val :=
    (LeftCosetSpace.mk_eq_mk_iff _ g q.out).mp h
  have he := twistedConj_left_mul (τ) d.val ⟨_,hm⟩ g.val
  simp only [inv_mul_cancel_right] at he
  exact he

theorem orbitIndex_injective (d : Γ) : Function.Injective (orbitIndex θ d) := by
  intro q r h
  have he : q.out.val⁻¹ * d.val * (τ) q.out.val = r.out.val⁻¹ * d.val * (τ) r.out.val :=
    congrArg Subtype.val h
  have hm : r.out.val * q.out.val⁻¹ ∈ twistedCentralizer (τ) d.val := by
    rw [mem_twistedCentralizer]
    calc
      _ = q.out.val * (r.out.val⁻¹ * d.val * (τ) r.out.val) * ((τ) q.out.val)⁻¹ := by
        rw [map_mul,map_inv]; group
      _ = _ := by rw [← he]; group
  have heq := (LeftCosetSpace.mk_eq_mk_iff ((twistedCentralizer (τ) d.val).subgroupOf Γ)
    q.out r.out).mpr hm
  exact (Quotient.out_eq q).symm.trans (heq.trans (Quotient.out_eq r))

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {θ} {s Ω : Set (AdelicGroupPoints F G)}

namespace OrbitRepresentatives

variable (R : OrbitRepresentatives θ s Ω)

/-- The disjoint union of the orbit parametrizations. -/
def index (q : Σ j, RationalCosets θ (R.rep j).val) : Γ := orbitIndex θ (R.rep q.1) q.2

theorem index_injective : Function.Injective R.index := by
  rintro ⟨j,q⟩ ⟨k,r⟩ h
  have he : q.out.val⁻¹ * (R.rep j).val * (τ) q.out.val =
      r.out.val⁻¹ * (R.rep k).val * (τ) r.out.val := congrArg Subtype.val h
  have hjk : j = k := by
    apply R.unique
    refine ⟨q.out.val * r.out.val⁻¹,mul_mem q.out.property (inv_mem r.out.property),?_⟩
    calc
      _ = r.out.val * (q.out.val⁻¹ * (R.rep j).val * (τ) q.out.val) * ((τ) r.out.val)⁻¹ := by
        rw [map_mul,map_inv]; group
      _ = _ := by rw [he]; group
  subst k
  exact congrArg (Sigma.mk j) (orbitIndex_injective θ (R.rep j) h)

theorem mem_range_index (d : Γ) (hd : d.val ∈ s) {x : A} (hx : x ∈ H)
    {z : A} (hz : z ∈ Z) (h : z * (x⁻¹ * d.val * (τ) x) ∈ Ω) : d ∈ Set.range R.index := by
  obtain ⟨j,g,hg,he⟩ := R.cover d.val d.property hd x hx z hz h
  exact ⟨⟨j,LeftCosetSpace.mk _ ⟨g,hg⟩⟩,Subtype.ext
    ((orbitIndex_mk θ (R.rep j) ⟨g,hg⟩).trans he)⟩

end OrbitRepresentatives

/-- The individual integrand, retaining the twisting character. -/
def orbitSummand (hG : IsConnectedReductive G) (θ : G ≅ G) (ω : A →* Circle)
    (f : A → ℂ) (d x : A) : ℂ := (ω x : ℂ) * average hG f (x⁻¹ * d * adelicPointsIso F θ x)

/-- Periodization of a single rational orbit. -/
def orbitPeriod (hG : IsConnectedReductive G) (θ : G ≅ G) (ω : A →* Circle)
    (f : A → ℂ) (d x : A) : ℂ :=
  ∑' q : RationalCosets θ d, orbitSummand hG θ ω f d (q.out.val * x)

theorem orbitSummand_active {hG : IsConnectedReductive G} {ω : A →* Circle} {f : A → ℂ}
    (hf : Function.support f ⊆ Ω) {d x : A} (h : orbitSummand hG θ ω f d x ≠ 0) :
    ∃ z ∈ Z, z * (x⁻¹ * d * (τ) x) ∈ Ω := by
  unfold orbitSummand average centralAverage at h
  obtain ⟨z,hz⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul h)
  exact ⟨z.val,z.property,hf hz⟩

variable (hG : IsConnectedReductive G) {ω : AdelicGroupPoints F G →* Circle}

theorem orbitSummand_translate (hω : ∀ a ∈ Γ, ω a = 1) (f : A → ℂ) (d : Γ)
    (q : RationalCosets θ d.val) (x : A) :
    orbitSummand hG θ ω f d.val (q.out.val * x) =
      orbitSummand hG θ ω f (orbitIndex θ d q).val x := by
  simp only [orbitSummand,orbitIndex,map_mul,hω _ q.out.property,one_mul,mul_inv_rev,mul_assoc]

set_option maxHeartbeats 800000 in
theorem OrbitRepresentatives.classSum_eq (R : OrbitRepresentatives θ s Ω)
    (hs : ∀ p ∈ Γ, ∀ d ∈ Γ, p⁻¹ * d * (τ) p ∈ s ↔ d ∈ s)
    (hω : ∀ a ∈ Γ, ω a = 1) (hΩ : IsCompact Ω) {f : A → ℂ}
    (hf : Continuous f) (hsupp : Function.support f ⊆ Ω) {x : A} (hx : x ∈ H) :
    classSum hG θ ω s f x = ∑ j, orbitPeriod hG θ ω f (R.rep j).val x := by
  let u (d : Γ) := s.indicator (fun g => orbitSummand hG θ ω f g x) d.val
  have hu : classSum hG θ ω s f x = ∑' d, u d := by
    simp only [classSum, rationalSum, one_mul, u, orbitSummand]
    rfl
  have hδ (d : Γ) (hd : d ∈ Function.support u) :
      d.val ∈ s ∧ orbitSummand hG θ ω f d.val x ≠ 0 := by
    have hds := Set.mem_of_indicator_ne_zero hd
    exact ⟨hds, by simpa only [Function.mem_support,u,Set.indicator_of_mem hds] using hd⟩
  have hrange : Function.support u ⊆ Set.range R.index := by
    intro d hd
    obtain ⟨z,hz,hz'⟩ := orbitSummand_active hsupp (hδ d hd).2
    exact R.mem_range_index d (hδ d hd).1 hx hz hz'
  have hsum : Summable u := by
    have hfin := (centralAverageStatement hG Ω hΩ).2.2 f hf hsupp
    apply summable_of_hasFiniteSupport
    refine (hfin.2.2.2 (τ) {x} {x} isCompact_singleton isCompact_singleton).subset ?_
    intro d hd
    have h := (hδ d hd).2
    unfold orbitSummand at h
    exact ⟨x,rfl,x,rfl,right_ne_zero_of_mul h⟩
  rw [hu, ← R.index_injective.tsum_eq hrange]
  refine (hsum.comp_injective R.index_injective).tsum_sigma.trans ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun q => ?_
  have hmem := (hs q.out.val q.out.property _ (R.rep j).property).mpr (R.selected j)
  exact (Set.indicator_of_mem hmem (fun g => orbitSummand hG θ ω f g x)).trans
    (orbitSummand_translate hG hω f (R.rep j) q x).symm

end Langlands.TraceFormula.GeometricKernel.Adelic
