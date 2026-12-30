import Langlands.TraceFormula.GeometricKernel.FiniteFlags

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (hν : IsGenericCocharacter i ν) {θ : G ≅ G} (b : BasedAction i ν θ)
  (hb : b.Transports) (I : Index b.perm)
local notation "A" => AdelicGroupPoints F G
local notation "J" => roots b.perm I
local notation "P" => parabolic i ν J
local notation "M" => standardLeviPoints i ν J
local notation "N" => standardUnipotentPoints i ν J
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "π₀" => principal F G
local notation "L" => levi i ν J

variable (hθ : FixesPair i ν θ) (s : Regular θ)
local notation "d₀" => Subtype.val (regularPoint s)
local notation "p₀" => LeftCosetSpace.mk (Subgroup.subgroupOf (P) Γ)
local notation "t₀" => flagLift hG hi hν b hb I hθ s

/-- Rational elements carrying the given twisted point into the standard Levi. -/
def leviTransporters : Set (Γ) := {t | t.val * d₀ * ((τ) t.val)⁻¹ ∈ L}

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hb in
theorem adelicPointsIso_levi {x : A} (hx : x ∈ L) : (τ) x ∈ L := by
  obtain ⟨q,hq,rfl⟩ := (mem_levi_iff i ν J _).mp hx
  have h := (hb _ (roots_subset b.perm I)).2.1
  rw [image_roots] at h
  rw [adelicPointsIso_rational]
  exact (mem_levi_iff i ν J _).mpr ⟨_,(comp_mem_iff θ h _).mpr hq,rfl⟩

include hG hi hν hb hθ in
set_option maxHeartbeats 900000 in
/-- A rational parabolic element carrying a regular Levi element back into the Levi
already lies in the Levi. -/
theorem mem_levi_of_twisted_mem {x y : A} (hx : x ∈ P) (hy : y ∈ L)
    (hs : y ∈ (regularClass s).val) (he : x * y * ((τ) x)⁻¹ ∈ L) : x ∈ L := by
  obtain ⟨a,ha⟩ := exists_parabolicRows hG hi hν b hb I
  obtain ⟨⟨m,n⟩,hmn⟩ := a.surjective ⟨x,hx⟩
  have hval : π₀ (n.val * m.val) = x := (ha m n).symm.trans (congrArg Subtype.val hmn)
  rw [map_mul] at hval
  let z := π₀ m.val * y * ((τ) (π₀ m.val))⁻¹
  have hm : π₀ m.val ∈ L := (leviEquiv i ν J m).property
  have hz : z ∈ L := mul_mem (mul_mem hm hy) (inv_mem (adelicPointsIso_levi b hb I hm))
  have hc : z ∈ (regularClass s).val := by
    rw [regularClass_eq_twistedClass hG] at hs ⊢
    obtain ⟨u,hu,rfl⟩ := hs
    refine ⟨u * (π₀ m.val)⁻¹,mul_mem hu (inv_mem (mem_rationalSubgroup_iff_principal.mpr
      ⟨m.val,rfl⟩)),?_⟩
    simp only [z,mul_inv_rev,inv_inv,map_mul,map_inv,mul_assoc]
  have hu := existsUnique_regularLeviConjugator hG hi hν b hb I hθ s
    (levi_le_parabolic i ν J hz) hc
  have hn : n = 1 := by
    apply hu.unique
    · rw [← hval] at he
      simpa only [z,map_mul,mul_inv_rev,mul_assoc] using he
    · simpa only [Subgroup.coe_one,map_one,inv_one,one_mul,mul_one] using hz
  rw [hn,Subgroup.coe_one,map_one,one_mul] at hval
  exact hval ▸ hm

include hG hi hν hb hθ in
set_option maxHeartbeats 700000 in
theorem leviTransporters_coset_eq_iff {u v : Γ} (hu : u ∈ leviTransporters b I s)
    (hv : v ∈ leviTransporters b I s) :
    p₀ u = p₀ v ↔ v.val * u.val⁻¹ ∈ L := by
  rw [LeftCosetSpace.mk_eq_mk_iff]
  refine ⟨fun hp => ?_,fun h => levi_le_parabolic i ν J h⟩
  have hs : u.val * d₀ * ((τ) u.val)⁻¹ ∈ (regularClass s).val := by
    rw [regularClass_eq_twistedClass hG]
    refine ⟨u.val⁻¹,inv_mem u.property,?_⟩
    rw [inv_inv,map_inv]
    rfl
  refine mem_levi_of_twisted_mem hG hi hν b hb I hθ s hp hu hs ?_
  rw [map_mul,map_inv,mul_inv_rev,inv_inv]
  simpa only [mul_assoc,inv_mul_cancel_left] using
    (show v.val * d₀ * ((τ) v.val)⁻¹ ∈ L from hv)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hb in
set_option maxHeartbeats 700000 in
theorem leviTransporters_incident {u : Γ} (hu : u ∈ leviTransporters b I s) :
    p₀ u ∈ incidentFlags b I s := by
  let q : Cosets b.perm I := p₀ u
  have hp : q.out.val * u.val⁻¹ ∈ P :=
    (LeftCosetSpace.mk_eq_mk_iff ((P).subgroupOf Γ) u q.out).mp (Quotient.out_eq q).symm
  have hτ := (adelicPointsIso_mem_parabolic i ν J θ (by
    have h := (hb _ (roots_subset b.perm I)).1
    rw [image_roots] at h
    exact h) _).mpr hp
  have h := mul_mem (mul_mem hp (levi_le_parabolic i ν J hu)) (inv_mem hτ)
  change q.out.val * d₀ * ((τ) q.out.val)⁻¹ ∈ P
  rw [map_mul,map_inv,mul_inv_rev,inv_inv] at h
  simpa only [mul_assoc,inv_mul_cancel_left] using h

set_option maxHeartbeats 800000 in
/-- The Levi lifts are a complete family of distinct left Levi coset representatives. -/
theorem existsUnique_flag_of_leviTransporter (u : Γ) (hu : u ∈ leviTransporters b I s) :
    ∃! q : incidentFlags b I s, u.val * (t₀ q).val⁻¹ ∈ L := by
  let q : incidentFlags b I s := ⟨p₀ u,leviTransporters_incident b hb I s hu⟩
  have he (r : incidentFlags b I s) : r = q ↔ u.val * (t₀ r).val⁻¹ ∈ L := by
    rw [← leviTransporters_coset_eq_iff hG hi hν b hb I hθ s
      (show t₀ r ∈ leviTransporters b I s from (flagLift_spec hG hi hν b hb I hθ s r).2) hu]
    exact ⟨by rintro rfl; exact (flagLift_spec hG hi hν b hb I hθ s q).1,
      fun h => Subtype.ext ((flagLift_spec hG hi hν b hb I hθ s r).1.symm.trans h)⟩
  exact ⟨q,(he q).mp rfl,fun r hr => (he r).mpr hr⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
