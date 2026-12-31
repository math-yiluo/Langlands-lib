import Langlands.TraceFormula.GeometricKernel.LeviTransporters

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
local notation "C" => twistedCentralizer (τ) (d₀)
local notation "g₀" => rationalFlagLift hG hi hν b hb I hθ s

/-- The rational twisted Levi classes inside the regular class. -/
def regularLeviClasses : Set (Set (A)) :=
  twistedClass (L) (τ) '' (↑(L) ∩ (regularClass s).val)

/-- The rational twisted Levi class attached to one incident flag. -/
def flagLeviClass (q : incidentFlags b I s) : Set (A) :=
  twistedClass (L) (τ) ((t₀ q).val * d₀ * ((τ) (t₀ q).val)⁻¹)

local notation "O₀" => flagLeviClass hG hi hν b hb I hθ s

private theorem commute_transport {H : Type*} [Group H] {t v y : H}
    (hc : Commute v (t⁻¹ * y * t)) : Commute (t * v * t⁻¹) y := by
  change t * v * t⁻¹ * y = y * (t * v * t⁻¹)
  calc
    _ = t * (v * (t⁻¹ * y * t)) * t⁻¹ := by group
    _ = _ := by rw [hc.eq]; group

set_option maxHeartbeats 800000 in
/-- The rational twisted centralizer is contained in each transported rational Levi. -/
theorem flagLift_centralizer_mem (q : incidentFlags b I s) {x : A}
    (hx : x ∈ Γ) (hc : x ∈ C) : (t₀ q).val * x * (t₀ q).val⁻¹ ∈ L := by
  obtain ⟨v,rfl⟩ := mem_rationalSubgroup_iff_principal.mp hx
  obtain ⟨χ,-,hM,-,hχ⟩ := b.exists_fixed_dynamic_of_index hG hi hν I
  have h : Commute v ((g₀ q)⁻¹ * cocharacterAtTwo χ * g₀ q) := by
    apply GeometricKernel.principal_injective (F := F) (G := G)
    rw [map_mul,map_mul (π₀) (_⁻¹ * _ * g₀ q) v]
    exact congrArg Subtype.val (regularCentralizer_comm s ⟨_,hc⟩
      ⟨_,rationalFlagLift_conjugate_mem hG hi hν b hb I hθ s hM hχ q⟩)
  have hm : g₀ q * v * (g₀ q)⁻¹ ∈ M := by
    rw [standardLeviPoints,hM,mem_dynamicCentralizer_iff_commute_two]
    exact commute_transport h
  have he : π₀ (g₀ q * v * (g₀ q)⁻¹) ∈ L := (leviEquiv i ν J ⟨_,hm⟩).property
  rw [map_mul,map_mul,map_inv,principal_rationalFlagLift] at he
  exact he

private theorem centralizes_of_eq {H : Type*} [Group H] (f : H →* H) {d t u m : H}
    (he : m⁻¹ * (t * d * (f t)⁻¹) * f m = u * d * (f u)⁻¹) :
    (t⁻¹ * m * u)⁻¹ * d * f (t⁻¹ * m * u) = d := by
  rw [map_mul,map_mul,map_inv]
  calc
    _ = u⁻¹ * (m⁻¹ * (t * d * (f t)⁻¹) * f m) * f u := by group
    _ = _ := by rw [he]; group

set_option maxHeartbeats 800000 in
theorem mem_flagLeviClass_iff (q : incidentFlags b I s) (u : Γ) :
    u.val * d₀ * ((τ) u.val)⁻¹ ∈ O₀ q ↔ u.val * (t₀ q).val⁻¹ ∈ L := by
  constructor
  · rintro ⟨m,hm,he⟩
    have hm' := parabolic_le_rational i ν J (levi_le_parabolic i ν J hm)
    have hc : (t₀ q).val⁻¹ * m * u.val ∈ C :=
      centralizes_of_eq (τ).toMonoidHom he
    have ha := flagLift_centralizer_mem hG hi hν b hb I hθ s q
      (mul_mem (mul_mem (inv_mem (t₀ q).property) hm') u.property) hc
    have heq : (t₀ q).val * ((t₀ q).val⁻¹ * m * u.val) * (t₀ q).val⁻¹ =
        m * (u.val * (t₀ q).val⁻¹) := by group
    rw [heq,Subgroup.mul_mem_cancel_left _ hm] at ha
    exact ha
  · intro h
    refine ⟨_,inv_mem h,?_⟩
    rw [inv_inv,map_inv,map_mul,map_inv]
    group

set_option maxHeartbeats 700000 in
theorem existsUnique_mem_flagLeviClass {x : A} (hx : x ∈ L) (hs : x ∈ (regularClass s).val) :
    ∃! q : incidentFlags b I s, x ∈ O₀ q := by
  rw [regularClass_eq_twistedClass hG] at hs
  obtain ⟨u,hu,rfl⟩ := hs
  let t : Γ := ⟨u⁻¹,inv_mem hu⟩
  have he : t.val * d₀ * ((τ) t.val)⁻¹ = u⁻¹ * π₀ s.val * (τ) u := by
    change u⁻¹ * π₀ s.val * ((τ) u⁻¹)⁻¹ = _
    rw [map_inv,inv_inv]
  rw [← he] at hx ⊢
  simp only [mem_flagLeviClass_iff]
  exact existsUnique_flag_of_leviTransporter hG hi hν b hb I hθ s t hx

private theorem class_eq_of_mem {H : Type*} [Group H] {R : Subgroup H}
    {B : Type*} [FunLike B H H] [MonoidHomClass B H H] {f : B} {x y : H}
    (hy : y ∈ twistedClass R f x) : twistedClass R f y = twistedClass R f x := by
  obtain ⟨u,hu,rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨u * v,mul_mem hu hv,by simp only [mul_inv_rev,map_mul,mul_assoc]⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨u⁻¹ * v,mul_mem (inv_mem hu) hv,?_⟩
    rw [map_mul,map_inv]
    group

theorem flagLeviClass_mem (q : incidentFlags b I s) : O₀ q ∈ regularLeviClasses b I s := by
  refine ⟨_,⟨(flagLift_spec hG hi hν b hb I hθ s q).2,?_⟩,rfl⟩
  rw [regularClass_eq_twistedClass hG]
  refine ⟨(t₀ q).val⁻¹,inv_mem (t₀ q).property,?_⟩
  rw [inv_inv,map_inv]
  rfl

set_option maxHeartbeats 800000 in
/-- Incident flags are in bijection with the rational twisted Levi classes
in the regular class, without multiplicity. -/
def flagLeviClassEquiv : incidentFlags b I s ≃ regularLeviClasses b I s :=
  Equiv.ofBijective (fun q => ⟨O₀ q,flagLeviClass_mem hG hi hν b hb I hθ s q⟩) (by
    constructor
    · intro q r he
      have he' : O₀ q = O₀ r := congrArg Subtype.val he
      have hq : (t₀ q).val * d₀ * ((τ) (t₀ q).val)⁻¹ ∈ O₀ q :=
        (mem_flagLeviClass_iff hG hi hν b hb I hθ s q (t₀ q)).mpr (by simp)
      have hs : (t₀ q).val * d₀ * ((τ) (t₀ q).val)⁻¹ ∈ (regularClass s).val := by
        rw [regularClass_eq_twistedClass hG]
        refine ⟨(t₀ q).val⁻¹,inv_mem (t₀ q).property,?_⟩
        rw [inv_inv,map_inv]
        rfl
      exact (existsUnique_mem_flagLeviClass hG hi hν b hb I hθ s
        (flagLift_spec hG hi hν b hb I hθ s q).2 hs).unique hq (he' ▸ hq)
    · rintro ⟨_,x,⟨hx,hs⟩,rfl⟩
      obtain ⟨q,hq,-⟩ := existsUnique_mem_flagLeviClass hG hi hν b hb I hθ s hx hs
      exact ⟨q,Subtype.ext (class_eq_of_mem hq).symm⟩)

theorem flagLeviClassEquiv_val (q : incidentFlags b I s) :
    (flagLeviClassEquiv hG hi hν b hb I hθ s q).val = O₀ q := rfl

include hG hi hν hb hθ in
theorem finite_regularLeviClasses : (regularLeviClasses b I s).Finite := by
  have : Finite (incidentFlags b I s) := (finite_incidentFlags hG hi hν b hb I hθ s).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (flagLeviClassEquiv hG hi hν b hb I hθ s))

end Langlands.TraceFormula.GeometricKernel.Adelic
