import Langlands.TraceFormula.GeometricKernel.RegularLeviLift
import Langlands.TraceFormula.GeometricKernel.FixedCocharacter

/-! # The full regular centralizer in the Levi of an incident flag -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.SimultaneousTransfer

private theorem conjugate_fixed {H : Type*} [Group H] (φ : H →* H) {s t c : H}
    (he : Commute (t * s * (φ t)⁻¹) c) (hc : φ c = c) :
    s * φ (t⁻¹ * c * t) * s⁻¹ = t⁻¹ * c * t := by
  rw [map_mul,map_mul,map_inv,hc]
  calc
    _ = t⁻¹ * ((t * s * (φ t)⁻¹) * c) * φ t * s⁻¹ := by group
    _ = _ := by rw [he.eq]; group

section Scheme

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} (s : Regular θ)

local notation "Z" => endomorphismFixedSubgroup (Iso.hom (adjointAt θ s.val))

private theorem commute_regular_sections {U : Over (Spec (CommRingCat.of F))} {x y : U ⟶ G.X}
    (hx : x ∈ (Z).carrier U) (hy : y ∈ (Z).carrier U) : Commute x y := by
  obtain ⟨m⟩ := s.property
  have : IsCommMonObj m.Z.X := m.commutative
  rw [← m.represents.2] at hx hy
  obtain ⟨a,rfl⟩ := SubgroupFunctor.mem_range.mp hx
  obtain ⟨c,rfl⟩ := SubgroupFunctor.mem_range.mp hy
  exact (Commute.all a c).map ((yonedaGrp.map m.i).app (Opposite.op U)).hom

set_option maxHeartbeats 600000 in
/-- If the conjugated regular point centralizes a fixed cocharacter,
its full centralizer centralizes that cocharacter after the same transport.
The inclusion holds over arbitrary test schemes. -/
theorem regularCentralizer_mem_dynamic {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hχ : χ ≫ θ.hom = χ) {U : Over (Spec (CommRingCat.of F))} {t x : U ⟶ G.X}
    (ht : t * G.constantPoint s.val U * (t ≫ θ.hom.hom.hom)⁻¹ ∈ (Dynamic.centralizer χ).carrier U)
    (hx : x ∈ (Z).carrier U) : t * x * t⁻¹ ∈ (Dynamic.centralizer χ).carrier U := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer,mem_torusCentralizer] at ht ⊢
  intro V a u
  let φ := ((yonedaGrp.map θ.hom).app (Opposite.op V)).hom
  let c := u ≫ χ.hom.hom
  have hc : φ c = c := by
    change (u ≫ χ.hom.hom) ≫ θ.hom.hom.hom = u ≫ χ.hom.hom
    rw [Category.assoc,← Grp.comp_hom_hom,hχ]
  have he := ht V a u
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,constantPoint_naturality,
    ← Category.assoc a t] at he
  have hmem : (a ≫ t)⁻¹ * c * (a ≫ t) ∈ (Z).carrier V := by
    rw [mem_endomorphismFixedSubgroup,adjointAt,Iso.trans_hom,Grp.comp_hom_hom,
      ← Category.assoc,comp_innerIso_hom]
    exact conjugate_fixed φ he hc
  have h := (commute_regular_sections s ((Z).comp_mem a hx) hmem).eq
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv]
  change ((a ≫ t) * (a ≫ x) * (a ≫ t)⁻¹) * c = c * ((a ≫ t) * (a ≫ x) * (a ≫ t)⁻¹)
  calc
    _ = (a ≫ t) * ((a ≫ x) * ((a ≫ t)⁻¹ * c * (a ≫ t))) * (a ≫ t)⁻¹ := by group
    _ = _ := by rw [h]; group

end Scheme

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
  {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm) (s : Regular θ)

local notation "A" => AdelicGroupPoints F G
local notation "J" => roots b.perm I
local notation "τ" => adelicPointsIso F θ
local notation "C" => twistedCentralizer (τ) (Subtype.val (regularPoint s))
local notation "M" => AdelicSubgroupPoints.adelicPoints F G (standardLevi i ν J)

include hG hi hν in
set_option maxHeartbeats 800000 in
/-- Transport into an adelic standard Levi carries the entire twisted
centralizer of a regular point into that Levi. -/
theorem regularCentralizer_mem_levi {t x : A}
    (ht : t * (regularPoint s).val * ((τ) t)⁻¹ ∈ M) (hx : x ∈ C) :
    t * x * t⁻¹ ∈ M := by
  obtain ⟨χ,-,hM,-,hχ⟩ := b.exists_fixed_dynamic_of_index hG hi hν I
  let U := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (Adeles F)))
  change _ ∈ (standardLevi i ν J).carrier U at ht ⊢
  rw [hM] at ht ⊢
  refine regularCentralizer_mem_dynamic s hχ ?_ ?_
  · rw [← rational_basePointEquiv]
    exact ht
  · rw [mem_endomorphismFixedSubgroup,adjointAt,Iso.trans_hom,Grp.comp_hom_hom,
      ← Category.assoc,comp_innerIso_hom,← rational_basePointEquiv]
    change (regularPoint s).val * (τ) x * (regularPoint s).val⁻¹ = x
    change x⁻¹ * (regularPoint s).val * (τ) x = (regularPoint s).val at hx
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at hx
    rw [hx,mul_inv_cancel_right]

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hb : b.Transports)
  (hθ : FixesPair i ν θ)

local notation "t₀" => fun q => Subtype.val (flagLift hG hi hν b hb I hθ s q)

/-- The homomorphism of the full adelic twisted centralizer into the
ambient adelic Levi subgroup associated with an incident flag. -/
def flagLeviHom (q : incidentFlags b I s) : (C) →* (M) where
  toFun x := ⟨t₀ q * x.val * (t₀ q)⁻¹,by
    apply regularCentralizer_mem_levi hG hi hν b I s _ x.property
    obtain ⟨z,hz,h⟩ := (mem_levi_iff i ν (J) _).mp (flagLift_spec hG hi hν b hb I hθ s q).2
    rw [← h]
    exact (standardLevi i ν J).comp_mem _ hz⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem flagLeviHom_val (q : incidentFlags b I s) (x : C) :
    (flagLeviHom hG hi hν b I s hb hθ q x).val = t₀ q * x.val * (t₀ q)⁻¹ := rfl

theorem flagLeviHom_injective (q : incidentFlags b I s) :
    Function.Injective (flagLeviHom hG hi hν b I s hb hθ q) := by
  intro x y h
  have h' := congrArg Subtype.val h
  rw [flagLeviHom_val,flagLeviHom_val] at h'
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h'))

theorem continuous_flagLeviHom (q : incidentFlags b I s) :
    Continuous (flagLeviHom hG hi hν b I s hb hθ q) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

end Langlands.TraceFormula.GeometricKernel.Adelic
