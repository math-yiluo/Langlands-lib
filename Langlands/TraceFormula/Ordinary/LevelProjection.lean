import Langlands.TraceFormula.Ordinary.LevelTopology
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Lifting local classes to the outside level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj Pointwise Topology

namespace Langlands.TraceFormula.Ordinary.CentralDatum.Level

open CentralFibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (kernel A.Z)
local notation "p₁" => leftQuotientMap (kernel A.Z)
local notation "p₂" => leftQuotientMap L.centre

/-- Taking components in `V` on the level subgroup. -/
def inside : L.levelGroup →ₜ* L.Domain where
  toFun x := ⟨_, L.local_of_level x.property⟩
  map_one' := Subtype.ext (map_one (atPlaces F G L.V))
  map_mul' x y := Subtype.ext (map_mul (atPlaces F G L.V) x.val.val y.val.val)
  continuous_toFun := ((atPlaces F G L.V).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem placeClass_level (x : L.levelGroup) : L.placeClass (p₁ x.val) = p₂ (L.inside x) :=
  (L.placeClass_mk x.val).trans (dite_eq_left (L.local_of_level x.property))

/-- Allow a local central correction to the components of a norm-one element. -/
def corrected : L.centre × L.levelGroup →ₜ* L.Domain where
  toFun p := p.1.val * L.inside p.2
  map_one' := by change 1 * L.inside 1 = 1; rw [map_one, mul_one]
  map_mul' p q := by
    change p.1.val * q.1.val * L.inside (p.2 * q.2) = _
    rw [map_mul, mul_assoc, ← mul_assoc q.1.val,
      ← Subgroup.mem_center_iff.mp (L.centre_le q.1.property) (L.inside p.2),
      mul_assoc, mul_assoc]
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
    (L.inside.continuous.comp continuous_snd)

theorem corrected_surjective : Function.Surjective L.corrected := by
  intro y
  obtain ⟨z,hz⟩ := (mem_domain A.Z (ofPlaces F G L.V y.val)).mp y.property
  let x : H := ⟨_,hz⟩
  have he : atPlaces F G L.V x.val = atPlaces F G L.V z.val * y.val := by
    rw [show x.val = z.val * ofPlaces F G L.V y.val from rfl, map_mul, atPlaces_ofPlaces]
  have hx : x ∈ L.levelGroup := by
    apply (L.mem_levelGroup x).mpr
    refine ⟨1, L.K.one_mem, awayPart F G L.V x.val, ?_, one_mul _⟩
    change (ofPlaces F G L.V (atPlaces F G L.V x.val))⁻¹ * x.val ∈ A.Z
    rw [he, map_mul, show x.val = z.val * ofPlaces F G L.V y.val from rfl,
      Subgroup.mem_center_iff.mp (A.central (L.split z.val z.property)) (ofPlaces F G L.V y.val) |>.symm,
      Subgroup.mem_center_iff.mp (A.central z.property) (ofPlaces F G L.V y.val) |>.symm,
      mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact A.Z.mul_mem (A.Z.inv_mem (L.split z.val z.property)) z.property
  have hc : atPlaces F G L.V z.val ∈ localCenter L.V A.Z := L.split z.val z.property
  let c : L.centre := ⟨⟨_,localCenter_le L.V A.Z hc⟩,hc⟩
  refine ⟨(c⁻¹, ⟨x,hx⟩), Subtype.ext ?_⟩
  change (atPlaces F G L.V z.val)⁻¹ * atPlaces F G L.V x.val = y.val
  rw [he, inv_mul_cancel_left]

private theorem quotient_central_mul {B : Type*} [Group B] (Z : Subgroup B) (z : Z) (y : B) :
    leftQuotientMap Z (z.val * y) = leftQuotientMap Z y := by
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  rw [mul_inv_cancel_right]
  exact z.property

theorem corrected_class (p : L.centre × L.levelGroup) :
    p₂ (L.corrected p) = p₂ (L.inside p.2) :=
  quotient_central_mul L.centre p.1 (L.inside p.2)

private theorem outside_kernel (x : L.levelGroup) (hx : L.inside x ∈ L.centre) :
    ∃ k : L.K, x.val * (L.outsideInclusion k)⁻¹ ∈ kernel A.Z := by
  obtain ⟨k,hk,z,hz,he⟩ := (L.mem_levelGroup x.val).mp x.property
  refine ⟨⟨k,hk⟩, ?_⟩
  let a := ofPlaces F G L.V (atPlaces F G L.V x.val.val)
  have h : a⁻¹ * x.val.val = k.val * z.val := congrArg Subtype.val he.symm
  have hz' : z.val ∈ A.Z := hz
  change x.val.val * k.val⁻¹ ∈ A.Z
  rw [inv_mul_eq_iff_eq_mul.mp h, Subgroup.mem_center_iff.mp (A.central hz') k.val,
    ← mul_assoc, mul_inv_cancel_right]
  exact A.Z.mul_mem hx hz'

theorem fibre_eq (x y : L.levelGroup) (h : p₂ (L.inside x) = p₂ (L.inside y)) :
    ∃ k : L.K, p₁ x.val = p₁ (L.outsideInclusion k * y.val) := by
  have hz : L.inside (x * y⁻¹) ∈ L.centre := by
    rw [map_mul, map_inv]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact h.symm)
  obtain ⟨k,hk⟩ := L.outside_kernel (x * y⁻¹) hz
  refine ⟨k, Eq.symm (Quotient.sound ?_)⟩
  apply QuotientGroup.rightRel_apply.mpr
  rw [mul_inv_rev, ← mul_assoc]
  exact hk

theorem levelSet_translate (x : L.levelGroup) :
    rightTranslate (kernel A.Z) x.val ⁻¹' L.levelSet = L.levelSet := by
  ext q
  induction q using Quotient.inductionOn with
  | h y =>
    change p₁ (y * x.val) ∈ L.levelSet ↔ p₁ y ∈ L.levelSet
    rw [L.levelSet_mk, L.levelSet_mk]
    exact L.levelGroup.mul_mem_cancel_right x.property

theorem placeClass_translate (p : L.centre × L.levelGroup) (q : Q) (hq : q ∈ L.levelSet) :
    L.placeClass (rightTranslate (kernel A.Z) p.2.val q) =
      rightTranslate L.centre (L.corrected p) (L.placeClass q) := by
  induction q using Quotient.inductionOn with
  | h y =>
    let x : L.levelGroup := ⟨y, (L.levelSet_mk y).mp hq⟩
    change L.placeClass (p₁ (x * p.2).val) =
      rightTranslate L.centre (L.corrected p) (L.placeClass (p₁ x.val))
    rw [L.placeClass_level, L.placeClass_level, map_mul]
    change p₂ (L.inside x * L.inside p.2) = p₂ (L.inside x * (p.1.val * L.inside p.2))
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (L.centre_le p.1.property),
      mul_assoc, quotient_central_mul]

private theorem compact_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] {f : X → Y} (hs : Function.Surjective f) (ho : IsOpenMap f)
    {T : Set Y} (ht : IsCompact T) : ∃ C : Set X, IsCompact C ∧ T ⊆ f '' C := by
  choose r hr using hs
  choose U hc hu using fun y : Y => exists_compact_mem_nhds (r y)
  have h (y : Y) : f '' U y ∈ 𝓝 y := by
    simpa only [hr y] using ho.image_mem_nhds (hu y)
  obtain ⟨I, _, hI⟩ := ht.elim_nhds_subcover (fun y => f '' U y) (fun y _ => h y)
  exact ⟨⋃ y ∈ I, U y, I.isCompact_biUnion (fun y _ => hc y), by
    simpa only [Set.image_iUnion] using hI⟩

variable [LocallyOfFiniteType G.X.hom] [LocallyCompactSpace L.Domain]
attribute [local instance] secondCountableDomain

theorem compact_level_lift {T : Set (LeftQuotient L.centre)} (ht : IsCompact T) :
    ∃ C : Set L.levelGroup, IsCompact C ∧ T ⊆ (p₂ ∘ L.inside) '' C := by
  have : LocallyCompactSpace L.centre := L.closed_centre.locallyCompactSpace
  have : LocallyCompactSpace L.levelGroup :=
    (L.levelGroup.isClosed_of_isOpen L.isOpen_levelGroup).locallyCompactSpace
  have : SecondCountableTopology L.centre :=
    TopologicalSpace.Subtype.secondCountableTopology (L.centre : Set L.Domain)
  have : SecondCountableTopology L.levelGroup :=
    TopologicalSpace.Subtype.secondCountableTopology (L.levelGroup : Set H)
  have ho : IsOpenMap L.corrected := L.corrected.toMonoidHom.isOpenMap_of_sigmaCompact
    L.corrected_surjective L.corrected.continuous
  have hq := leftQuotient_isOpenQuotientMap L.centre
  obtain ⟨C,hC,hTC⟩ := compact_cover (hq.surjective.comp L.corrected_surjective)
    (hq.isOpenMap.comp ho) ht
  refine ⟨Prod.snd '' C,hC.image continuous_snd,?_⟩
  intro y hy
  obtain ⟨p,hp,rfl⟩ := hTC hy
  exact ⟨p.2, ⟨p,hp,rfl⟩, (L.corrected_class p).symm⟩

theorem compact_level_preimage {T : Set (LeftQuotient L.centre)} (ht : IsCompact T) :
    IsCompact (L.placeClass ⁻¹' T ∩ L.levelSet) := by
  let _ := leftQuotient_t2Space L.centre L.closed_centre
  obtain ⟨C,hC,hTC⟩ := L.compact_level_lift ht
  have : CompactSpace L.K := isCompact_iff_compactSpace.mp L.compact
  let g : L.K × L.levelGroup → Q := fun p => p₁ (L.outsideInclusion p.1 * p.2.val)
  have hi : Continuous L.outsideInclusion :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g := (leftQuotient_isOpenQuotientMap (kernel A.Z)).continuous.comp
    ((hi.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  refine ((isCompact_univ.prod hC).image hg).of_isClosed_subset
    ((ht.isClosed.preimage L.continuous_placeClass).inter L.isClopen_levelSet.isClosed) ?_
  intro q hq
  induction q using Quotient.inductionOn with
  | h a =>
    let x : L.levelGroup := ⟨a, (L.levelSet_mk a).mp hq.2⟩
    have hx : p₂ (L.inside x) ∈ T := (L.placeClass_level x) ▸
      (show L.placeClass (p₁ x.val) ∈ T from hq.1)
    obtain ⟨y,hy,he⟩ := hTC hx
    obtain ⟨k,hk⟩ := L.fibre_eq x y he.symm
    exact ⟨(k,y), ⟨Set.mem_univ _,hy⟩,hk.symm⟩

end Langlands.TraceFormula.Ordinary.CentralDatum.Level
