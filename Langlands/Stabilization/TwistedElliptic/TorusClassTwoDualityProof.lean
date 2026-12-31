import Langlands.Stabilization.TwistedElliptic.TorusClassTwoLifts
import Langlands.Stabilization.TwistedElliptic.IdeleValueMap

/-! # Natural degree-two duality for adelic classes of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Adelic.ClassBounds Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace ClassTwo

attribute [local instance] numberField finiteGroup

variable {F : Type u} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hT : IsTorus T.toGrp)

/-- The common image of the cocharacter maps at all finite splitting levels. -/
def Graph (z : Second T) (f : DualChars T) : Prop :=
  ∃ (L : Level F) (hs : IsSplitTorus (scalarExt T L).toGrp) (x : Inv T L),
    point T L hs x = z ∧ character T L x = f

theorem raise (E L : Level F) (h : E ≤ L) (hs : IsSplitTorus (scalarExt T E).toGrp)
    (x : Inv T E) :
    ∃ (ht : IsSplitTorus (scalarExt T L).toGrp) (y : Inv T L),
      point T L ht y = point T E hs x ∧ character T L y = character T E x := by
  let : Algebra E L := (IntermediateField.inclusion (show E.1 ≤ L.1 from h)).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨isSplitTorus_tower T E L hs, _, point_extend T E L hs x, character_extend T E L hs x⟩

variable {T}

theorem Graph.sub {z w : Second T} {f g : DualChars T} (hz : Graph T z f) (hw : Graph T w g) :
    Graph T (z - w) (f - g) := by
  obtain ⟨E, hs, x, rfl, rfl⟩ := hz
  obtain ⟨M, ht, y, rfl, rfl⟩ := hw
  obtain ⟨hr, x', hx, hf⟩ := raise T E (E ⊔ M) le_sup_left hs x
  obtain ⟨_, y', hy, hg⟩ := raise T M (E ⊔ M) le_sup_right ht y
  exact ⟨_, hr, x' - y', (map_sub _ _ _).trans (congrArg₂ (· - ·) hx hy),
    (map_sub _ _ _).trans (congrArg₂ (· - ·) hf hg)⟩

include hT in
theorem Graph.zero_iff {z : Second T} {f : DualChars T} (h : Graph T z f) :
    z = 0 ↔ f = 0 := by
  obtain ⟨L, hs, x, rfl, rfl⟩ := h
  exact point_zero_iff T hT L hs x

include hT in
theorem Graph.unique {z : Second T} {f g : DualChars T} (hf : Graph T z f) (hg : Graph T z g) :
    f = g :=
  sub_eq_zero.mp (((hf.sub hg).zero_iff hT).mp (sub_self z))

variable (T)

include hT in
theorem total (z : Second T) : ∃ f, Graph T z f := by
  obtain ⟨E, hs, x, rfl⟩ := point_surjective T hT z
  exact ⟨_, E, hs, x, rfl, rfl⟩

def evaluate (hT : IsTorus T.toGrp) : Second T →+ DualChars T :=
  AddMonoidHom.mk' (fun z => (total T hT z).choose) (by
    intro z w
    have h := ((total T hT (z + w)).choose_spec.sub (total T hT w).choose_spec)
    erw [add_sub_cancel_right z w] at h
    exact sub_eq_iff_eq_add.mp (h.unique hT (total T hT z).choose_spec))

theorem evaluate_graph (z : Second T) : Graph T z (evaluate T hT z) :=
  (total T hT z).choose_spec

def duality (hT : IsTorus T.toGrp) : Second T ≃+ DualChars T :=
  AddEquiv.ofBijective (evaluate T hT) (by
    constructor
    · exact (injective_iff_map_eq_zero _).mpr fun z => ((evaluate_graph T hT z).zero_iff hT).mpr
    · intro f
      obtain ⟨L, hs, x, rfl⟩ := character_surjective T hT f
      exact ⟨point T L hs x, (evaluate_graph T hT _).unique hT ⟨L, hs, x, rfl, rfl⟩⟩)

theorem duality_point (L : Level F) (hs : IsSplitTorus (scalarExt T L).toGrp) (x : Inv T L) :
    duality T hT (point T L hs x) = character T L x :=
  (evaluate_graph T hT _).unique hT ⟨L, hs, x, rfl, rfl⟩

variable {T} {S : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (L : Level F) (hs : IsSplitTorus (scalarExt S L).toGrp)
  (ht : IsSplitTorus (scalarExt T L).toGrp)

def push (x : Inv S L) : Inv T L :=
  ⟨x.val ≫ baseMap f L, fun g =>
    (cocharacterLattice.galoisRepresentation_postcompose F L
      (show S ⟶ T from Additive.ofMul f) g x.val).trans
      (congrArg (fun y : Y S L => y ≫ baseMap f L) (x.property g))⟩

omit [NumberField F] in
theorem character_push (x : Inv S L) (χ : rationalCharacters T.toGrp) :
    character T L (push f L x) χ = character S L x (characterRestrict f χ) := by
  have e : characterLattice.baseChange (algebraBaseMap F L) S (characterRestrict f χ) =
      baseMap f L ≫ characterLattice.baseChange (algebraBaseMap F L) T χ :=
    characterLattice.baseChange_precomp (algebraBaseMap F L)
      (show S ⟶ T from Additive.ofMul f) χ
  change value T L _ (x.val ≫ baseMap f L) χ = value S L _ x.val (characterRestrict f χ)
  rw [value_apply, value_apply, e, latticePairing_apply, latticePairing_apply, Category.assoc]

theorem tensor_push (x : Inv S L) (a : C L) :
    classMap f (ev S L hs (a ⊗ₜ[ULift.{u} ℤ] (x.val : D S L))).toMul =
      (ev T L ht (a ⊗ₜ[ULift.{u} ℤ] ((push f L x).val : D T L))).toMul := by
  obtain ⟨b, rfl⟩ : ∃ b : Ideles L,
      (Additive.ofMul (QuotientGroup.mk b : IdeleClassGroup (𝓞 L) L) : C L) = a := by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective
      (Additive.toMul (α := IdeleClassGroup (𝓞 L) L) a)
    exact ⟨b, congrArg Additive.ofMul hb⟩
  unfold ev
  erw [tensorValue_tmul S L hs b x.val, tensorValue_tmul T L ht b (push f L x).val]
  exact classMap_ideleValue f L x.val b

theorem point_push (x : Inv S L) :
    Additive.ofMul ((classTwoMap f).onH0 (point S L hs x).toMul) = point T L ht (push f L x) := by
  change Additive.ofMul ((Complex T).classOf ((classTwoMap f).cycles (cycle S L hs x))) =
    Additive.ofMul ((Complex T).classOf (cycle T L ht (push f L x)))
  apply congrArg (fun z => Additive.ofMul ((Complex T).classOf z))
  apply Subtype.ext
  exact Prod.ext (funext fun p => tensor_push f L hs ht x (coc L (res L p.1, res L p.2)))
    (Subsingleton.elim _ _)

theorem natural (hS : IsTorus S.toGrp) (z : Second S) (χ : rationalCharacters T.toGrp) :
    duality T hT (Additive.ofMul ((classTwoMap f).onH0 z.toMul)) χ =
      duality S hS z (characterRestrict f χ) := by
  obtain ⟨E, hE, x, rfl⟩ := point_surjective S hS z
  obtain ⟨A, hA⟩ := exists_finiteGalois_isSplitTorus T hT
  obtain ⟨hL, y, hy, -⟩ := raise S E (E ⊔ A) le_sup_left hE x
  rw [← hy, point_push f _ hL (hA _ le_sup_right), duality_point, duality_point, character_push]

end ClassTwo

theorem torusClassTwoDuality : TorusClassTwoDualityStatement.{u} := by
  intro F _ _
  exact ⟨ClassTwo.duality, fun S T hS hT f z χ =>
    ClassTwo.natural hT f hS (Additive.ofMul z) χ⟩

end Langlands.Stabilization.TwistedElliptic
