import Langlands.Stabilization.TwistedElliptic.SpecialTransport
import Langlands.Global.AdelicFiniteSetSplit

/-! # Finite products in adelic subgroups defined place by place -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

/-- Membership in an adelic subgroup is tested on the given local subgroups. -/
def IsPlacewise (S : Subgroup (AdelicGroupPoints F H))
    (T : ∀ p : Place F, Subgroup (PlaceGroupPoints F H p)) : Prop :=
  ∀ g, g ∈ S ↔ ∀ p, atPlace F H p g ∈ T p

theorem mem_atOnly (S : Subgroup (AdelicGroupPoints F H)) (p : Place F)
    (g : AdelicGroupPoints F H) :
    g ∈ atOnly S p ↔ g ∈ S ∧ ∀ q, q ≠ p → atPlace F H q g = 1 := by
  simp only [atOnly, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker]
  rfl

namespace IsPlacewise

variable [IsAffine H.X.left] {S : Subgroup (AdelicGroupPoints F H)}
  {T : ∀ p : Place F, Subgroup (PlaceGroupPoints F H p)} (h : IsPlacewise S T)

include h in
theorem ofPlace_mem (p : Place F) (x : T p) : ofPlace F H p x ∈ atOnly S p := by
  refine (mem_atOnly _ _ _).mpr ⟨(h _).mpr ?_, fun q hq => atPlace_ofPlace_of_ne F H p q hq _⟩
  intro q
  by_cases hq : q = p
  · subst q
    rw [atPlace_ofPlace_same]
    exact x.property
  · rw [atPlace_ofPlace_of_ne F H p q hq]
    exact (T q).one_mem

/-- One-place insertion identifies the local subgroup with the subgroup
of elements supported at that place. -/
def atOnlyEquiv (h : IsPlacewise S T) (p : Place F) : T p ≃ₜ* atOnly S p where
  toFun x := ⟨ofPlace F H p x, h.ofPlace_mem p x⟩
  invFun g := ⟨atPlace F H p g, (h _).mp g.property.1 p⟩
  left_inv x := Subtype.ext (atPlace_ofPlace_same F H p _)
  right_inv g := by
    apply Subtype.ext
    change ofPlace F H p (atPlace F H p g) = g.val
    obtain ⟨x, hx⟩ := (mem_range_ofPlace_iff F H p _).mpr ((mem_atOnly _ _ _).mp g.property).2
    rw [← hx, atPlace_ofPlace_same]
  map_mul' x y := Subtype.ext (map_mul (ofPlace F H p) x.val y.val)
  continuous_toFun := ((continuous_ofPlace F H p).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((atPlace F H p).continuous.comp continuous_subtype_val).subtype_mk _

theorem atOnlyEquiv_apply (h : IsPlacewise S T) (p : Place F) (x : T p) :
    (h.atOnlyEquiv p x).val = ofPlace F H p x := rfl

theorem atOnlyEquiv_symm_apply (h : IsPlacewise S T) (p : Place F) (g : atOnly S p) :
    ((h.atOnlyEquiv p).symm g).val = atPlace F H p g := rfl

end IsPlacewise

theorem mem_outside (S : Subgroup (AdelicGroupPoints F H)) (s : Finset (Place F))
    (g : AdelicGroupPoints F H) :
    g ∈ outside S s ↔ g ∈ S ∧ ∀ q ∈ s, atPlace F H q g = 1 := by
  simp only [outside, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker]
  rfl

namespace IsPlacewise

variable [IsAffine H.X.left] {S : Subgroup (AdelicGroupPoints F H)}
  {T : ∀ p : Place F, Subgroup (PlaceGroupPoints F H p)} (h : IsPlacewise S T)
  (s : Finset (Place F))

private def pack (x : (∀ p : s, atOnly S p.val) × outside S s) :
    (∀ p : s, PlaceGroupPoints F H p) × awayKernel F H s :=
  (fun p => atPlace F H p (x.1 p).val, ⟨x.2.val, ((mem_outside _ _ _).mp x.2.property).2⟩)

private theorem pack_injective :
    Function.Injective (pack (S := S) s) := by
  intro a b hab
  apply Prod.ext
  · funext i
    apply Subtype.ext
    apply ext_atPlace F H
    intro p
    by_cases hp : p = i.val
    · subst p
      exact congrArg (fun x => x.1 i) hab
    · rw [((mem_atOnly _ _ _).mp (a.1 i).property).2 p hp,
        ((mem_atOnly _ _ _).mp (b.1 i).property).2 p hp]
  · exact Subtype.ext (congrArg (fun x => x.2.val) hab)

include h in
private theorem pack_mem (x : (∀ p : s, atOnly S p.val) × outside S s) :
    finiteSetDecomposition F H s (pack s x) ∈ S := by
  apply (h _).mpr
  intro p
  by_cases hp : p ∈ s
  · rw [atPlace_finiteSetDecomposition_of_mem F H s _ hp]
    exact (h _).mp (x.1 ⟨p,hp⟩).property.1 p
  · rw [atPlace_finiteSetDecomposition_of_not_mem F H s _ hp]
    exact (h _).mp x.2.property.1 p

include h in
private theorem outside_mem (g : S) :
    ((finiteSetDecomposition F H s).symm g.val).2.val ∈ outside S s := by
  let a := (finiteSetDecomposition F H s).symm g.val
  refine (mem_outside _ _ _).mpr ⟨(h _).mpr ?_, a.2.property⟩
  intro p
  by_cases hp : p ∈ s
  · rw [a.2.property p hp]
    exact (T p).one_mem
  · rw [atPlace_finiteSetDecomposition_symm_snd_of_not_mem F H s _ hp]
    exact (h _).mp g.property p

private def unpack (h : IsPlacewise S T) (g : S) :
    (∀ p : s, atOnly S p.val) × outside S s :=
  (fun p => h.atOnlyEquiv p ⟨atPlace F H p g.val, (h _).mp g.property p⟩,
    ⟨_, h.outside_mem s g⟩)

private theorem pack_unpack (h : IsPlacewise S T) (g : S) :
    pack s (h.unpack s g) = (finiteSetDecomposition F H s).symm g.val := by
  refine Prod.ext ?_ rfl
  funext i
  exact atPlace_ofPlace_same F H _ _

/-- Multiplication identifies the finite product of one-place subgroups and
the outside subgroup with the entire adelic subgroup. -/
def split (h : IsPlacewise S T) :
    ((∀ p : s, atOnly S p.val) × outside S s) ≃ₜ* S where
  toFun x := ⟨_, h.pack_mem s x⟩
  invFun := h.unpack s
  left_inv x := by
    apply pack_injective
    rw [pack_unpack]
    exact MulEquiv.symm_apply_apply (finiteSetDecomposition F H s).toMulEquiv _
  right_inv g := by
    apply Subtype.ext
    change finiteSetDecomposition F H s (pack s (h.unpack s g)) = g.val
    rw [pack_unpack]
    exact MulEquiv.apply_symm_apply (finiteSetDecomposition F H s).toMulEquiv _
  map_mul' x y := by
    apply Subtype.ext
    have he : pack s (x * y) = pack s x * pack s y :=
      Prod.ext (funext fun i => map_mul (atPlace F H i) _ _) rfl
    exact (congrArg (finiteSetDecomposition F H s) he).trans (map_mul _ _ _)
  continuous_toFun := by
    have hc : Continuous (pack (S := S) s) := by
      unfold pack
      fun_prop
    exact ((finiteSetDecomposition F H s).continuous.comp hc).subtype_mk _
  continuous_invFun := by
    unfold unpack
    fun_prop

theorem split_apply (h : IsPlacewise S T) (x : (∀ p : s, atOnly S p.val) × outside S s) :
    (h.split s x).val =
      finiteSetInsertion F H s (fun p => atPlace F H p (x.1 p).val) * x.2.val := rfl

omit [IsAffine H.X.left] in
private theorem atPlace_prod_of_not_mem (p : Place F) (f : Place F → AdelicGroupPoints F H)
    (l : List (Place F)) (hf : ∀ q ∈ l, f q ∈ atOnly S q) (hp : p ∉ l) :
    atPlace F H p (l.map f).prod = 1 := by
  rw [map_list_prod]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  exact ((mem_atOnly _ _ _).mp (hf q hq)).2 p (fun e => hp (e.symm ▸ hq))

omit [IsAffine H.X.left] in
private theorem atPlace_prod_of_mem (p : Place F) (f : Place F → AdelicGroupPoints F H)
    (l : List (Place F)) (hf : ∀ q ∈ l, f q ∈ atOnly S q) (hl : l.Nodup) (hp : p ∈ l) :
    atPlace F H p (l.map f).prod = atPlace F H p (f p) := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.nodup_cons.mp hl
    have hf' : ∀ i ∈ l, f i ∈ atOnly S i := fun i hi => hf i (List.mem_cons_of_mem _ hi)
    rw [List.map_cons, List.prod_cons, map_mul]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [atPlace_prod_of_not_mem _ _ _ hf' hq, mul_one]
    · have hpq : p ≠ q := fun e => hq (e ▸ hp)
      rw [((mem_atOnly _ _ _).mp (hf q List.mem_cons_self)).2 p hpq, one_mul, ih hf' hl hp]

theorem split_eq_prod (h : IsPlacewise S T) (x : (∀ p : s, atOnly S p.val) × outside S s)
    (f : Place F → AdelicGroupPoints F H) (hf : ∀ p : s, f p = (x.1 p).val) :
    (h.split s x).val = x.2.val * (s.toList.map f).prod := by
  have hm : ∀ p ∈ s.toList, f p ∈ atOnly S p := by
    intro p hp
    let i : s := ⟨p, Finset.mem_toList.mp hp⟩
    rw [show f p = (x.1 i).val from hf i]
    exact (x.1 i).property
  apply ext_atPlace F H
  intro p
  rw [split_apply, map_mul, map_mul]
  by_cases hp : p ∈ s
  · rw [atPlace_finiteSetInsertion_of_mem F H s _ hp,
      atPlace_prod_of_mem _ _ _ hm s.nodup_toList (Finset.mem_toList.mpr hp),
      ((mem_outside _ _ _).mp x.2.property).2 p hp, one_mul, mul_one, ← hf ⟨p,hp⟩]
  · rw [atPlace_finiteSetInsertion_of_not_mem F H s _ hp,
      atPlace_prod_of_not_mem _ _ _ hm (fun h => hp (Finset.mem_toList.mp h)), one_mul, mul_one]

/-- The preimage of a box in the adelic subgroup is the image of a
rectangle under the finite product decomposition. -/
theorem preimage_box (h : IsPlacewise S T) (C : Set (outside S s))
    (U : Place F → ℝ → Set (AdelicGroupPoints F H)) (r : ℝ)
    (hU : ∀ p ∈ s, U p r ⊆ atOnly S p) :
    (Subtype.val : S → AdelicGroupPoints F H) ⁻¹' box s (Subtype.val '' C) U r =
      h.split s '' ((Set.univ.pi fun p : s =>
        (Subtype.val : atOnly S p → AdelicGroupPoints F H) ⁻¹' U p r) ×ˢ C) := by
  classical
  ext g
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, f, hf, hg⟩
    let x : ∀ p : s, atOnly S p.val := fun p => ⟨f p, hU p p.property (hf p p.property)⟩
    refine ⟨(x,b), ⟨fun p _ => hf p p.property, hb⟩, Subtype.ext ?_⟩
    exact (h.split_eq_prod s (x,b) f (fun _ => rfl)).trans hg.symm
  · rintro ⟨⟨x,b⟩, ⟨hx,hb⟩, rfl⟩
    let f (p : Place F) := if hp : p ∈ s then (x ⟨p,hp⟩).val else 1
    have hf (p : s) : f p = (x p).val := dite_eq_left p.property
    refine ⟨b.val, ⟨b,hb,rfl⟩, f, ?_, h.split_eq_prod s (x,b) f hf⟩
    intro p hp
    rw [show f p = (x ⟨p,hp⟩).val from hf ⟨p,hp⟩]
    exact hx ⟨p,hp⟩ (Set.mem_univ _)

end IsPlacewise

end TraceDensity
end Langlands.Stabilization.TwistedElliptic
