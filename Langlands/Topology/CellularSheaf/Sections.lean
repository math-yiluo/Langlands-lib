import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Data.Set.Finite.Lattice

/-! # Degree-zero cellular sheaves and descent along a carrier -/

noncomputable section

open CategoryTheory

universe u v w t r

namespace Langlands.Topology.CellularSheaf

variable {P : Type u} {Q : Type v} {R : Type w} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- An order map with finite nonempty connected fibres and coface lifting.
Connectivity says a predicate constant along comparable pairs is constant on the fibre. -/
structure IsCarrier (c : Q →o P) : Prop where
  surj : Function.Surjective c
  finite : ∀ p, (c ⁻¹' {p}).Finite
  lift : ∀ x p, c x ≤ p → ∃ y, x ≤ y ∧ c y = p
  connected : ∀ (p : P) (A : Q → Prop),
    (∀ x y, c x = p → c y = p → x ≤ y → (A x ↔ A y)) →
    ∀ x y, c x = p → c y = p → (A x ↔ A y)

variable {c : Q →o P} {d : R →o Q}

theorem IsCarrier.orderIso (e : Q ≃o P) : IsCarrier (e : Q →o P) where
  surj := e.surjective
  finite p := (Set.finite_singleton p).preimage e.injective.injOn
  lift _ p h := ⟨e.symm p, e.le_symm_apply.mpr h, e.apply_symm_apply p⟩
  connected _ _ _ _ _ hx hy := iff_of_eq (congrArg _ (e.injective (hx.trans hy.symm)))

theorem IsCarrier.comp (hc : IsCarrier c) (hd : IsCarrier d) : IsCarrier (c.comp d) where
  surj := hc.surj.comp hd.surj
  finite p := (hc.finite p).preimage' (f := d) fun q _ => hd.finite q
  lift x p h := by
    obtain ⟨q, hq, he⟩ := hc.lift (d x) p h
    obtain ⟨y, hy, hdy⟩ := hd.lift x q hq
    exact ⟨y, hy, (congrArg c hdy).trans he⟩
  connected p A step x y hx hy := by
    let B (q : Q) := ∃ z, d z = q ∧ A z
    have fibre (q : Q) (hq : c q = p) (z : R) (hz : d z = q) : A z ↔ B q := by
      refine ⟨fun ha => ⟨z, hz, ha⟩, ?_⟩
      rintro ⟨t, ht, ha⟩
      exact (hd.connected q A (fun a b ha hb => step a b ((congrArg c ha).trans hq)
        ((congrArg c hb).trans hq)) t z ht hz).mp ha
    refine (fibre (d x) hx x rfl).trans ((hc.connected p B ?_ (d x) (d y) hx hy).trans
      (fibre (d y) hy y rfl).symm)
    intro a b ha hb hab
    obtain ⟨s, hs⟩ := hd.surj a
    obtain ⟨t, hst, ht⟩ := hd.lift s b (hs.le.trans hab)
    exact (fibre a ha s hs).symm.trans ((step s t ((congrArg c hs).trans ha)
      ((congrArg c ht).trans hb) hst).trans (fibre b hb t ht))

/-- Dependent data constant along comparable pairs over one face descend
at the level of values once every fibre is inhabited. -/
theorem IsCarrier.descend (hc : IsCarrier c) {D : P → Type t} (s : ∀ x, D (c x))
    (step : ∀ x y, x ≤ y → c x = c y → HEq (s x) (s y)) :
    ∃ f : ∀ p, D p, ∀ x, f (c x) = s x := by
  have same (x y : Q) (h : c x = c y) : HEq (s x) (s y) := by
    refine (hc.connected (c x) (fun z => HEq (s x) (s z)) ?_ x y rfl h.symm).mp HEq.rfl
    intro i j hi hj hij
    have e := step i j hij (hi.trans hj.symm)
    exact ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
  have value (p : P) : ∃ v : D p, ∀ x, c x = p → HEq v (s x) := by
    obtain ⟨y, rfl⟩ := hc.surj p
    exact ⟨s y, fun x h => same y x h.symm⟩
  exact ⟨fun p => (value p).choose, fun x => eq_of_heq ((value (c x)).choose_spec x rfl)⟩

variable {k : Type r} [Field k]

/-- A covariant diagram of vector spaces on the face poset. -/
abbrev Sheaf (k : Type r) [Field k] (P : Type u) [PartialOrder P] := P ⥤ ModuleCat.{t} k

/-- Sections are compatible families, with pointwise linear operations. -/
abbrev Sections (F : Sheaf k P) := ↥(ModuleCat.sectionsSubmodule F)

/-- The cells with nonzero value. -/
def supp {F : Sheaf k P} (s : Sections F) : Set P := {p | s.val p ≠ 0}

/-- The finite support condition on sections. -/
def compact (F : Sheaf k P) : Submodule k (Sections F) where
  carrier := {s | (supp s).Finite}
  zero_mem' := Set.finite_empty.subset fun p h => (h rfl).elim
  add_mem' := by
    intro s t hs ht
    refine (Set.Finite.union hs ht).subset ?_
    intro p hp
    by_contra h
    have h₁ : s.val p = 0 := by_contra fun hn => h (.inl hn)
    have h₂ : t.val p = 0 := by_contra fun hn => h (.inr hn)
    apply hp
    change s.val p + t.val p = 0
    rw [h₁, h₂, zero_add]
  smul_mem' := by
    intro a s hs
    refine Set.Finite.subset hs ?_
    intro p hp h
    apply hp
    change a • s.val p = 0
    rw [h, smul_zero]

variable {F G : P ⥤ ModuleCat.{t} k}

theorem compatible (s : Sections F) {p q : P} (h : p ≤ q) :
    F.map (homOfLE h) (s.val p) = s.val q := s.property (homOfLE h)

/-- Pullback by precomposition. -/
abbrev pull (c : Q →o P) (F : Sheaf k P) : Sheaf k Q := c.toFunctor ⋙ F

/-- Pullback of a section evaluates at the carrier. -/
def pullSections (c : Q →o P) (F : Sheaf k P) : Sections F →ₗ[k] Sections (pull c F) where
  toFun s := ⟨fun x => s.val (c x), fun {_ _} f => s.property (c.toFunctor.map f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supp_pull (c : Q →o P) (s : Sections F) :
    supp (pullSections c F s) = c ⁻¹' supp s := rfl

/-- Linear map on sections of a sheaf morphism. -/
def mapSections (α : F ⟶ G) : Sections F →ₗ[k] Sections G where
  toFun s := ⟨fun p => α.app p (s.val p), by
    intro i j f
    change G.map f (α.app i (s.val i)) = α.app j (s.val j)
    rw [← ModuleCat.comp_apply, ← α.naturality f, ModuleCat.comp_apply]
    exact congrArg (fun z => α.app j z) (s.property f)⟩
  map_add' s t := Subtype.ext (funext fun i => map_add (α.app i).hom (s.val i) (t.val i))
  map_smul' a s := Subtype.ext (funext fun i => map_smul (α.app i).hom a (s.val i))

/-- A morphism can only shrink support. -/
theorem supp_map_subset (α : F ⟶ G) (s : Sections F) : supp (mapSections α s) ⊆ supp s := by
  intro i hi h
  apply hi
  change α.app i (s.val i) = 0
  rw [h, map_zero]

/-- Map on finitely supported sections. -/
def mapCompact (α : F ⟶ G) : compact F →ₗ[k] compact G :=
  (mapSections α).restrict (fun s hs => Set.Finite.subset hs (supp_map_subset α s))

theorem mapSections_apply (α : F ⟶ G) (s : Sections F) (p : P) :
    (mapSections α s).val p = α.app p (s.val p) := rfl

theorem mapCompact_apply (α : F ⟶ G) (s : compact F) (p : P) :
    (mapCompact α s).val.val p = α.app p (s.val.val p) := rfl

private theorem heq_of_map {i j : P} (h : i ≤ j) (e : i = j)
    (a : F.obj i) (b : F.obj j) (hab : F.map (homOfLE h) a = b) : HEq a b := by
  subst j
  change F.map (𝟙 i) a = b at hab
  rw [F.map_id, ModuleCat.id_apply] at hab
  exact heq_of_eq hab

theorem IsCarrier.bijective (hc : IsCarrier c) (F : Sheaf k P) :
    Function.Bijective (pullSections c F) := by
  constructor
  · intro s t h
    apply Subtype.ext
    funext p
    obtain ⟨x, rfl⟩ := hc.surj p
    exact congrArg (fun z : Sections (pull c F) => z.val x) h
  · intro s
    obtain ⟨f, hf⟩ := hc.descend (D := fun p => F.obj p) s.val
      (fun x y h e => heq_of_map (F := F) (c.monotone h) e _ _ (compatible s h))
    refine ⟨⟨f, ?_⟩, Subtype.ext (funext hf)⟩
    intro i j g
    obtain ⟨x, rfl⟩ := hc.surj i
    obtain ⟨y, hxy, rfl⟩ := hc.lift x j g.le
    change F.map g (f (c x)) = f (c y)
    rw [hf x, hf y]
    exact compatible s hxy

/-- Invariance of global sections. -/
def IsCarrier.sectionsEquiv (hc : IsCarrier c) (F : Sheaf k P) :
    Sections F ≃ₗ[k] Sections (pull c F) := LinearEquiv.ofBijective _ (hc.bijective F)

theorem IsCarrier.sections_apply (hc : IsCarrier c) (s : Sections F) (x : Q) :
    (hc.sectionsEquiv F s).val x = s.val (c x) := rfl

theorem IsCarrier.sections_symm_apply (hc : IsCarrier c) (s : Sections (pull c F)) (x : Q) :
    ((hc.sectionsEquiv F).symm s).val (c x) = s.val x :=
  congrArg (fun t : Sections (pull c F) => t.val x) ((hc.sectionsEquiv F).apply_symm_apply s)

theorem IsCarrier.mem_compact_iff (hc : IsCarrier c) (s : Sections F) :
    hc.sectionsEquiv F s ∈ compact (pull c F) ↔ s ∈ compact F := by
  change (c ⁻¹' supp s).Finite ↔ (supp s).Finite
  constructor
  · intro h
    rw [← Set.image_preimage_eq (supp s) hc.surj]
    exact h.image c
  · exact fun h => h.preimage' fun p _ => hc.finite p

/-- The same equivalence restricted to finite supports. -/
def IsCarrier.compactEquiv (hc : IsCarrier c) (F : Sheaf k P) :
    compact F ≃ₗ[k] compact (pull c F) where
  toFun s := ⟨hc.sectionsEquiv F s.val, (hc.mem_compact_iff _).mpr s.property⟩
  invFun s := ⟨(hc.sectionsEquiv F).symm s.val, (hc.mem_compact_iff _).mp (by
    rw [LinearEquiv.apply_symm_apply]
    exact s.property)⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem IsCarrier.compact_apply (hc : IsCarrier c) (s : compact F) (x : Q) :
    (hc.compactEquiv F s).val.val x = s.val.val (c x) := rfl

theorem IsCarrier.compact_symm_apply (hc : IsCarrier c) (s : compact (pull c F)) (x : Q) :
    ((hc.compactEquiv F).symm s).val.val (c x) = s.val.val x := hc.sections_symm_apply s.val x

/-- Pullback on morphisms is whiskering on the left. -/
def pullHom (c : Q →o P) (F G : P ⥤ ModuleCat.{t} k) :
    (F ⟶ G) →ₗ[k] (pull c F ⟶ pull c G) where
  toFun α := Functor.whiskerLeft c.toFunctor α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem heq_of_square {i j : P} (h : i ≤ j) (e : i = j)
    (a : F.obj i ⟶ G.obj i) (b : F.obj j ⟶ G.obj j)
    (hab : F.map (homOfLE h) ≫ b = a ≫ G.map (homOfLE h)) : HEq a b := by
  subst j
  change F.map (𝟙 i) ≫ b = a ≫ G.map (𝟙 i) at hab
  rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at hab
  exact heq_of_eq hab.symm

theorem IsCarrier.bijective_hom (hc : IsCarrier c) (F G : P ⥤ ModuleCat.{t} k) :
    Function.Bijective (pullHom c F G) := by
  constructor
  · intro a b h
    apply NatTrans.ext
    funext p
    obtain ⟨x, rfl⟩ := hc.surj p
    exact congrArg (fun z : pull c F ⟶ pull c G => z.app x) h
  · intro a
    obtain ⟨f, hf⟩ := hc.descend (D := fun p => F.obj p ⟶ G.obj p) a.app
      (fun x y h e => heq_of_square (F := F) (G := G) (c.monotone h) e _ _
        (a.naturality (homOfLE h)))
    refine ⟨⟨f, ?_⟩, NatTrans.ext (funext hf)⟩
    intro i j g
    obtain ⟨x, rfl⟩ := hc.surj i
    obtain ⟨y, hxy, rfl⟩ := hc.lift x j g.le
    rw [hf x, hf y]
    exact a.naturality (homOfLE hxy)

/-- Full faithfulness of pullback, as a linear equivalence on morphisms. -/
def IsCarrier.homEquiv (hc : IsCarrier c) (F G : P ⥤ ModuleCat.{t} k) :
    (F ⟶ G) ≃ₗ[k] (pull c F ⟶ pull c G) :=
  LinearEquiv.ofBijective _ (hc.bijective_hom F G)

theorem IsCarrier.hom_apply (hc : IsCarrier c) (α : F ⟶ G) (x : Q) :
    (hc.homEquiv F G α).app x = α.app (c x) := rfl

theorem IsCarrier.hom_symm_apply (hc : IsCarrier c) (α : pull c F ⟶ pull c G) (x : Q) :
    ((hc.homEquiv F G).symm α).app (c x) = α.app x :=
  congrArg (fun t : pull c F ⟶ pull c G => t.app x) ((hc.homEquiv F G).apply_symm_apply α)

theorem IsCarrier.sections_natural (hc : IsCarrier c) (α : F ⟶ G) (s : Sections F) :
    hc.sectionsEquiv G (mapSections α s) =
      mapSections (hc.homEquiv F G α) (hc.sectionsEquiv F s) := rfl

theorem IsCarrier.compact_natural (hc : IsCarrier c) (α : F ⟶ G) (s : compact F) :
    hc.compactEquiv G (mapCompact α s) =
      mapCompact (hc.homEquiv F G α) (hc.compactEquiv F s) := rfl

theorem IsCarrier.sections_comp (hc : IsCarrier c) (hd : IsCarrier d) (s : Sections F) :
    (hc.comp hd).sectionsEquiv F s = hd.sectionsEquiv (pull c F) (hc.sectionsEquiv F s) := rfl

theorem IsCarrier.compact_comp (hc : IsCarrier c) (hd : IsCarrier d) (s : compact F) :
    (hc.comp hd).compactEquiv F s = hd.compactEquiv (pull c F) (hc.compactEquiv F s) := rfl

theorem IsCarrier.hom_comp (hc : IsCarrier c) (hd : IsCarrier d) (α : F ⟶ G) :
    (hc.comp hd).homEquiv F G α = hd.homEquiv (pull c F) (pull c G) (hc.homEquiv F G α) := rfl

end Langlands.Topology.CellularSheaf
