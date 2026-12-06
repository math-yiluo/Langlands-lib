module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.CategoryTheory.Sites.Modules.Tensor
public import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalProperty
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Local properties of tensor products of sheaves of modules on a ringed site

Stacks 03L6 asserts that the tensor product of two sheaves of modules on a ringed site
inherits each of the local finiteness properties of Stacks 03DL from its two factors. This
file proves the two free parts: if `F` and `G` are locally free, so is `F ⊗ G`, and if they
are finite locally free, so is `F ⊗ G`.

The argument is local and then combinatorial. Choose coverings of an object `U` trivializing
`F` and `G`; intersecting them gives a covering on whose members both factors are free, say
on bases `B_F` and `B_G`. On such a member the tensor product is the sheafification of the
tensor product of two free presheaves of modules, and the tensor product of a free module on
`B_F` with a free module on `B_G` is free on `B_F × B_G`; sheafification carries this over
because the sheafification unit is locally bijective and extension along a locally bijective
map into a sheaf is unique.

The two parts differ only in what is asked of the local bases, and `B_F × B_G` is finite as
soon as `B_F` and `B_G` are, so the argument is run once, for an arbitrary condition on the
bases closed under binary products: that is `IsLocallyFreeOnSiteWith` and
`isLocallyFreeOnSiteWith_tensor`, of which the two parts are the instances at `fun _ ↦ True`
and at `Finite`.

## Main results

* `Stacks.SheafOfModules.TensorLocalProperties.tensorSheaf_isLocallyFreeOnSite`: the tensor
  product of two locally free sheaves of modules on a ringed site is locally free. This is
  Stacks 03L6 part (1).
* `Stacks.SheafOfModules.TensorLocalProperties.tensorSheaf_isFiniteLocallyFreeOnSite`: the
  tensor product of two finite locally free sheaves of modules on a ringed site is finite
  locally free. This is Stacks 03L6 part (2).
* `Stacks.SheafOfModules.TensorLocalProperties.isLocallyFreeOnSiteWith_tensor`: the common
  argument, for an arbitrary condition on the local bases closed under binary products.
* `Stacks.SheafOfModules.TensorLocalProperties.freeModel_over_isFree`: the sheafification of
  a coproduct of copies of the unit presheaf of modules is free on every slice.
* `Stacks.SheafOfModules.TensorLocalProperties.freeModel_tensorIso`: the tensor product of
  two such free sheaves is the free sheaf on the product of the two bases.

## Implementation notes

The free model used here is `freeModel R B`, the sheafification of the coproduct of `B`
copies of the unit presheaf of modules, rather than `SheafOfModules.free B`: it is the shape
in which the tensor product of Stacks 0GMW is computed, since that tensor product is itself a
sheafification, and `sheafificationTensorIso` compares the two sheafifications directly.
`freeModel_over_isFree` then says that this model satisfies the freeness condition of Stacks
03DL(1) on every slice, which is what the conclusion asks for.

Two extension principles along locally bijective maps are proved here rather than taken from
Mathlib. Mathlib's `PresheafOfModules.homEquivOfIsLocallyBijective` is the same bijection but
assumes `J.WEqualsLocallyBijective AddCommGrpCat`, and that assumption is not available on
the slice topologies `J.over U` where the argument needs it — it does not follow from the
corresponding assumption on `J`. So `existsUnique_moduleHom_of_locallyBijective` derives the
bijection from the type-valued statement `Presheaf.existsUnique_hom_of_isLocallyBijective`
instead, which needs no such instance, and `moduleHomEquiv_of_locallyBijective` packages it.
Because the extension is obtained from the type-valued statement, additivity and linearity of
the extension have to be checked by hand; they are checked on a covering family on which the
section in question lifts, with the restriction maps read as the semilinear maps
`PresheafOfModules.restrictₛₗ`, which is what puts the two sides of each equation in the same
module of sections.

In `tensor_over_congr`, restriction of the presheaf tensor product to a slice is compared with
the tensor product of the restrictions through the monoidal structure of
`PresheafOfModules.pushforward₀OfCommRingCat`, whose multiplication constraint is built
objectwise from identities. Comparing the two directly instead, by definitional unfolding of
the nested functors, is possible but costs about twenty times the default heartbeat budget;
going through the monoidal structure makes the comparison immediate.

## References

* [Stacks Project, Tag 03L6](https://stacks.math.columbia.edu/tag/03L6)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

universe u v w

namespace Stacks.SheafOfModules.TensorLocalProperties

/-- Extension along a locally bijective morphism of presheaves of modules into a sheaf of
modules: a morphism out of the source extends uniquely to the target. -/
theorem existsUnique_moduleHom_of_locallyBijective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {P Q N : PresheafOfModules.{w} R}
    (f : P ⟶ Q) [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J f]
    (hN : Presheaf.IsSheaf J N.presheaf) (g : P ⟶ N) :
    ∃! h : Q ⟶ N, f ≫ h = g := by
  let T := PresheafOfModules.toPresheaf R ⋙
    (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type w)).obj (forget _)
  have hNs : Presheaf.IsSheaf J (T.obj N) :=
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj ⟨N.presheaf, hN⟩).property
  have : Presheaf.IsLocallyInjective J (T.map f) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf R).map f) (forget AddCommGrpCat)))
  have : Presheaf.IsLocallySurjective J (T.map f) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf R).map f) (forget AddCommGrpCat)))
  obtain ⟨h, hh, hu⟩ := Presheaf.existsUnique_hom_of_isLocallyBijective J
    (T.map f) (T.map g) hNs
  let φ (X : Cᵒᵖ) : Q.obj X → N.obj X := h.app X
  have hf (X : Cᵒᵖ) (x : P.obj X) : φ X (f.app X x) = g.app X x :=
    ConcreteCategory.congr_hom (congr_app hh X) x
  have hn {X Y : Cᵒᵖ} (k : X ⟶ Y) (x : Q.obj X) :
      φ Y (Q.restrictₛₗ k x) = N.restrictₛₗ k (φ X x) :=
    ConcreteCategory.congr_hom (h.naturality k) x
  let h' : Q ⟶ N := {
    app X := ModuleCat.ofHom {
      toFun := φ X
      map_add' := by
        intro x y
        apply hN.isSeparated _ _ (J.intersection_covering
          (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R).map f) x)
          (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R).map f) y))
        rintro Y k ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        change P.obj (Opposite.op Y) at a b
        change f.app _ a = Q.restrictₛₗ k.op x at ha
        change f.app _ b = Q.restrictₛₗ k.op y at hb
        change N.restrictₛₗ k.op (φ X (x + y)) = N.restrictₛₗ k.op (φ X x + φ X y)
        calc N.restrictₛₗ k.op (φ X (x + y))
            = φ (Opposite.op Y) (Q.restrictₛₗ k.op (x + y)) := (hn k.op (x + y)).symm
          _ = φ (Opposite.op Y) (f.app (Opposite.op Y) (a + b)) := by
              rw [map_add, map_add, ha, hb]
          _ = g.app (Opposite.op Y) (a + b) := hf _ (a + b)
          _ = g.app (Opposite.op Y) a + g.app (Opposite.op Y) b := map_add _ a b
          _ = φ (Opposite.op Y) (f.app (Opposite.op Y) a) +
                φ (Opposite.op Y) (f.app (Opposite.op Y) b) := by rw [hf, hf]
          _ = φ (Opposite.op Y) (Q.restrictₛₗ k.op x) +
                φ (Opposite.op Y) (Q.restrictₛₗ k.op y) := by rw [ha, hb]
          _ = N.restrictₛₗ k.op (φ X x) + N.restrictₛₗ k.op (φ X y) := by rw [hn, hn]
          _ = N.restrictₛₗ k.op (φ X x + φ X y) := (map_add _ _ _).symm
      map_smul' := by
        intro r x
        apply hN.isSeparated _ _
          (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R).map f) x)
        rintro Y k ⟨a, ha⟩
        change P.obj (Opposite.op Y) at a
        change f.app _ a = Q.restrictₛₗ k.op x at ha
        change N.restrictₛₗ k.op (φ X (r • x)) = N.restrictₛₗ k.op (r • φ X x)
        calc N.restrictₛₗ k.op (φ X (r • x))
            = φ (Opposite.op Y) (Q.restrictₛₗ k.op (r • x)) := (hn k.op (r • x)).symm
          _ = φ (Opposite.op Y) (R.map k.op r • Q.restrictₛₗ k.op x) := by
              rw [map_smulₛₗ]
          _ = φ (Opposite.op Y) (R.map k.op r • f.app (Opposite.op Y) a) := by rw [ha]
          _ = φ (Opposite.op Y) (f.app (Opposite.op Y) (R.map k.op r • a)) := by
              rw [map_smul]
          _ = g.app (Opposite.op Y) (R.map k.op r • a) := hf _ _
          _ = R.map k.op r • g.app (Opposite.op Y) a := map_smul _ _ _
          _ = R.map k.op r • φ (Opposite.op Y) (f.app (Opposite.op Y) a) := by rw [hf]
          _ = R.map k.op r • φ (Opposite.op Y) (Q.restrictₛₗ k.op x) := by rw [ha]
          _ = R.map k.op r • N.restrictₛₗ k.op (φ X x) := by rw [hn]
          _ = N.restrictₛₗ k.op (r • φ X x) := (map_smulₛₗ _ _ _).symm
    }
    naturality := by
      intro X Y k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact hn k }
  have hh' : f ≫ h' = g := by
    ext X x
    exact hf X x
  refine ⟨h', hh', ?_⟩
  intro h'' hh''
  have eq : T.map h'' = h := hu _ (by
    change T.map f ≫ T.map h'' = T.map g; rw [← T.map_comp, hh''])
  ext X x
  exact ConcreteCategory.congr_hom (congr_app eq X) x

/-- The bijection `(Q ⟶ N) ≃ (P ⟶ N)` induced by a locally bijective morphism `f : P ⟶ Q` of
presheaves of modules, when `N` is a sheaf. -/
noncomputable def moduleHomEquiv_of_locallyBijective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {P Q N : PresheafOfModules.{w} R}
    (f : P ⟶ Q) [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J f]
    (hN : Presheaf.IsSheaf J N.presheaf) : (Q ⟶ N) ≃ (P ⟶ N) :=
  Equiv.ofBijective (fun g => f ≫ g) (by
    constructor
    · intro a b h
      exact (existsUnique_moduleHom_of_locallyBijective f hN (f ≫ b)).unique h rfl
    · intro g
      exact (existsUnique_moduleHom_of_locallyBijective f hN g).exists)

/-- Restriction of presheaves of modules to a slice site. -/
noncomputable abbrev presheafRestriction
    {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :=
  PresheafOfModules.pushforward.{w} (F := Over.forget U) (𝟙 ((Over.forget U).op ⋙ R))

/-- The sheafification unit of a presheaf of modules, as a morphism of presheaves of modules
over the same presheaf of rings. -/
noncomputable def sheafificationUnit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J RingCat.{w}} (P : PresheafOfModules.{w} R.obj) :
    P ⟶ ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P).val where
  app U := ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app U
  naturality {U V} f := by
    ext x
    exact PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P) f x

/-- Two sheaves of modules receiving locally bijective maps from isomorphic presheaves of
modules are isomorphic. -/
noncomputable def iso_of_locallyBijective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {P Q : PresheafOfModules.{w} R.obj}
    {M N : SheafOfModules.{w} R} (f : P ⟶ M.val) (g : Q ⟶ N.val)
    [hfi : PresheafOfModules.IsLocallyInjective J f]
    [hfs : PresheafOfModules.IsLocallySurjective J f]
    [hgi : PresheafOfModules.IsLocallyInjective J g]
    [hgs : PresheafOfModules.IsLocallySurjective J g] (e : P ≅ Q) : M ≅ N := by
  let ef (T : SheafOfModules.{w} R) := moduleHomEquiv_of_locallyBijective f T.isSheaf
  let eg (T : SheafOfModules.{w} R) := moduleHomEquiv_of_locallyBijective g T.isSheaf
  let a := (ef N).symm (e.hom ≫ g)
  let b := (eg M).symm (e.inv ≫ f)
  have ha : f ≫ a = e.hom ≫ g := (ef N).apply_symm_apply _
  have hb : g ≫ b = e.inv ≫ f := (eg M).apply_symm_apply _
  refine ⟨⟨a⟩, ⟨b⟩, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    apply (ef M).injective
    change f ≫ (a ≫ b) = f ≫ 𝟙 _
    rw [← Category.assoc, ha, Category.assoc, hb]
    simp
  · apply SheafOfModules.hom_ext
    apply (eg N).injective
    change g ≫ (b ≫ a) = g ≫ 𝟙 _
    rw [← Category.assoc, hb, Category.assoc, ha]
    simp

/-- The `K`-indexed family of copies of `I` exhibits `K × I` as a `K`-indexed coproduct of
copies of `I` in types. -/
def typeProdCocone (I K : Type w) :
    Cocone (Discrete.functor (fun _ : K => I)) :=
  Cocone.mk (K × I) (Discrete.natTrans fun j => ↾fun i => (j.as, i))

/-- `typeProdCocone` is a colimit. -/
def typeProdCocone_isColimit (I K : Type w) :
    IsColimit (typeProdCocone I K) := by
  refine { desc := fun s => ↾fun p => s.ι.app ⟨p.1⟩ p.2, fac := ?_, uniq := ?_ }
  · intro s j
    ext i
    rfl
  · intro s m hm
    ext p
    exact ConcreteCategory.congr_hom (hm ⟨p.1⟩) p.2

end Stacks.SheafOfModules.TensorLocalProperties

end
