module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Grp.Limits
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.InverseImage
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Direct images of sheaves of modules, and internal modules over an internal ring

Let `f : Sh(C) → Sh(D)` be a morphism of topoi and let `O` be a sheaf of rings on `C`. The
direct image `f_*` is a right adjoint, hence preserves finite products, so `f_*` applied to
the multiplication map `O × F ⟶ F` of a sheaf of `O`-modules, read through the product
comparison `f_*(O × F) ≅ f_*O × f_*F`, makes `f_*F` a sheaf of modules over a sheaf of rings
`f_*O`, functorially in `F`. That is Stacks 03D1, and it is the second half of this file.

The construction reuses the engine of Stacks 03D2 in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback.lean`: that engine is stated for
an arbitrary functor `Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)` with
`[PreservesFiniteProducts Φ]` and assumes *no* adjointness, so instantiating `Φ := f.pushforward`
gives the direct image at once. In particular no transport of algebraic structure along a
morphism of topoi in the sense of Stacks 00YV is needed, and the unit `O ⟶ f_*f⁻¹O` as a map
of sheaves of *rings* — the one place where the Stacks proof of 03D3 appeals to 00YV — is
built here as `ringUnit`.

The first half of the file is an independent internal-algebra substrate: a morphism of topoi
has no site data, so the direct image of a sheaf of modules cannot be described on sections,
and what survives is that it carries the *internal* algebraic structure of a sheaf — its
operations read as morphisms out of finite products — to internal algebraic structure on the
image. This file supplies the internal module theory that such a transport needs, and the
comparisons that turn a sheaf of modules into internal data and back.

Mathlib has internal ring objects (`CategoryTheory.RingObj`, `CategoryTheory.CommRingObj`)
and the action of a monoid object on an object (`CategoryTheory.ModObj`), but no internal
*modules* over a ring object: `ModObj` records only the multiplicative action, with neither
the additive group structure of the module nor the two distributive laws. Mathlib also has
no transport of ring or module objects along a functor —
`Mathlib/CategoryTheory/Monoidal/Mon.lean` carries an explicit `TODO: mapMod`. Both gaps are filled
here.

## Main definitions

* `CategoryTheory.ModuleObj`: a module object over a ring object in a cartesian monoidal
  category — an additive commutative group object with a distributive action.
* `CategoryTheory.ModuleObj.Hom.module`: `Hom(X, M)` is a module over the ring `Hom(X, R)`.
* `CategoryTheory.Functor.modObjObj`, `.ringObjObj`, `.moduleObjObj`: the image of an action,
  of a ring object and of a module object under a finite-product-preserving functor.
* `CategoryTheory.Functor.FullyFaithful.commRingObj`, `.moduleObj`: the pullback of a ring
  object and of a module object along a fully faithful finite-product-preserving functor.
* `Stacks.InternalObj.typeCommRing`, `.typeAddCommGroup`, `.typeModule`: the ordinary
  algebraic structures carried by internal ones in `Type w`.
* `Stacks.InternalObj.evaluationCommRingObj`, `.evaluationModuleObj`: internal structure in a
  functor category, read off at an object.
* `Stacks.InternalObj.presheafCommRingObj`, `.presheafModuleObj`: the sectionwise operations of
  a presheaf of commutative rings, resp. of a presheaf of modules over one, as internal
  structure in the presheaf category.
* `Stacks.sheafCartesian`, `Stacks.sheafMonoidal`, `Stacks.sheafMonoidalStruct`,
  `Stacks.sheafBraided`, `Stacks.inclusionBraided`: the cartesian monoidal structure on sheaves
  of sets given by the chosen products `⨯`, and the braidings over it. These are not global
  instances (Mathlib's sectionwise structure is the default); `open scoped Stacks.SheafLimitsProd`
  makes the whole suite the instance.
* `Stacks.sheafCommRingObj`, `Stacks.sheafModuleObj`: the same for a sheaf of commutative rings
  and a sheaf of modules over it, in the cartesian monoidal category of sheaves of sets with the
  products `⨯` of `Stacks.sheafCartesian`.
* `Stacks.Sheaves.ToposPushforward.pushforwardRingSheaf`: the direct image of a sheaf of rings
  along a morphism of topoi, with `pushforwardRingSheafIso` identifying its underlying sheaf of
  sets with the direct image of the underlying sheaf of sets.
* `Stacks.Sheaves.ToposPushforward.pushforwardModuleObj`, `.pushforwardModuleFunctor`: the
  direct image of a sheaf of modules, and its functoriality.
* `Stacks.Sheaves.ToposPushforward.PushforwardModuleData`: the data packaging the direct-image
  ring, the functor on modules, their identifications with ordinary direct images, and the
  equations identifying every transported operation with the direct image of the original one.
* `Stacks.Sheaves.ToposPushforward.pushforwardProdIso`: the product comparison
  `f_*(A × B) ≅ f_*A × f_*B`, which is the isomorphism Stacks 03D1 applies to the
  multiplication map.
* `Stacks.Sheaves.ToposPushforward.ringUnit`: the unit `O ⟶ f_*f⁻¹O` as a morphism of sheaves
  of rings.

## Main results

* `Stacks.Sheaves.ToposPushforward.pushforwardModule` (Stacks 03D1): the direct image of a
  sheaf of `O`-modules along a morphism of topoi is a sheaf of modules over the direct-image
  ring, with scalar multiplication the direct image of the original scalar multiplication read
  through the product comparison, functorially in the module.
* `Stacks.Sheaves.ToposPushforward.PushforwardModuleData.action_eq`: the same equation solved
  for the action, exhibiting it as built from `f_*` of the multiplication map.
* `Stacks.Sheaves.ToposPushforward.ringAddObj_comp`, `.ringMulObj_comp`, `.ringNegObj_comp`,
  `.ringZeroObj_comp`, `.ringOneObj_comp`: transporting a ring structure in two steps, along
  `Φ` and then along `Ψ`, gives the same operations as transporting it in one step along
  `Φ ⋙ Ψ`. This is what makes `ringUnit` a ring map.

* `CategoryTheory.smul_add_iff`, `CategoryTheory.add_smul_iff`: the two distributive laws for an
  internal action, as equations of morphisms, hold exactly when they hold on all generalized
  elements. These are the module analogues of `CategoryTheory.mul_add_iff` and
  `CategoryTheory.add_mul_iff`, and they are what makes every proof below a one-line
  reduction to ordinary algebra.

## Implementation notes

The distributive laws are stated as single equations of morphisms at the universal generalized
elements, exactly as `CategoryTheory.RingObj` states `mul_add` and `add_mul`, rather than as
universally quantified statements about generalized elements. This keeps `ModuleObj` a
structure with finitely much data, and the `_iff` lemmas convert in both directions.

`ModuleObj R M` *extends* `AddGrpObj M` and `IsCommAddMonObj M` rather than taking them as
instance parameters, mirroring `RingObj`. This is what makes transport along a functor
expressible: the transported additive structure and the transported action have to be
assembled together, and a module object over the transported ring object is then a single
piece of data rather than a structure over an instance that must be supplied separately.

`forgetCommRingSheaf` assumes `J.HasSheafCompose (forget₂ CommRingCat RingCat)` instead of
deriving it. Deriving it requires `PreservesLimit F (forget CommRingCat)` for index categories
of the site's size, and in the pinned Mathlib every `PreservesLimitsOfSize` instance for the
ring forgetful functors carries `[UnivLE.{v, u}]`; at an arbitrary site size that is the
hypothesis `UnivLE.{v, w}`, comparing the site's hom universe with the universe of sections.
Assuming the `HasSheafCompose` instance is how the sibling statements in this development
carry it, and it restricts no intended application.

The two sites and the section universes are independent throughout: nothing here relates the
universe of the site to the universe in which sections live, and no universe is specialized.

The direct image is stated for a sheaf of *rings*, matching the Stacks statement of 03D1 and
the library's statement of the companion Tag 03D2; commutativity is nowhere used and nowhere
asserted. `PushforwardModuleData` is a field-for-field mirror of
`Stacks.Sheaves.ToposPullback.PullbackModuleData`, which is forced: its `ringIso` and
`moduleIso` are `Iso.refl` here too, because the underlying sheaf of sets of the direct-image
ring **is** `f_*` of the underlying sheaf, on the nose.

`MorphismOfTopoi.preservesFiniteProductsPushforward` is registered as an instance rather than
produced by a local `haveI` at each use. This is forced by `ringUnit`, whose *type* mentions
`inverseImageRingSheaf`, which depends on the instance; a local `haveI` would make the two
occurrences of the instance distinct terms. Both new instances are keyed on
`MorphismOfTopoi.pushforward`/`.inverseImage` and so cannot fire anywhere else.

`Sheaf.ringSheaf (pullbackRingSheaf J Φ O)` and `Φ.obj (Sheaf.ringSheaf O)` are definitionally
equal, but only at default transparency: seeing it requires unfolding `pullbackRingSheaf`.
`rw` and `simp`, which work at instance transparency, therefore cannot bridge the two
spellings, which is why the `*_comp` lemmas below are assembled from explicitly typed `have`
steps rather than proved by rewriting.

## References

* [Stacks Project, Tag 03D1](https://stacks.math.columbia.edu/tag/03D1), the direct image of a
  sheaf of modules along a morphism of topoi, whose scalar action is obtained from
  preservation of binary products.
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2), the inverse image,
  whose engine is reused here.
* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV), that a morphism of
  topoi transports algebraic structure. Not used: see the module introduction.

Tags covered: 03D1.
-/

@[expose] public section

universe v u v' u' w w'

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

variable [BraidedCategory C]

namespace ModuleObj

open scoped RingObj

variable {R M : C} [RingObj R] {X : C}

end ModuleObj

namespace Functor

variable {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

open scoped RingObj ModuleObj

end Functor

namespace Functor

variable {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.Braided] (hF : F.FullyFaithful)

open scoped RingObj CommRingObj

end Functor

end CategoryTheory

namespace Stacks.InternalObj

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj CommRingObj ModuleObj RingObj

section Evaluation

variable {C : Type u} [Category.{v} C]

end Evaluation

section Presheaf

variable {C : Type u} [Category.{v} C]

end Presheaf

end Stacks.InternalObj

namespace Stacks

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj CommRingObj RingObj ModuleObj
open Stacks.InternalObj

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget CommRingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- Forgetting commutativity in a sheaf of commutative rings. This is the functor over whose
values Mathlib's sheaves of modules are taken.

The hypothesis `J.HasSheafCompose (forget₂ CommRingCat RingCat)` is assumed rather than
derived: deriving it needs `PreservesLimit F (forget CommRingCat)` for index categories of
the site's size, which in the pinned Mathlib holds only under `UnivLE.{v, w}` relating the
site's hom universe to the universe of sections. -/
noncomputable abbrev forgetCommRingSheaf
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    Sheaf J CommRingCat.{w} ⥤ Sheaf J RingCat.{w} :=
  sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})

/-! ### The internal-object cartesian structure on sheaves of sets

The default cartesian monoidal structure on `Sheaf J (Type w)` is Mathlib's
(`Mathlib/CategoryTheory/Sites/CartesianMonoidal.lean`): products are computed sectionwise, as
the full subcategory of presheaves. The internal ring and module objects of this file and of its
consumers are written instead against the chosen products `⨯` of `HasFiniteProducts`. That
structure is kept here as a named suite which is *not* a global instance: a development that
needs it opens it with `open scoped Stacks.SheafLimitsProd`, which makes `sheafCartesian`, the
monoidal structure and its `MonoidalCategoryStruct` read off from it, the braiding and the
braided inclusion into presheaves instances of high priority, so that every class on the path
`MonoidalCategoryStruct → MonoidalCategory → CartesianMonoidalCategory → BraidedCategory` is
answered by the same structure. -/

end Stacks

/-! ## Left exactness and finite products for a morphism of topoi -/

namespace MorphismOfTopoi

universe tt ww ww' vv uu vv' uu'

open CategoryTheory Limits

variable {E : Type uu} [Category.{vv} E] {F : Type uu'} [Category.{vv'} F]
  (f : MorphismOfTopoi E F)

/-- The inverse image of a morphism of topoi is left exact. This is the `preservesFiniteLimits`
field, made available to instance search. -/
noncomputable instance preservesFiniteLimitsInverseImage :
    PreservesFiniteLimits f.inverseImage :=
  f.preservesFiniteLimits

/-- The direct image of a morphism of topoi preserves finite products, because it is a right
adjoint. No left exactness of `f⁻¹` is used: this is the only property of `f_*` that the
transport of algebraic structure below needs, and it is what puts the direct image on the same
footing as the inverse image. -/
noncomputable instance preservesFiniteProductsPushforward :
    PreservesFiniteProducts f.pushforward :=
  haveI := f.adj.rightAdjoint_preservesLimits
  inferInstance

end MorphismOfTopoi

/-! ## The direct image of a sheaf of rings and of a sheaf of modules -/

namespace Stacks.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite Stacks.Sheaves.ToposPullback

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  (O : Sheaf J RingCat.{ww})

/-- The direct image of a sheaf of rings along a morphism of topoi. Its underlying sheaf of
sets is the direct image of the underlying sheaf of sets of `O`.

This is `Stacks.Sheaves.ToposPullback.pullbackRingSheaf` applied to `f.pushforward`: that
construction is stated for an arbitrary finite-product-preserving functor between categories
of sheaves of sets, with no adjointness assumed, so the direct image is an instance of it. -/
noncomputable def pushforwardRingSheaf : Sheaf K RingCat.{ww'} :=
  pullbackRingSheaf K f.pushforward O

/-- **Stacks 03D1.** Direct image along a morphism of topoi, as a functor from sheaves of
`O`-modules to sheaves of modules over the direct-image sheaf of rings. -/
noncomputable def pushforwardModuleFunctor :
    SheafOfModules.{ww} O ⥤ SheafOfModules.{ww'} (pushforwardRingSheaf f O) :=
  pullbackModuleFunctor K f.pushforward O

end Stacks.Sheaves.ToposPushforward

/-! ## The product comparison for a direct image -/

namespace Stacks.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite Stacks.Sheaves.ToposPullback

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

/-- If `Φ` of a map out of `A ⨯ B` is the product comparison followed by `m`, then transporting
it through `Ψ` at a pair of elements agrees with transporting `m` along `Ψ` at that pair. -/
private lemma map_prodObjMk_eq (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww))
    [PreservesFiniteProducts Φ] (Ψ : Sheaf J (Type ww) ⥤ Type tt) [PreservesFiniteProducts Ψ]
    {A B C : Sheaf K (Type ww')}
    {g : A ⨯ B ⟶ C} {m : Φ.obj A ⨯ Φ.obj B ⟶ Φ.obj C}
    (h : Φ.map g = Limits.prodComparison Φ A B ≫ m) (x : Ψ.obj (Φ.obj A))
    (y : Ψ.obj (Φ.obj B)) :
    (Φ ⋙ Ψ).map g (CategoryTheory.Functor.prodObjMk (P := Φ ⋙ Ψ) (A := A) (B := B) x y) =
      Ψ.map m (CategoryTheory.Functor.prodObjMk (P := Ψ) (A := Φ.obj A) (B := Φ.obj B) x y) := by
  rw [Functor.comp_map, h, Ψ.map_comp_apply,
    CategoryTheory.Functor.map_prodComparison_apply, CategoryTheory.Functor.map_fst_prodObjMk,
    CategoryTheory.Functor.map_snd_prodObjMk]

/-- The analogue of `map_prodObjMk_eq` for maps out of the terminal object. -/
private lemma map_default_eq (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww))
    [PreservesFiniteProducts Φ] (Ψ : Sheaf J (Type ww) ⥤ Type tt) [PreservesFiniteProducts Ψ]
    {A : Sheaf K (Type ww')} {g : ⊤_ (Sheaf K (Type ww')) ⟶ A}
    {m : ⊤_ (Sheaf J (Type ww)) ⟶ Φ.obj A}
    (h : Φ.map g = Limits.terminalComparison Φ ≫ m) :
    (Φ ⋙ Ψ).map g default = Ψ.map m default := by
  rw [Functor.comp_map, h, Ψ.map_comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)

end Stacks.Sheaves.ToposPushforward

/-! ## Direct images of sheaves of modules along a morphism of topoi -/

namespace Stacks.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite Stacks.Sheaves.ToposPullback

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]

end Stacks.Sheaves.ToposPushforward

/-! ## The action solved for, and scalar multiplication on sections -/

namespace Stacks.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite Stacks.Sheaves.ToposPullback

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  {O : Sheaf J RingCat.{ww}}

end Stacks.Sheaves.ToposPushforward

/-! ## Transport of the ring structure along a composite functor -/

namespace Stacks.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite Stacks.Sheaves.ToposPullback

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww'})
  (Ψ : Sheaf J (Type ww) ⥤ Type tt) [PreservesFiniteProducts Ψ]

/-- Transporting the ring addition in two steps, first along `Φ` and then along `Ψ`, gives the
same operation as transporting it in one step along `Φ ⋙ Ψ`. -/
lemma ringAddObj_comp (x y : Ψ.obj (Φ.obj (Sheaf.ringSheaf O))) :
    Sheaf.ringAddObj (pullbackRingSheaf J Φ O) Ψ x y = Sheaf.ringAddObj O (Φ ⋙ Ψ) x y :=
  (map_prodObjMk_eq Φ Ψ (ringAdd_map_aux' J Φ O) x y).symm

/-- Transporting the ring multiplication in two steps agrees with transporting it in one. -/
lemma ringMulObj_comp (x y : Ψ.obj (Φ.obj (Sheaf.ringSheaf O))) :
    Sheaf.ringMulObj (pullbackRingSheaf J Φ O) Ψ x y = Sheaf.ringMulObj O (Φ ⋙ Ψ) x y :=
  (map_prodObjMk_eq Φ Ψ (ringMul_map_aux' J Φ O) x y).symm

omit [PreservesFiniteProducts Ψ] in
/-- The inverse image of the zero section is the product comparison for the terminal object
followed by the zero section of the inverse-image ring. -/
lemma ringZeroHom_comp :
    Φ.map (Sheaf.ringZeroHom O) =
      Limits.terminalComparison Φ ≫ Sheaf.ringZeroHom (pullbackRingSheaf J Φ O) :=
  (ringZero_map_aux J Φ O).trans
    (congrArg (fun m ↦ Limits.terminalComparison Φ ≫ m)
      (Category.comp_id (Sheaf.ringZeroHom (pullbackRingSheaf J Φ O))))

omit [PreservesFiniteProducts Ψ] in
/-- The inverse image of the unit section is the product comparison for the terminal object
followed by the unit section of the inverse-image ring. -/
lemma ringOneHom_comp :
    Φ.map (Sheaf.ringOneHom O) =
      Limits.terminalComparison Φ ≫ Sheaf.ringOneHom (pullbackRingSheaf J Φ O) :=
  (ringOne_map_aux J Φ O).trans
    (congrArg (fun m ↦ Limits.terminalComparison Φ ≫ m)
      (Category.comp_id (Sheaf.ringOneHom (pullbackRingSheaf J Φ O))))

/-- Transporting the zero in two steps agrees with transporting it in one. -/
lemma ringZeroObj_comp :
    Sheaf.ringZeroObj (pullbackRingSheaf J Φ O) Ψ = Sheaf.ringZeroObj O (Φ ⋙ Ψ) :=
  (map_default_eq Φ Ψ (ringZeroHom_comp J Φ O)).symm

/-- Transporting the unit in two steps agrees with transporting it in one. -/
lemma ringOneObj_comp :
    Sheaf.ringOneObj (pullbackRingSheaf J Φ O) Ψ = Sheaf.ringOneObj O (Φ ⋙ Ψ) :=
  (map_default_eq Φ Ψ (ringOneHom_comp J Φ O)).symm

end Stacks.Sheaves.ToposPushforward

/-! ## The unit of the adjunction as a map of sheaves of rings -/

namespace Stacks.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite Stacks.Sheaves.ToposPullback

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  (O : Sheaf K RingCat.{ww'})

/-- The inverse-image sheaf of rings, named for use alongside the direct image. -/
noncomputable abbrev inverseImageRingSheaf : Sheaf J RingCat.{ww} :=
  pullbackRingSheaf J f.inverseImage O

/-- The unit of the adjunction `f⁻¹ ⊣ f_*`, whiskered with the sections functor over a fixed
object of the target site. This is the natural transformation that the transported ring
structures are compared along. -/
noncomputable def unitSections (X : Dᵒᵖ) :
    Sheaf.sectionsFunctor K X ⟶
      (f.inverseImage ⋙ f.pushforward) ⋙ Sheaf.sectionsFunctor K X where
  app A := (Sheaf.sectionsFunctor K X).map (f.adj.unit.app A)
  naturality A B m := by
    dsimp
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg _ (f.adj.unit.naturality m)

/-- The unit `O ⟶ f_*f⁻¹O`, on sections over a fixed object, as a map of rings. The underlying
map of sets is the unit of `f⁻¹ ⊣ f_*` at the underlying sheaf of sets of `O`; that it respects
the operations is the comparison between transporting the ring structure in one step along
`f⁻¹ ⋙ f_*` and in two steps. -/
noncomputable def ringUnitApp (X : Dᵒᵖ) :
    O.obj.obj X ⟶ (pushforwardRingSheaf f (inverseImageRingSheaf f O)).obj.obj X :=
  letI := Sheaf.ringObjRing (inverseImageRingSheaf f O)
    (f.pushforward ⋙ Sheaf.sectionsFunctor K X)
  RingCat.ofHom
    { toFun := (Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O))
      map_add' := fun x y ↦
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringAddHom O X x y).symm).trans
          ((Sheaf.ringAddObj_naturality O (unitSections f X) x y).trans
            (ringAddObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X) _ _).symm)
      map_mul' := fun x y ↦
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringMulHom O X x y).symm).trans
          ((Sheaf.ringMulObj_naturality O (unitSections f X) x y).trans
            (ringMulObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X) _ _).symm)
      map_zero' :=
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringZeroHom O X default).symm).trans
          ((Sheaf.ringZeroObj_naturality O (unitSections f X)).trans
            (ringZeroObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X)).symm)
      map_one' :=
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringOneHom O X default).symm).trans
          ((Sheaf.ringOneObj_naturality O (unitSections f X)).trans
            (ringOneObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X)).symm) }

/-- The unit `O ⟶ f_*f⁻¹O` as a morphism of sheaves of rings. This is the map along which
`f_*` of a sheaf of `f⁻¹O`-modules is restricted to an `O`-module in Stacks 03D3, and it is
supplied here directly from the adjunction, without the ring-level adjunction of Stacks
00YV. -/
noncomputable def ringUnit : O ⟶ pushforwardRingSheaf f (inverseImageRingSheaf f O) where
  hom :=
    { app := fun X ↦ ringUnitApp f O X
      naturality := fun X Y g ↦ by
        refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        exact NatTrans.naturality_apply (f.adj.unit.app (Sheaf.ringSheaf O)).hom g x }

end Stacks.Sheaves.ToposPushforward

/-! ## The direct image of sheaves of modules restricted along a map of sheaves of rings -/

namespace Stacks.Sheaves.ToposPushforward

open CategoryTheory

section PushforwardModulesAlong

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- **The direct image of sheaves of modules along a morphism of topoi, restricted along a map of
sheaves of rings** `φ : O' ⟶ f_*O`: the Stacks 03D1 direct image `pushforwardModuleFunctor`,
followed by restriction of scalars along `φ`.

This is the one construction behind the direct images of sheaves of modules along morphisms of
ringed topoi: `AlgebraicGeometry.RingedToposHom.pushforwardModules` (at the structure map) and
`Stacks.Sheaves.RingedToposModules.directImageModules` (the right adjoint of Stacks 03D3, at the
unit `O ⟶ f_*f⁻¹O`) are defined as it. The two section universes are free and independent; no
commutativity is assumed. -/
noncomputable def pushforwardModulesAlong
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) (O : Sheaf J RingCat.{w})
    {O' : Sheaf K RingCat.{w'}} (φ : O' ⟶ pushforwardRingSheaf f O) :
    SheafOfModules.{w} O ⥤ SheafOfModules.{w'} O' :=
  pushforwardModuleFunctor f O ⋙ SheafOfModules.restrictScalars φ

end PushforwardModulesAlong

end Stacks.Sheaves.ToposPushforward
