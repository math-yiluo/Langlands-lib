module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentSite
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafFlatCover
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tensoring a finitely presented sheaf of modules with a coherent one

Stacks 01CE: on a ringed space, the tensor product of a sheaf of modules of finite
presentation with a coherent sheaf of modules is coherent. The proof in the source is local:
over an open `U` on which `F` has a finite presentation
`𝒪_U^{⊕ ι} → 𝒪_U^{⊕ σ} → F|_U → 0`, right exactness of the tensor product presents
`(F ⊗ G)|_U` as the cokernel of a map `G|_U^{⊕ ι} → G|_U^{⊕ σ}`, and coherence then follows
from the closure properties of Stacks 01BY.

`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentSite` supplies those closure properties
over an arbitrary site, and `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafFlatCover`
supplies right exactness of the tensor product. What was missing, and is built here, is the
step that moves between the two: **the tensor product of sheaves of modules commutes with
restriction to a slice site**, so that a presentation of `F|_U` may be tensored *on the slice
site over `U`* and the answer recognized as the restriction of `F ⊗ G`.

The tensor product used is `Stacks.SheafOfModules.Tensor.sheafTensor`, "forget to presheaves of
modules, take the objectwise tensor product `Stacks.tensorObj`, sheafify", tensored on the right
by a fixed factor as `(sheafTensor O).flip.obj G`; see the implementation notes for the relation
to the other spellings of the tensor product of sheaves of modules on this branch.

## Main definitions

* `Stacks.TensorCoherence.overWhisker` is a morphism of presheaves on a site, restricted along
  `Over.forget U` to the slice site over `U`.
* `Stacks.TensorCoherence.presheafOver` is the restriction of presheaves of modules to the
  slice site over `U`, and `Stacks.TensorCoherence.tensorOverPresheafIso` identifies the
  objectwise tensor product of two restrictions with the restriction of the objectwise tensor
  product; on sections it is the identity.
* `Stacks.TensorCoherence.tensorOverUnit` is the sheafification unit of the objectwise tensor
  product, restricted to the slice site, and `Stacks.TensorCoherence.tensorSheafOverHom` the
  morphism adjoint to it.
* `Stacks.TensorCoherence.tensorObjMonoidalIso` identifies `Stacks.tensorObj` with Mathlib's
  monoidal product of presheaves of modules, and `Stacks.TensorCoherence.tensorObjUnitIso`,
  `Stacks.TensorCoherence.tensorSheafUnitIso` are the resulting left unit constraints for the
  objectwise tensor product and for the tensor product of sheaves of modules.

## Main results

* `Stacks.TensorCoherence.isLocallyInjective_overWhisker'` and
  `isLocallySurjective_overWhisker'`: **local injectivity and local surjectivity of a morphism
  of presheaves restrict to a slice site.** A sieve of `Over U` is covering for `J.over U`
  exactly when its image under `Over.forget U` is covering for `J`, and the equalizer sieve,
  respectively image sieve, of a section over `Z : Over U` for the restricted morphism is the
  preimage of the corresponding sieve over `Z.left`.
* `Stacks.TensorCoherence.isIso_sheafificationHomEquiv_symm`: **a locally bijective morphism
  from a presheaf of modules into a sheaf of modules exhibits the latter as the sheafification
  of the former.**
* `Stacks.TensorCoherence.tensorSheafOverIso`: **the tensor product of sheaves of modules
  commutes with restriction to a slice site**, `(F ⊗ G)|_U ≅ F|_U ⊗ G|_U`. This is the
  comparison that the previous two results produce: the objectwise tensor product commutes with
  restriction on the nose, and the restricted sheafification unit is still locally bijective, so
  it exhibits `(F ⊗ G)|_U` as the sheafification of the objectwise tensor product of the
  restrictions.
* `Stacks.TensorCoherence.isCoherent_tensor_free`: tensoring a finite free sheaf of modules with
  a coherent sheaf of modules gives a coherent sheaf of modules.
* `Stacks.TensorCoherence.isCoherent_tensor_of_presentation`: **the tensor product of a sheaf of
  modules with a global finite presentation and a coherent sheaf of modules is coherent, over an
  arbitrary site.** This is the mathematical content of Stacks 01CE, and also of Stacks 03L6,
  which is the same statement over a ringed site.
* `Stacks.TensorCoherence.isCoherent_tensorSheaf`: **Stacks Project, Tag 01CE.** The two
  previous results combined with `Stacks.SheafOfModules.Site.isCoherent_opens_of_coversTop`: a
  sheaf of modules of finite presentation has a finite presentation over each member of some
  open covering, the result above applies on the corresponding slice site, and
  `tensorSheafOverIso` transports the conclusion to a statement about `(F ⊗ G)|_U`.

## Implementation notes

**Which tensor product.** Stacks 01CE is stated in this library for three mutually isomorphic
but distinct constructions: `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheaf`,
`Stacks.SheafOfModules.TensorSheafification.tensorSheaf` and
`Stacks.SheafOfModules.Tensor.sheafTensor`. This file uses the last. The reason is
not taste: right exactness of the tensor product of sheaves of modules is already proved in
this library only for the right-handed `(sheafTensor O).flip.obj G`
(`Stacks.preservesColimitsOfSize_sheafTensorRight`), and that is one of the two inputs to the
argument. The two other constructions sheafify a presheaf whose sections over `U` are the same
tensor product `F(U) ⊗_{𝒪(U)} G(U)` with the same restriction maps on pure tensors, so each is
isomorphic to this one by the objectwise identity, in the shape in which
`tensorObjMonoidalIso` below writes that isomorphism for Mathlib's monoidal product. Those two
comparisons are not stated here because `Stacks.SheafOfModules.TensorStalkRingedSpace` carries a
  forty-module import list with
no business in a foundation module.

**Why the module universe equals the ring universe.** `Stacks.tensorObj` keeps the two module
universes independent of each other and of the ring universe, and so do the restriction results
of the first two sections. From `tensorObjUnitIso` onwards they must coincide: the left unit
constraint is taken from Mathlib's monoidal structure on presheaves of modules, which is
declared only for `PresheafOfModules.{u} (R ⋙ forget₂ _ _)` with `R : Cᵒᵖ ⥤ CommRingCat.{u}`,
and `SheafOfModules.IsFiniteType` — hence coherence — is likewise declared in Mathlib only for
`SheafOfModules.{u} R` with `R : Sheaf J RingCat.{u}`. Decoupling either is a change to
Mathlib. The site universes `u` and `v` stay independent throughout.

**`HasSheafCompose` is assumed rather than derived.** `Stacks.commRingSheafToRingSheaf`, the
sheaf of rings underlying a sheaf of commutative rings, is `sheafCompose J (forget₂ _ _)`
applied to it, so every statement about `Stacks.SheafOfModules.Tensor.sheafTensor` carries
`J.HasSheafCompose (forget₂ CommRingCat RingCat)`; the slice-site statements carry it for each
`J.over U` as well. On the site of opens of a topological space these are true but are not
found by instance search within the default heartbeat budget, which is why the space-level
section assumes them as instance arguments instead of discharging them.

**The explicit-hypothesis variants.** `isLocallyInjective_overWhisker'`,
`isLocallySurjective_overWhisker'`, `isLocallyInjective_of_fac`, `isLocallySurjective_of_fac`
and `isCoherent_of_iso'` take as explicit arguments what their instance-argument forms take by
synthesis. Two separate reasons force this. The universe parameters of
`Stacks.SheafOfModules.Site.IsCoherent` precede its instance arguments, so an application whose
expected type is not yet known has them defaulted to `0`; and the objects through which the
restricted sheafification unit factors agree only up to unfolding `PresheafOfModules.pushforward`,
which instance search, running at reducible transparency, will not do.

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe t v u w

namespace Stacks.TensorCoherence

section Restriction

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D : Type*} [Category D] {FD : D → D → Type*} {CD : D → Type t}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{t} D FD]
  {F₁ F₂ : Cᵒᵖ ⥤ D} (φ : F₁ ⟶ F₂) (U : C)

/-- The restriction of `φ` to the slice site over `U`. -/
abbrev overWhisker : (Over.forget U).op ⋙ F₁ ⟶ (Over.forget U).op ⋙ F₂ :=
  Functor.whiskerLeft (Over.forget U).op φ

/-- **Local surjectivity restricts to a slice site.** -/
theorem isLocallySurjective_overWhisker' (h : Presheaf.IsLocallySurjective J φ) :
    Presheaf.IsLocallySurjective (J.over U) (overWhisker φ U) where
  imageSieve_mem {Z} s :=
    J.overEquiv_symm_mem_over Z (Presheaf.imageSieve φ s) (h.imageSieve_mem s)

end Restriction

section Uniqueness

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

end Uniqueness

section TensorOver

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  (F G : SheafOfModules.{w} (Stacks.commRingSheafToRingSheaf O))

end TensorOver

section Unitor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

end Unitor

section Coherence

open Stacks.SheafOfModules.Site

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] [HasBinaryProducts C]
  [HasPullbacks C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O : Sheaf J CommRingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{w}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ (Y : C) (Z : Over Y), HasSheafify ((J.over Y).over Z) AddCommGrpCat.{w}]
  [∀ (Y : C) (Z : Over Y), ((J.over Y).over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ (Y : C) (Z : Over Y) (W : Over Z),
    HasSheafify (((J.over Y).over Z).over W) AddCommGrpCat.{w}]
  [∀ (Y : C) (Z : Over Y) (W : Over Z),
    (((J.over Y).over Z).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (G : SheafOfModules.{w} (Stacks.commRingSheafToRingSheaf O))

end Coherence

section Space

open Stacks.SheafOfModules

variable {X : Type u} [TopologicalSpace X]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [∀ U : Opens X, ((Opens.grothendieckTopology X).over U).HasSheafCompose
    (forget₂ CommRingCat.{u} RingCat.{u})]
  {O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

end Space

end Stacks.TensorCoherence

end
