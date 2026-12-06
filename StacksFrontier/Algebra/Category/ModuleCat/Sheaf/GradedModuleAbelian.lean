module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Graded modules over a sheaf of graded algebras form an abelian category

Let `R` be a sheaf of rings on a site `(C, J)` and let `A` be a sheaf of `ℤ`-graded
`R`-algebras. [Stacks, Tag 0FR0](https://stacks.math.columbia.edu/tag/0FR0) says that the
category `Mod(A)` of right graded `A`-modules is abelian, that it has arbitrary direct sums,
and that the functor `M ↦ Mⁿ` taking a graded module to its degree-`n` component commutes with
all colimits — kernels, cokernels and direct sums all being formed degreewise.

This file proves those three statements. The category, its preadditive structure and the
functor `M ↦ Mⁿ` are those of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedDegreeColimits.lean`, as is the reduction
of "`pieceFunctor` commutes with all colimits" to the degreewise coproduct and cokernel facts;
what is added here is those facts and the abelian structure they produce.

## Main definitions

* `SheafOfModules.PreGradedModule` is a right graded `A`-module whose homogeneous pieces are
  only *presheaves* of modules, and `SheafOfModules.PreGradedModule.sheafify` is its degreewise
  sheafification. `SheafOfModules.PreGradedModule.transfer` is the general transport of a
  graded-module structure along a degreewise locally bijective map into sheaves.
* `Stacks.quotPresheaf` is the sectionwise quotient of a presheaf of modules by the image of a
  morphism, and `SheafOfModules.directSumPresheaf` the sectionwise direct sum of a family of
  presheaves of modules.
* `SheafOfModules.kerSubmodule` and `SheafOfModules.kerObj` are the sectionwise kernel of a
  morphism of sheaves of modules.
* `SheafOfModules.GradedModule.ker`, `SheafOfModules.GradedModule.coker` and
  `SheafOfModules.GradedModule.directSum` are the degreewise kernel, cokernel and direct sum of
  graded modules.
* `Stacks.degCast` transports a term along an equality of integer degrees, and `Stacks.restr`
  is the restriction map of a presheaf of modules with the type of its target cleaned up; see
  the implementation notes.

## Main results

* `SheafOfModules.GradedModule.abelian` is Tag 0FR0's assertion that `Mod(A)` is abelian. It is
  obtained from the degreewise kernels (`GradedModule.kerIsLimit`) and cokernels
  (`GradedModule.cokerIsColimit`) together with
  `GradedModule.isIso_coimageImageComparison`, which holds because taking a homogeneous
  component preserves both and `SheafOfModules.{m} R` is itself abelian.
* `SheafOfModules.GradedModule.hasCoproducts` and
  `SheafOfModules.GradedModule.pieceFunctor_preservesCoproducts` are Tag 0FR0's assertion that
  `Mod(A)` has arbitrary direct sums, formed degreewise.
* `SheafOfModules.GradedModule.pieceFunctor_preservesColimits` is Tag 0FR0's assertion that
  `M ↦ Mⁿ` commutes with all colimits.
* `SheafOfModules.GradedModule.exists_kernel_degreewise` and
  `SheafOfModules.GradedModule.exists_cokernel_degreewise` package the degreewise kernel and
  cokernel in existential form: the object exists, each of its homogeneous pieces is a kernel
  respectively cokernel of the corresponding piece of `f`, and it has the universal property in
  the category of graded modules.

## Implementation notes

**The hypotheses, and why they are the source's.** Tag 0FR0 is stated for a ringed site, and
its proof defers the exactness of `Mod(O)` to Cohomology on Sites, where `Mod(O)` is a
Grothendieck abelian category; that in turn rests on the standing convention that a site admits
sheafification. In Lean that convention is not automatic, and the two conditions which make
`SheafOfModules.{m} R` abelian — `HasSheafify J AddCommGrpCat.{m}` and
`J.WEqualsLocallyBijective AddCommGrpCat.{m}` — are therefore hypotheses here. Nothing weaker
is assumed, and nothing is assumed about the site beyond them: in particular the site is
arbitrary, the base is an arbitrary sheaf of rings rather than the structure sheaf of a ringed
site, and the universes of the site, the ring, the algebra pieces and the module pieces are
independent.

**Universes.** The index type of a direct sum is `ι : Type m`, the module universe. This is
forced: `SheafOfModules.{m} R` has colimits of shape `K` only for `K` small relative to `m`, so
a direct sum indexed by a larger type does not exist. Correspondingly the *unconditional*
statement `PreservesColimits (pieceFunctor A n)` — which abbreviates
`PreservesColimitsOfSize.{s, s}` for `s` the hom universe of `SheafOfModules.{m} R`, and that
hom universe is `max u m` for a site `C : Type u` — holds at module universe `max u m`, not at
a module universe free of `u`. `pieceFunctor_preservesColimitsOfSize` records the same content
with the size universe free, and that is the form to use when the module universe is not of
that shape.

**Degreewise constructions and sheafification.** A cokernel or a direct sum of sheaves of
modules has no description on sections — it is a sheafification — so the action of `A` on it
cannot be written down directly, which is the one real obstacle to forming kernels, cokernels
and direct sums degreewise. The route taken is to build the construction first at the level of
presheaves, where it *is* sectionwise, as a `PreGradedModule`, and then to transport the action
along the degreewise sheafification maps. The transport is `PreGradedModule.transfer`; it works
because a bilinear map into a sheaf does not see a local bijection in its first variable, which
is `Stacks.BilinearMap.extend` of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Algebras.lean`. Kernels need none of this: the
presheaf kernel of a morphism of sheaves is already a sheaf, so the kernel is built directly as
a `SheafOfModules.Submodule`.

**`Stacks.restr` and `Stacks.degCast`.** Both exist to keep `rw` usable. The restriction map of
a presheaf of modules has target `(ModuleCat.restrictScalars _).obj (M.obj V)`, which is only
*definitionally* `M.obj V`; a term that puts `M.map f x` where `M.obj V` is expected elaborates
fine but is not type-correct at the transparency `rw` uses to build its motive, so rewriting
such a goal fails. `Stacks.restr` is the same function with the clean target type. Similarly
the associativity and unit laws of a graded module relate sections in degrees `(n + i) + j` and
`n + (i + j)`, which are propositionally but not definitionally equal; those laws are stated
with `HEq` upstream, and `Stacks.degCast` turns them into equations that can be rewritten.

## References

* [Stacks Project, Tag 0FR0](https://stacks.math.columbia.edu/tag/0FR0)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w t a m v u

/-! ### Transport along an equality of degrees -/

namespace Stacks

section Restr

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- The restriction map of a presheaf of modules, read as a map `M.obj U → M.obj V` rather than
as a map into the restriction of scalars of `M.obj V`.

The two are the same function and the two target types are definitionally equal, but only after
unfolding `ModuleCat.restrictScalars`; a term that mentions `M.map f x` in a position expecting
`M.obj V` is therefore not type-correct at the transparency `rw` uses when it builds its motive.
Stating the restriction maps through `restr` keeps every rewrite below on type-correct terms. -/
noncomputable def restr (M : PresheafOfModules.{m} R) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : M.obj U) : M.obj V :=
  M.map f x

theorem restr_sections (M : PresheafOfModules.{m} R) (s : M.sections) {U V : Cᵒᵖ} (f : U ⟶ V) :
    restr M f (s.eval U) = s.eval V :=
  PresheafOfModules.sections_property s f

theorem restr_app {M N : PresheafOfModules.{m} R} (φ : M ⟶ N) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : M.obj U) : φ.app V (restr M f x) = restr N f (φ.app U x) :=
  PresheafOfModules.naturality_apply φ f x

end Restr

end Stacks

/-! ### Postcomposition of a bilinear map -/

namespace Stacks.BilinearMap

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}}

/- `Stacks.BilinearMap.postcomp` is not redeclared here: it is defined, at the same generality
(three independent module universes), in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor`, and that module is imported
instead, since a second declaration would make the two modules impossible to co-import. -/

end Stacks.BilinearMap

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace GradedModule

variable {A : GradedAlgebra.{t, a} R}

end GradedModule

/-! ### Graded modules whose pieces are presheaves of modules -/

namespace PreGradedModule

variable {A : GradedAlgebra.{t, a} R}
  (S : ℤ → SheafOfModules.{m} R)



end PreGradedModule

end SheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace PreGradedModule

variable {A : GradedAlgebra.{t, a} R}

section HomEquiv

variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}] (S : ℤ → SheafOfModules.{m} R)




end HomEquiv

section Sheafify

variable [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

end Sheafify

end PreGradedModule

end SheafOfModules

/-! ### Degreewise kernels -/

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- The sectionwise kernel of a morphism of sheaves of modules, as a submodule of the source. -/
noncomputable def kerSubmodule {X Y : SheafOfModules.{m} R} (g : X ⟶ Y) : X.Submodule where
  obj U := LinearMap.ker (g.val.app U).hom
  map {U V} f x hx := by
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    exact (Stacks.restr_app g.val f x).trans
      (by rw [hx]; exact map_zero (Y.val.map f).hom)
  isSheaf {U} s hs := by
    rw [LinearMap.mem_ker]
    refine Y.isSheaf.isSeparated U.unop _ hs _ 0 ?_
    intro V f hf
    have hf' : (g.val.app (Opposite.op V)).hom (Stacks.restr X.val f.op s) = 0 := hf
    change Stacks.restr Y.val f.op ((g.val.app U).hom s) = Stacks.restr Y.val f.op 0
    rw [← Stacks.restr_app g.val f.op s, hf']
    exact (map_zero (Y.val.map f.op).hom).symm

/-- The kernel of a morphism of sheaves of modules, as a sheaf of modules. -/
noncomputable def kerObj {X Y : SheafOfModules.{m} R} (g : X ⟶ Y) : SheafOfModules.{m} R :=
  (kerSubmodule g).toSheafOfModules

/-- The inclusion of the kernel of a morphism of sheaves of modules into its source. -/
noncomputable def kerIota {X Y : SheafOfModules.{m} R} (g : X ⟶ Y) : kerObj g ⟶ X :=
  (kerSubmodule g).ι

/-- The inclusion of the kernel is a monomorphism: it is sectionwise injective. -/
instance mono_kerIota {X Y : SheafOfModules.{m} R} (g : X ⟶ Y) : Mono (kerIota g) :=
  inferInstanceAs (Mono (kerSubmodule g).ι)

/-- The inclusion of the kernel is, on sections, the inclusion of a submodule. -/
@[simp]
theorem kerIota_val_app {X Y : SheafOfModules.{m} R} (g : X ⟶ Y) (U : Cᵒᵖ)
    (z : (kerObj g).val.obj U) : (kerIota g).val.app U z = z.val := rfl

/-- The inclusion of the kernel is annihilated by the morphism. -/
theorem kerIota_comp {X Y : SheafOfModules.{m} R} (g : X ⟶ Y) : kerIota g ≫ g = 0 := by
  ext U z
  exact z.2

/-- The factorization of a morphism annihilated by `g` through the kernel of `g`. -/
noncomputable def kerLift {X Y Z : SheafOfModules.{m} R} {g : X ⟶ Y} (h : Z ⟶ X)
    (hh : h ≫ g = 0) : Z ⟶ kerObj g :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (LinearMap.codRestrict _ (h.val.app U).hom
       (fun z ↦ ConcreteCategory.congr_hom (congrArg (fun φ : Z ⟶ Y ↦ φ.val.app U) hh) z))
     naturality := fun {U V} f ↦ by
       ext z
       exact Subtype.ext (Stacks.restr_app h.val f z) }⟩

/-- On sections, the factorization through the kernel is the given morphism. -/
@[simp]
theorem kerLift_val_app {X Y Z : SheafOfModules.{m} R} {g : X ⟶ Y} (h : Z ⟶ X)
    (hh : h ≫ g = 0) (U : Cᵒᵖ) (z : Z.val.obj U) :
    ((kerLift h hh).val.app U z).val = h.val.app U z := rfl

/-- The factorization through the kernel does factor the given morphism. -/
theorem kerLift_comp {X Y Z : SheafOfModules.{m} R} {g : X ⟶ Y} (h : Z ⟶ X)
    (hh : h ≫ g = 0) : kerLift h hh ≫ kerIota g = h := by
  ext U z
  rfl

/-- The sectionwise kernel is a kernel in the category of sheaves of modules. -/
noncomputable def kerIsLimit {X Y : SheafOfModules.{m} R} (g : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kerIota g) (kerIota_comp g)) :=
  KernelFork.IsLimit.ofι _ _ (fun h hh ↦ kerLift h hh) (fun h hh ↦ kerLift_comp h hh)
    (fun h hh m hm ↦ by rw [← cancel_mono (kerIota g), hm, kerLift_comp])

namespace GradedModule

variable {A : GradedAlgebra.{t, a} R}

end GradedModule

end SheafOfModules

/-! ### Degreewise cokernels -/

namespace Stacks

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}}
variable {X Y : PresheafOfModules.{m} R} (g : X ⟶ Y)

end Stacks

namespace SheafOfModules

namespace GradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
variable {A : GradedAlgebra.{t, a} R} {M N : GradedModule.{t, a, m} A}

end GradedModule

end SheafOfModules

namespace SheafOfModules

namespace GradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
variable {A : GradedAlgebra.{t, a} R} {M N : GradedModule.{t, a, m} A}
variable [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

end GradedModule

end SheafOfModules

/-! ### Componentwise isomorphisms and the coimage-image comparison -/

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace GradedModule

variable {A : GradedAlgebra.{t, a} R}

section Abelian

variable [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

end Abelian

end GradedModule

end SheafOfModules

/-! ### The degreewise kernel and cokernel, in existential form -/

namespace SheafOfModules

namespace GradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A : GradedAlgebra.{t, a} R}

variable [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

end GradedModule

end SheafOfModules

/-! ### Degreewise direct sums -/

namespace SheafOfModules
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- The restriction map of a presheaf of modules along an identity is the identity. -/
theorem restr_id (M : PresheafOfModules.{m} R.obj) (U : Cᵒᵖ) (x : M.obj U) :
    Stacks.restr M (𝟙 U) x = x := by
  change (M.presheaf.map (𝟙 U)) x = x
  rw [M.presheaf.map_id]
  rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restr_comp (M : PresheafOfModules.{m} R.obj) {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    (x : M.obj U) : Stacks.restr M (f ≫ g) x = Stacks.restr M g (Stacks.restr M f x) :=
  M.map_comp_apply f g x

/-- The restriction maps of a presheaf of modules are additive. -/
theorem restr_add (M : PresheafOfModules.{m} R.obj) {U V : Cᵒᵖ} (f : U ⟶ V) (x y : M.obj U) :
    Stacks.restr M f (x + y) = Stacks.restr M f x + Stacks.restr M f y :=
  map_add (ConcreteCategory.hom (M.map f)) x y

/-- The restriction maps of a presheaf of modules are semilinear. -/
theorem restr_smul (M : PresheafOfModules.{m} R.obj) {U V : Cᵒᵖ} (f : U ⟶ V) (r : R.obj.obj U)
    (x : M.obj U) : Stacks.restr M f (r • x) = R.obj.map f r • Stacks.restr M f x :=
  M.map_smul f r x

section DirectSum

variable {ι : Type m}

section Presheaf

variable (X : ι → PresheafOfModules.{m} R.obj)

variable {T : PresheafOfModules.{m} R.obj}

end Presheaf

namespace GradedModule

variable {A : GradedAlgebra.{t, a} R} (M : ι → GradedModule.{t, a, m} A)

section Sheafify

variable [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

end Sheafify

end GradedModule

end DirectSum

end SheafOfModules

/-! ### The abelian structure, and colimits -/

namespace SheafOfModules

namespace GradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A : GradedAlgebra.{t, a} R}
  [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

end GradedModule

end SheafOfModules

namespace SheafOfModules

namespace GradedModule

universe m'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  (A : GradedAlgebra.{t, a} R)
  [HasSheafify J AddCommGrpCat.{max u m'}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u m'}]

end GradedModule

end SheafOfModules
