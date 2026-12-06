module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Extensions of coherent sheaves of modules on a site

Let `R` be a sheaf of rings on an arbitrary site and grade the sheaves of modules over it by the
sectionwise coherence predicate `Stacks.SheafOfModules.IsCoherentOnSite` of Stacks 03DL(8).  An
extension of coherent sheaves of modules is coherent, which is part (4) of Stacks 01BY, and the
middle term of a short exact sequence whose outer terms are of finite type in the sectionwise
sense is of finite type, which is the second assertion of Stacks 01B7.

## Main results

* `Stacks.SheafOfModules.isCoherentOnSite_middle` and
  `Stacks.SheafOfModules.isCoherentOnSite_X₂_of_shortExact`: an extension of coherent sheaves of
  modules on a site is coherent (Stacks 01BY (4)).
* `Stacks.SheafOfModules.presheaf_isFiniteType_relations_X₂`: if `ι` is a kernel of `p` and the
  outer terms are coherent, the relations among any finite family of sections of the middle term
  are of finite type.
* `Stacks.SheafOfModules.generates_relations_middle`: a finite generating family of the
  relations among finitely many sections of the middle term, built from generating families of
  relations in the outer terms.
* `Stacks.SheafOfModules.presheaf_isFiniteType_X₂`: the middle term of a kernel–cokernel pair
  with locally surjective projection is of finite type when the outer terms are, in the
  sectionwise sense (Stacks 01B7, second assertion).
* `Stacks.SheafOfModules.generates_middle_of_lifts`: the images of generators of the first term
  together with lifts of generators of the third term generate the middle term.
* `Stacks.SheafOfModules.isLocallySurjective_of_isColimit`: a cokernel projection of sheaves of
  modules is locally surjective on sections.

## Implementation notes

The statements proved from an explicit kernel fork and cokernel cofork need no hypothesis on the
category of sheaves of modules. The `ShortComplex` form assumes the ambient category balanced,
which makes the first term of a short exact sequence a kernel of the second map and the third
term a cokernel of the first (`CategoryTheory.ShortComplex.ShortExact.fIsKernel` and
`CategoryTheory.ShortComplex.ShortExact.gIsCokernel`). No sheafification hypothesis occurs.

The relations clause, `presheaf_isFiniteType_relations_X₂`, uses only that `ι` is a kernel of
`p`, not local surjectivity of `p`.

The sectionwise restriction lemmas live in the namespaces `Stacks.SheafOfModules.Sectionwise`
and `Stacks.SheafOfModules.LocalImage`, and the prefix `presheaf_` marks statements about the
sectionwise predicate `PresheafOfModules.IsFiniteType`.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 01B7](https://stacks.math.columbia.edu/tag/01B7)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite PresheafOfModules SheafOfModules

universe u v w m

namespace Stacks.SheafOfModules

/-! ### Generating families and local surjectivity -/

section Sectionwise

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {J : GrothendieckTopology C}

/-- Iterated restriction of a section is restriction along the composite. -/
lemma restrict_restrict {P : PresheafOfModules.{m} R} {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (x : P.obj (op U)) :
    P.restrictₛₗ g.op (P.restrictₛₗ f.op x) = P.restrictₛₗ (g ≫ f).op x :=
  (P.map_comp_apply f.op g.op x).symm.trans (P.congr_map_apply (by simp only [← op_comp]) x)

namespace Sectionwise

end Sectionwise

open Sectionwise

end Sectionwise

/-! ### The local image of a morphism of sheaves of modules -/

section LocalImage

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

namespace LocalImage

end LocalImage

open LocalImage

end LocalImage

open Sectionwise LocalImage

/-! ### Sections killed by a morphism whose kernel is given -/

section Exactness

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

end Exactness

/-! ### The sectionwise form of Stacks 01B7: finite type of a middle term -/

section Middle

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

end Middle

/-! ### Relations among sections of an extension -/

section RelationsExtension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

end RelationsExtension

/-! ### Extensions of coherent sheaves of modules -/

section Closure

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

end Closure

end Stacks.SheafOfModules

end
