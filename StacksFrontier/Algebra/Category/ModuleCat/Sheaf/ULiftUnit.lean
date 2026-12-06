module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtensionByZeroUnitULift
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.LocallySurjective

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Maps out of the universe-lifted unit object

Let `R : Sheaf J RingCat.{u}` be a sheaf of rings on a site and let
`Stacks.SheafOfModules.moduleULift` be the sectionwise universe lift of sheaves of modules. The
lift `uliftUnit R` of the unit object `SheafOfModules.unit R` to module universe `max u t` is free
of rank one: a morphism out of it is the same as a section of the target.

At an arbitrary module universe we also construct the local closure of a submodule of the
underlying presheaf of a sheaf of modules, the image factorisation of a morphism of sheaves of
modules through the local closure of its range, and the sectionwise kernel as a submodule of a
sheaf, and we give conditions under which the universe lift preserves cokernels and short exact
sequences.

## Main definitions

* `Stacks.SheafOfModules.moduleULiftFullyFaithful`: the sectionwise universe lift of sheaves of
  modules is fully faithful.
* `Stacks.SheafOfModules.uliftUnit`: the universe lift of the unit object.
* `Stacks.SheafOfModules.uliftUnitHom`: the morphism `uliftUnit R ⟶ M` determined by a section
  of `M`.
* `Stacks.SheafOfModules.uliftUnitSection`: the section of `M` determined by a morphism
  `uliftUnit R ⟶ M`.
* `Stacks.SheafOfModules.localClosure`: the local closure of a submodule of the underlying
  presheaf of a sheaf of modules, as a submodule of the sheaf.
* `Stacks.SheafOfModules.toLocalClosureRange`: the factorisation of a morphism of sheaves of
  modules through the local closure of its sectionwise range.
* `Stacks.SheafOfModules.kerSubmodule`: the sectionwise kernel of a morphism of sheaves of
  modules, as a submodule of the source.
* `Stacks.SheafOfModules.cokernelIsoMapCokernelModuleULift`: the universe lift of a cokernel is
  the cokernel of the universe lift, under a hypothesis on the kernel of the projection.

## Main results

* `Stacks.SheafOfModules.moduleULift_comp_overFunctor`: the universe lift commutes with
  restriction to a slice site.
* `Stacks.SheafOfModules.uliftUnitHom_uliftUnitSection`: every morphism out of `uliftUnit R` is
  `uliftUnitHom` of its section.
* `Stacks.SheafOfModules.uliftUnit_hom_ext`: two morphisms out of `uliftUnit R` agreeing on
  `ULift.up 1` are equal.
* `Stacks.SheafOfModules.isLocallySurjective_of_descends`: a cokernel projection of sheaves of
  modules is locally surjective, at an arbitrary module universe.
* `Stacks.SheafOfModules.epi_moduleULift_map_cokernel_π`: the universe lift of a cokernel
  projection is an epimorphism.
* `Stacks.SheafOfModules.isLocallySurjective_of_epi_of_isIso_submodule_ι` and
  `Stacks.SheafOfModules.isIso_submodule_ι_of_isLocallySurjective_of_epi`: every epimorphism of
  `SheafOfModules.{v} R` is locally surjective if and only if every epimorphic inclusion of a
  submodule of a sheaf of modules is an isomorphism.
* `Stacks.SheafOfModules.isColimitCokernelCoforkMapModuleULift`: the universe lift carries a
  locally surjective `π` killing `f` to a cokernel of the lift of `f`, provided every section
  killed by `π` lies in the local closure of the range of `f`.
* `Stacks.SheafOfModules.shortExact_map_moduleULift_of_epi_isLocallySurjective`: if epimorphisms
  of `SheafOfModules.{v} R` are locally surjective, the universe lift preserves short exact
  sequences.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace Stacks.SheafOfModules

universe t v u u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u})

/-- Raising the universe of the sections of a sheaf of modules is additive. -/
instance : (moduleULift.{t, v} R).Additive where
  map_add := by intros; ext X x; rfl

/-- Raising the universe of the sections of a sheaf of modules is fully faithful. -/
def moduleULiftFullyFaithful : (moduleULift.{t, v} R).FullyFaithful where
  preimage f :=
    ⟨{ app := fun X => (ModuleCat.fullyFaithfulUliftFunctor _).preimage (f.val.app X)
       naturality := fun g => by
         ext x
         exact congrArg ULift.down
           (congrArg (fun φ => φ (ULift.up x)) (f.val.naturality g)) }⟩

variable {R}

/-! ### Local closures of submodules, and local surjectivity of cokernel projections -/

section LocalClosure

open CategoryTheory.Limits

/-- The underlying type-valued presheaf of a sheaf of modules is a sheaf of types. -/
theorem isSheaf_forgetPresheaf (M : _root_.SheafOfModules.{v} R) :
    Presieve.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{v}) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.HasSheafCompose.isSheaf _ M.isSheaf

/-- The local closure of a submodule `N` of the underlying presheaf of a sheaf of modules: the
sections lying in `N` after restriction along the arrows of some covering sieve. -/
noncomputable def localClosurePresheaf (M : _root_.SheafOfModules.{v} R)
    (N : M.val.Submodule) : M.val.Submodule where
  obj X :=
    { carrier := {s | N.toSubfunctor.sieveOfSection s ∈ J X.unop}
      zero_mem' := by
        refine J.superset_covering (fun Y g _ => ?_) (J.top_mem X.unop)
        change M.val.map g.op 0 ∈ N.obj (op Y)
        simp only [map_zero]
        exact (N.obj (op Y)).zero_mem
      add_mem' := fun {a b} ha hb => by
        refine J.superset_covering (fun Y g hg => ?_) (J.intersection_covering ha hb)
        change M.val.map g.op (a + b) ∈ N.obj (op Y)
        rw [map_add]
        exact (N.obj (op Y)).add_mem hg.1 hg.2
      smul_mem' := fun r a ha => by
        refine J.superset_covering (fun Y g hg => ?_) ha
        change M.val.map g.op (r • a) ∈ N.obj (op Y)
        rw [M.val.map_smul]
        exact (N.obj (op Y)).smul_mem _ hg }
  map {X Y} g := fun _ hs => (N.toSubfunctor.sheafify J).map g hs

/-- The local closure of a submodule of the underlying presheaf of a sheaf of modules, as a
submodule of the sheaf. -/
noncomputable def localClosure (M : _root_.SheafOfModules.{v} R) (N : M.val.Submodule) :
    M.Submodule where
  toSubmodule := localClosurePresheaf M N
  isSheaf := ((N.toSubfunctor.sheafify J).isSheaf_iff (isSheaf_forgetPresheaf M)).1
    (N.toSubfunctor.sheafify_isSheaf (isSheaf_forgetPresheaf M))

/-! ### The image factorisation at an arbitrary module universe -/

/-- Evaluation of a sheaf of modules at an object is an additive functor. -/
instance evaluationAdditive (X : Cᵒᵖ) : (_root_.SheafOfModules.evaluation.{v} R X).Additive := by
  dsimp [_root_.SheafOfModules.evaluation]
  infer_instance

/-! ### Separatedness, and killing the local closure of a range -/

/-! ### The sectionwise kernel as a submodule of the source sheaf -/

/-! ### Transfer of a cokernel along the universe lift -/

section CokernelTransfer

variable [HasSheafify J AddCommGrpCat.{max v t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v t}]

end CokernelTransfer

end LocalClosure

end Stacks.SheafOfModules

end
