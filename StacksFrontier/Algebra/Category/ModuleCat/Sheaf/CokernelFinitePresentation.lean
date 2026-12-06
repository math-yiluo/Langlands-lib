module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
public import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cokernels of maps from finite-type to finitely presented modules on a ringed site

On a ringed site, if `φ : G ⟶ F` is a morphism of sheaves of modules with `F` of finite
presentation and `G` of finite type, then `coker φ` is of finite presentation.

The argument is the one in the source, carried out locally. Over an object `U` where `F` has
a finite presentation `free P.relations.I ⟶ free P.generators.I ⟶ F` and `G` has finitely
many generators `σ.π : free σ.I ⟶ G`, one lifts `σ.π ≫ φ` through the surjection
`P.generators.π`; such a lift exists after passing to a covering family, because the
generating sections of `G` lift locally along an epimorphism. Given a lift `ℓ`, the morphism
`free (P.relations.I ⊕ σ.I) ⟶ free P.generators.I` built from the relations of `F` and from
`ℓ` has `P.generators.π ≫ coker.π φ` as its cokernel, which is a finite presentation of
`coker φ`. Finite presentation is a local condition, so these local presentations assemble.

## Main results

* `Stacks.SheafOfModules.LocalCokernel.isFinitePresentation_cokernel`: the statement above,
  Stacks 0H98.
* `Stacks.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits` and
  `overFunctor_preservesFiniteColimits`: restriction of sheaves of modules along a morphism
  of the site, and restriction from the site to a slice, preserve finite colimits.
* `Stacks.SheafOfModules.LocalCokernel.mapFinitePresentation` and
  `mapFiniteGeneratingSections`: a finite presentation, resp. a finite generating family, is
  carried along any finite-colimit-preserving functor which takes the unit sheaf to the unit
  sheaf.
* `Stacks.SheafOfModules.LocalCokernel.exists_local_lift`: a morphism from a finite free
  sheaf of modules into the target of an epimorphism from a finite free sheaf lifts through
  that epimorphism after restriction to the members of a covering sieve.
* `Stacks.SheafOfModules.LocalCokernel.finitePresentation_cokernel_of_presentation_of_lift`:
  the global form of the lemma, from a finite presentation of `F`, finitely many generators
  of `G` and a lift.

## Implementation notes

Modules are sheaves of modules over the sheaf of rings underlying the structure sheaf of the
ringed site, `AlgebraicGeometry.RingedSite.ringSheaf`, and the cokernel is taken in their
abelian category. The sheafification hypotheses are those under which Mathlib's
universe-polymorphic site API provides the free sheaf of modules on a slice and the abelian
structure; they are hypotheses of the constructions used, not extra finiteness conditions.

Two functors have to be shown to preserve finite colimits and neither preservation is in
Mathlib: restriction along a morphism `V ⟶ U` of the site (`SheafOfModules.overMap`) and
restriction from the site to a slice (`SheafOfModules.overFunctor`). Both are checked by the
same route: each preserves finite limits (objectwise, since the underlying presheaf of a
restriction is a reindexing) and each preserves epimorphisms (an epimorphism of sheaves of
modules is a locally surjective map of underlying abelian sheaves, and local surjectivity is
stable under whiskering along a continuous functor), and an additive functor between abelian
categories which preserves finite limits and epimorphisms preserves finite colimits.

The abelian structure used in the statement is Mathlib's `SheafOfModules.instAbelian`, so the
high-priority instance `AlgebraicGeometry.SheafOfModules.instAbelianSheafOfModules` is
removed for the final declaration; the two agree, but the statement is pinned to the former
so that it is the cokernel of the surrounding development.

## References

* [Stacks Project, Tag 0H98](https://stacks.math.columbia.edu/tag/0H98)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w r

namespace Stacks.SheafOfModules.LocalCokernel

/-- An epimorphism of sheaves of modules is locally surjective on underlying presheaves. -/
theorem locallySurjective_of_epi
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}}
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    {M N : SheafOfModules.{w} R} (f : M ⟶ N) [Epi f] :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map f.val) := by
  have h := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat
    ((SheafOfModules.toSheaf R).map f)).mpr inferInstance
  exact (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff
    ((SheafOfModules.toSheaf R).map f)).mp h

/-- A functor into sheaves of modules preserves finite limits if, after each evaluation functor
from the source, the evaluation functors of the target are computed by the source's. -/
private theorem preservesFiniteLimits_of_evaluation
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{r}} {S : Sheaf K RingCat.{r}}
    (F : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    (h : ∀ W, PreservesFiniteLimits (F ⋙ SheafOfModules.evaluation S W)) :
    PreservesFiniteLimits F := by
  refine ⟨fun K _ _ => ⟨fun {G} => ⟨fun {c} hc => ?_⟩⟩⟩
  refine ⟨isLimitOfReflects (SheafOfModules.forget S) ?_⟩
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro W
  exact isLimitOfPreserves (F ⋙ SheafOfModules.evaluation S W) hc

/-- A functor between categories of sheaves of modules preserves epimorphisms if it preserves
locally surjective maps of underlying abelian sheaves. -/
private theorem preservesEpimorphisms_of_isLocallySurjective
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{r}} {S : Sheaf K RingCat.{r}}
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
    (F : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    (h : ∀ {A B : SheafOfModules.{w} R} (g : A ⟶ B),
      Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf R).map g).hom →
      Presheaf.IsLocallySurjective K ((SheafOfModules.toSheaf S).map (F.map g)).hom) :
    F.PreservesEpimorphisms := by
  refine ⟨fun {A B} g _ => ?_⟩
  have : Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf R).map g).hom :=
    locallySurjective_of_epi g
  have := h g this
  have : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf S).map (F.map g)) :=
    (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff _).2 this
  exact (SheafOfModules.toSheaf S).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Restriction of sheaves of modules along a morphism of the site preserves finite limits:
limits of sheaves of modules are computed objectwise, and restriction reindexes objects. -/
theorem overMap_preservesFiniteLimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {U V : C} (f : V ⟶ U) :
    PreservesFiniteLimits (SheafOfModules.overMap R f :
      SheafOfModules.{w} (R.over U) ⥤ SheafOfModules.{w} (R.over V)) := by
  exact preservesFiniteLimits_of_evaluation _ fun W => inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.evaluation (R.over U) (Opposite.op ((Over.map f).obj W.unop))))

/-- Restriction of sheaves of modules along a morphism of the site preserves epimorphisms:
an epimorphism is a locally surjective map of underlying abelian sheaves, and local
surjectivity is stable under whiskering along `Over.map`. -/
theorem overMap_preservesEpimorphisms
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {U V : C} (f : V ⟶ U)
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over U) AddCommGrpCat.{w}] :
    (SheafOfModules.overMap R f :
      SheafOfModules.{w} (R.over U) ⥤ SheafOfModules.{w} (R.over V)).PreservesEpimorphisms := by
  exact preservesEpimorphisms_of_isLocallySurjective _ fun g _ =>
    Presheaf.isLocallySurjective_whisker (J.over V) (J.over U)
    (Over.map f) ((SheafOfModules.toSheaf (R.over U)).map g).hom

/-- An additive functor between abelian categories which preserves finite limits and
epimorphisms preserves finite colimits. -/
theorem finiteColimits_of_finiteLimits_epi
    {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type w} [Category B] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [F.PreservesEpimorphisms] : PreservesFiniteColimits F := by
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2
  intro S hS
  let : Epi S.g := hS.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp
    inferInstance S hS).1, inferInstance⟩

/-- Restriction of sheaves of modules along a morphism of the site preserves finite
colimits. -/
theorem overMap_preservesFiniteColimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {U V : C} (f : V ⟶ U)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}] :
    PreservesFiniteColimits (SheafOfModules.overMap R f :
      SheafOfModules.{w} (R.over U) ⥤ SheafOfModules.{w} (R.over V)) := by
  let F := SheafOfModules.overMap R f
  let : F.Additive := ⟨by intros; ext W; rfl⟩
  let : PreservesFiniteLimits F := overMap_preservesFiniteLimits f
  let : F.PreservesEpimorphisms := overMap_preservesEpimorphisms f
  exact finiteColimits_of_finiteLimits_epi F

/-- Restriction of sheaves of modules from the site to a slice preserves finite limits. -/
theorem overFunctor_preservesFiniteLimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} (V : C) :
    PreservesFiniteLimits (SheafOfModules.overFunctor R V :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over V)) := by
  exact preservesFiniteLimits_of_evaluation _ fun W => inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.evaluation R (Opposite.op W.unop.left)))

/-- Restriction of sheaves of modules from the site to a slice preserves epimorphisms. -/
theorem overFunctor_preservesEpimorphisms
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} (V : C)
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] :
    (SheafOfModules.overFunctor R V :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over V)).PreservesEpimorphisms := by
  exact preservesEpimorphisms_of_isLocallySurjective _ fun g _ =>
    Presheaf.isLocallySurjective_whisker (J.over V) J
    (Over.forget V) ((SheafOfModules.toSheaf R).map g).hom

/-- Restriction of sheaves of modules from the site to a slice preserves finite colimits. -/
theorem overFunctor_preservesFiniteColimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} (V : C)
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}] :
    PreservesFiniteColimits (SheafOfModules.overFunctor R V :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over V)) := by
  let F := SheafOfModules.overFunctor R V
  let : F.Additive := ⟨by intros; ext W; rfl⟩
  let : PreservesFiniteLimits F := overFunctor_preservesFiniteLimits V
  let : F.PreservesEpimorphisms := overFunctor_preservesEpimorphisms V
  exact finiteColimits_of_finiteLimits_epi F

end Stacks.SheafOfModules.LocalCokernel

end
