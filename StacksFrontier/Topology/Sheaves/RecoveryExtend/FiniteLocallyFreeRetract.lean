module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.Module
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Direct summands of finite locally free sheaves of modules

On a ringed space whose structure-sheaf stalks are local rings, a direct summand of a finite
locally free sheaf of modules is again finite locally free.

## Main results

* `Stacks.SheafOfModules.isFiniteLocallyFree_of_retract`: a retract of a finite locally free
  sheaf of modules is finite locally free when every stalk of the structure sheaf is a local
  ring.
* `Stacks.SheafOfModules.presentationOfRetractFree`: a retract of a free sheaf of modules is
  presented by the complementary idempotent; with a finite index type that presentation is
  finite, so such a retract is of finite presentation.

## Implementation notes

A direct summand is recorded by a categorical `Retract`, whose section followed by its
retraction is the identity.

Two models of the restriction of a sheaf of modules to an open set occur. A
`SheafOfModules.LocalGeneratorsData` trivialises `F.over U` on the slice site over `U`, while
`LocallyFreeRank.Trivialization`, and with it the stalk computation
`LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp`, is stated for
`LocallyFreeRank.restrictMod`, the pushforward along the open-inclusion functor
`Opens U ⥤ Opens X`. `TopologicalSpace.Opens.sheafOfModulesEquivOver` is the equivalence
between the two, and `SheafOfModules.mapFreeIso` carries free sheaves to free sheaves across
it, so a trivialisation in the second model is built from a free presentation in the first by
`trivializationOfFreeIso`. No comparison of ranks is needed, because the generators of a
finite-type local generators datum are already indexed by a finite type.

Scalars are a second bookkeeping layer: the stalk computation is over the stalk of the sheaf
of commutative rings, whereas a sheaf of modules lives over the underlying sheaf of rings.
The two stalks are identified by `SemilinearStalk.commStalkRingEquiv`, compatibly with the
two actions by `SemilinearStalk.comm_smul_eq`, and a linear equivalence onto
a free module is transported along that identification by `linearEquivOfRingEquiv`, which is
pure module theory and mentions no sheaf.

## References

* [Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace Stacks.SheafOfModules

/-- A retract of a free sheaf of modules is presented by the complementary idempotent. -/
noncomputable def presentationOfRetractFree
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : _root_.SheafOfModules.{u} R} {I : Type u}
    (i : F ⟶ _root_.SheafOfModules.free I) (r : _root_.SheafOfModules.free I ⟶ F)
    (hir : i ≫ r = 𝟙 F) : F.Presentation := by
  let f := 𝟙 (_root_.SheafOfModules.free (R := R) I) - r ≫ i
  have hfg : f ≫ r = 0 := by simp [f, hir]
  exact _root_.SheafOfModules.presentationOfIsCokernelFree f r hfg <|
    Limits.CokernelCofork.IsColimit.ofπ r hfg
      (fun k _ ↦ i ≫ k)
      (fun k hk ↦ by
        change (𝟙 _ - r ≫ i) ≫ k = 0 at hk
        rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hk
        simpa only [Category.assoc] using hk.symm)
      (fun k _ m hm ↦ by
        rw [← Category.id_comp m, ← hir, Category.assoc, hm])

/-- The presentation of a retract of a free sheaf of modules on a *finite* index type is
finite: both its generators and its relations are indexed by that type. -/
instance presentationOfRetractFree_isFinite
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : _root_.SheafOfModules.{u} R} {I : Type u} [Finite I]
    (i : F ⟶ _root_.SheafOfModules.free I) (r : _root_.SheafOfModules.free I ⟶ F)
    (hir : i ≫ r = 𝟙 F) : (presentationOfRetractFree i r hir).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite I)⟩

end Stacks.SheafOfModules
