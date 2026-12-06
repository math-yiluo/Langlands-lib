module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
public import Mathlib.Topology.SeparatedMap
public import StacksFrontier.CategoryTheory.Abelian.InjectiveResolution.DescHomotopy
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.FlasqueSoft
public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.DerivedSectionsOfAPushforward
public import StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.CohomologyOnACofilteredLimit
public import StacksFrontier.Topology.Sheaves.RingedSpace.ModulePullbackStalkAdjunction
public import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.SubsetSectionsOfCoeff
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.FlatBaseChange
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.ComparisonAndDegreeZero
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp
public import StacksFrontier.Topology.Sheaves.Modules.Colimits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Proper base change in topology

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces which is closed and separated, and
let `y` be a point of `Y` whose fibre `f⁻¹(y)` is quasi-compact. This file proves
[Stacks, Tag 09V5]: for every bounded below complex `E` of `𝒪_X`-modules the canonical
base-change morphism

`(Rf_* E)_y ⟶ RΓ(f⁻¹(y), E|_{f⁻¹(y)})`

of [Stacks, Tag 02N7] is an isomorphism in the bounded below derived category of
`𝒪_{Y,y}`-modules, naturally in `E`.

## Main definitions

* `Stacks.Cohomology.ProperBaseChange.constMapSections`: for a morphism `k` of ringed spaces
  whose underlying map is constant with value `y`, global sections on the source as modules over
  `𝒪_{Y,y}`.
* `Stacks.Cohomology.ProperBaseChange.constMapStalkSections`: the comparison from the stalk at
  `y` of a direct image along such a `k` to those global sections.
* `Stacks.Cohomology.ProperBaseChange.fiberSections`: sections on the fibre `f⁻¹(y)` as modules
  over `𝒪_{Y,y}`.
* `Stacks.Cohomology.ProperBaseChange.fiberRestrictionMap`: the underived comparison
  `f_* ⋙ (-)_y ⟶ (-)|_{f⁻¹(y)} ⋙ Γ(f⁻¹(y), -)`.
* `Stacks.Cohomology.ProperBaseChange.properBaseChangeMap`: its descent to bounded below derived
  categories, the base-change morphism of [Stacks, Tag 02N7] for the fibre square.

## Main results

* `Stacks.Cohomology.ProperBaseChange.fiberRestrictionMap_germ`: the underived comparison sends
  the germ at `y` of a section over `f⁻¹(V)` to its restriction to the fibre.
* `Stacks.Cohomology.ProperBaseChange.isIso_fiberRestrictionMap_app`: the underived comparison is
  an isomorphism, which is the degree-zero case.
* `Stacks.Cohomology.ProperBaseChange.fiberSections_rightAcyclic`: sections on the fibre are
  acyclic on the restriction of an injective sheaf of modules.
* `Stacks.Cohomology.ProperBaseChange.isIso_properBaseChangeMap`: the base-change morphism
  `(Rf_* E)_y ⟶ RΓ(f⁻¹(y), E|_{f⁻¹(y)})` is an isomorphism, [Stacks, Tag 09V5].

## References

* [Stacks Project, Tag 09V5](https://stacks.math.columbia.edu/tag/09V5)
* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 02N7](https://stacks.math.columbia.edu/tag/02N7)
* [Stacks Project, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open AlgebraicGeometry RingedSpaceModuleAdjunction

namespace Stacks.Cohomology.ProperBaseChange

universe u

noncomputable section

/-! ### Direct image along a constant map -/

section ConstMap

variable {X Y : RingedSpace.{u, u}} (k : X ⟶ Y) (y : Y) (hy : ∀ z : X, k.hom.base z = y)

end ConstMap

/-! ### The fibre of a morphism at a point -/

section Fiber

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (y : Y)

end Fiber

/-! ### Exactness of sections on the source of a constant map -/

section Exactness

variable {X Y : RingedSpace.{u, u}} (k : X ⟶ Y) (y : Y) (hy : ∀ z : X, k.hom.base z = y)

end Exactness

/-! ### The comparison on bounded below derived categories -/

section Derived

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (y : Y)

end Derived

/-! ### Invertibility of a descended base-change morphism -/

section Criterion

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- A transformation which is invertible on every term of a bounded below complex is invertible
after applying it degreewise on the bounded below homotopy category. -/
theorem isIso_mapPlus_app_of_components
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (E H : A ⥤ B) [E.Additive] [H.Additive] (τ : E ⟶ H)
    {K : HomotopyCategory.Plus A}
    (hτ : ∀ n : ℤ, IsIso (τ.app (K.obj.as.X n))) :
    IsIso ((Stacks.Cohomology.BaseChange.mapPlus τ).app K) := by
  have : ∀ n : ℤ, IsIso (((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
      K.obj.as).f n) := hτ
  have hcomplex : IsIso ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K.obj.as) :=
    HomologicalComplex.Hom.isIso_of_components _
  have hhom : IsIso ((τ.mapHomotopyCategory (ComplexShape.up ℤ)).app K.obj) := by
    change IsIso ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
      ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K.obj.as))
    infer_instance
  have : IsIso ((HomotopyCategory.Plus.ι B).map
    ((Stacks.Cohomology.BaseChange.mapPlus τ).app K)) := hhom
  exact isIso_of_reflects_iso _ (HomotopyCategory.Plus.ι B)

/-- **A descended base-change morphism is invertible when the underived comparison is invertible
at every injective object and the lower-right functor is acyclic on the images of injectives.** -/
theorem isIso_baseChangeDerived
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
    (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
    [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
    (τ : F ⋙ G ⟶ G' ⋙ F') (hτ : ∀ M : A, Injective M → IsIso (τ.app M))
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
    [IsIso G'.rightDerivedFunctorPlusUnith]
    (hacyclic : ∀ M : A, Injective M → F'.stacksRightAcyclic (G'.obj M)) :
    IsIso (Stacks.Cohomology.BaseChange.derived F F' G G' τ e) := by
  have hK (K : HomotopyCategory.Plus A) (hinj : ∀ n, Injective (K.obj.as.X n)) :
      IsIso ((Stacks.Cohomology.BaseChange.onHomotopy F F' G G' τ e).app K) := by
    have : IsIso ((Stacks.Cohomology.BaseChange.mapPlus τ).app K) :=
      isIso_mapPlus_app_of_components _ _ τ (fun n => hτ _ (hinj n))
    have htot : IsIso (((F'.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
          (G'.mapHomotopyCategoryPlus.obj K)) :=
      Functor.isIso_totalRightDerivedUnit_app_of_rightAcyclic F'
        (G'.mapHomotopyCategoryPlus.obj K).obj.as
        ((HomotopyCategory.plus_quotient_obj_iff _).1
          (G'.mapHomotopyCategoryPlus.obj K).property)
        (fun n => hacyclic (K.obj.as.X n) (hinj n))
    have : IsIso (F'.rightDerivedFunctorPlusUnith.app
        (G'.mapHomotopyCategoryPlus.obj K)) := by
      rw [← Functor.rightDerived_fac_app _
        ((F'.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
          DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))
        (HomotopyCategory.Plus.quasiIso C) F'.rightDerivedFunctorPlus
        F'.rightDerivedFunctorPlusUnith]
      have : IsIso (Functor.rightDerivedDesc _
          ((F'.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
            DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))
          (HomotopyCategory.Plus.quasiIso C) F'.rightDerivedFunctorPlus
            F'.rightDerivedFunctorPlusUnith) :=
        (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 inferInstance
      infer_instance
    dsimp only [Stacks.Cohomology.BaseChange.onHomotopy, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    infer_instance
  unfold Stacks.Cohomology.BaseChange.derived
  rw [← Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc,
    (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_iff_isIso]
  exact fun K => hK _ (fun _ => inferInstance)

end Criterion

/-! ### Acyclicity of sections on the fibre, and the theorem -/

section Acyclicity

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (y : Y)

end Acyclicity

end

end Stacks.Cohomology.ProperBaseChange

end
