module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionComparisonIso
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
public import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.PushforwardOfAnInjective
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived sections and pushforward

For a morphism of ringed spaces, derived sections over an open commute with derived
pushforward after restricting scalars along the induced map on sections of the structure
sheaves.

## Main definitions

* `sectionsRestrictionIso` identifies sections of a pushforward with sections on the inverse
  image by the identity on sections.
* `rightDerivedSectionsRestrictionIso` is the natural isomorphism expressing the commutative
  square of bounded-below derived categories.

## Main results

* `rightDerivedSectionsRestrictionIso_hom_app` characterizes the isomorphism by compatibility
  with the derived-functor units and the identity on underived sections.

## Implementation notes

An open `V` of the target is sent by `opensMap f` to its inverse image in the source.
`rightDerivedSectionsRestrictionIso` gives the general square; taking `V = ⊤` gives the
global-sections square. Its characterization uses the homotopy-category units, so it applies
to every bounded-below complex, in particular to every injective resolution.

Both vertical arrows of the square are the right derived functors of the corresponding
underived functors, with their canonical comparisons, rather than arbitrary isomorphic
functors. The square is assembled from two instances of [Stacks, Tag 015M]
(`CategoryTheory.Functor.isIso_iff_rightAcyclic_obj_injective`), one for each of the two
composites. Along the top and right side the acyclicity input is that restriction of scalars
is exact, so that every module is right acyclic for it (`rightAcyclic_restrictScalars`);
along the left and bottom side it is that the pushforward of an injective module has acyclic
sections, which is part (2) of [Stacks, Tag 01EX]
(`Stacks.Cohomology.PushforwardAcyclic.pushforward_injective_rightAcyclic`). The two
canonical isomorphisms have for sources the right derived functors of the two underived
composites, which agree only up to the isomorphism `sectionsRestrictionIso` between them, so
the middle of the square is the isomorphism of right derived functors that it induces
(`CategoryTheory.Functor.rightDerivedNatIso`).

`squareIso` and `squareIso_hom_app` record this assembly for an arbitrary commutative square
of additive functors, and the two results about ringed spaces are the instance of it at hand.
Stating the assembly abstractly is also what keeps the file free of compiler options: the
concrete statements name the four functors directly rather than through local `let`
abbreviations, so that typechecking them needs no definitional unfolding of the pushforward
of the structure sheaf — the source of restriction of scalars is
`Γ(V, (opensMap f)_* 𝒪_X)`, and that it is `Γ(f⁻¹V, 𝒪_X)` is true by unfolding
`Functor.sheafPushforwardContinuous`, which instance search does not do.

## References

* [Stacks Project, Tag 01EZ](https://stacks.math.columbia.edu/tag/01EZ)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
* [Stacks Project, Tag 05T8](https://stacks.math.columbia.edu/tag/05T8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Stacks.Cohomology.DerivedPushforwardSections

attribute [local instance] HasDerivedCategory.standard

/-! ### The canonical comparison for a composite of right derived functors -/

section Composition

-- As in `StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors`:
-- this section mentions `Functor.rightDerivedFunctorPlus` throughout, so the cheap instance
-- that gets pointwise right derivability from `EnoughInjectives` is given precedence over the
-- one that would embark on proving termwise injectivity of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
  [EnoughInjectives A] [EnoughInjectives B]

-- The canonical comparison itself is `CategoryTheory.Functor.rightDerivedFunctorPlusComp`
-- ([Stacks, Tag 05T2]), with its unit `Functor.rightComparisonUnit` and its characterising
-- factorizations `Functor.rightDerivedFunctorPlusComp_fac` and
-- `Functor.rightDerivedFunctorPlusComp_fac_app`, none of which needs an acyclicity hypothesis.
-- What this section adds is its invertibility under `hFG` ([Stacks, Tag 015M]), which is a
-- weaker hypothesis than the `F.PreservesInjectiveObjects` that
-- `Functor.isIso_rightDerivedFunctorPlusComp` and `Functor.rightDerivedFunctorPlusCompIso`
-- are stated under.

variable (hFG : ∀ I : A, Injective I → G.stacksRightAcyclic (F.obj I))

include hFG in
/-- **[Stacks, Tag 015M].** If `F` carries the injective objects of `𝒜` to objects that are
right acyclic for `G`, the canonical map `R(G ∘ F) ⟶ RG ∘ RF` of [Stacks, Tag 05T2],
`CategoryTheory.Functor.rightDerivedFunctorPlusComp`, is an isomorphism. This is the direction
of the criterion `CategoryTheory.Functor.isIso_iff_rightAcyclic_obj_injective` complementary to
`CategoryTheory.Functor.isIso_rightDerivedFunctorPlusComp`, which draws the same conclusion
from the stronger hypothesis that `F` preserve injective objects. -/
theorem isIso_compComparison : IsIso (Functor.rightDerivedFunctorPlusComp F G) :=
  (Functor.isIso_iff_rightAcyclic_obj_injective F G _
    (Functor.rightDerivedFunctorPlusComp_fac F G)).2 hFG

/-- The canonical isomorphism `R(G ∘ F) ≅ RG ∘ RF` of [Stacks, Tag 015M], under the
acyclicity hypothesis `hFG`. Its `hom` is the canonical map of [Stacks, Tag 05T2], so it is
the same isomorphism as `CategoryTheory.Functor.rightDerivedFunctorPlusCompIso` wherever the
stronger hypothesis `F.PreservesInjectiveObjects` of that one holds as well. -/
noncomputable def compIso :
    (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  haveI := isIso_compComparison F G hFG
  asIso (Functor.rightDerivedFunctorPlusComp F G)

end Composition

/-! ### The derived square attached to a commutative square of additive functors -/

section Square

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F₁ : A ⥤ B) (G₁ : B ⥤ D) (F₂ : A ⥤ C) (G₂ : C ⥤ D)
  [F₁.Additive] [G₁.Additive] [F₂.Additive] [G₂.Additive]
  (e : F₁ ⋙ G₁ ≅ F₂ ⋙ G₂)

variable (h₁ : ∀ I : A, Injective I → G₁.stacksRightAcyclic (F₁.obj I))
  (h₂ : ∀ I : A, Injective I → G₂.stacksRightAcyclic (F₂.obj I))

end Square

/-! ### Restriction of scalars is exact -/

section RestrictScalars

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

end RestrictScalars

/-! ### Additivity of the pushforward of modules -/

section PushforwardAdditive

attribute [local instance] Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

end PushforwardAdditive

/-! ### Derived sections and pushforward for a morphism of ringed spaces -/

section RingedSpace

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Seated from `PushforwardOfAnInjective`, not restated; inside this section, since a local
-- attribute reverts at its `end`. The `Abelian` one is a memoising shortcut: without it the goal
-- inside the `HasRightDerivedFunctor` elaboration exhausts its 20000-heartbeat budget.
attribute [local instance]
  Stacks.Cohomology.PushforwardAcyclic.sheafOfModules_abelian

/-- Sections of a pushforward are sections on the inverse image, with scalars restricted
along the structure morphism. The identification is the identity on sections. -/
@[simps! hom_app inv_app]
noncomputable def sectionsRestrictionIso
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    SheafOfModules.evaluation (structureSheafRing X)
          (op ((RingedSpaceModuleAdjunction.opensMap f).obj V)) ⋙
        ModuleCat.restrictScalars
          ((RingedSpaceModuleAdjunction.structureSheafHom f).hom.app (op V)).hom
      ≅
    RingedSpaceModuleAdjunction.modulePushforward f ⋙
      SheafOfModules.evaluation (structureSheafRing Y) (op V) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- The pushforward of an injective module has right acyclic sections over every open: this
is part (2) of [Stacks, Tag 01EX], in the form the derived square takes as input. -/
theorem rightAcyclic_modulePushforward_obj {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier)
    (I : SheafOfModules.{u} (structureSheafRing X)) (hI : Injective I) :
    (SheafOfModules.evaluation (structureSheafRing Y) (op V)).stacksRightAcyclic
      ((RingedSpaceModuleAdjunction.modulePushforward f).obj I) :=
  have : Injective I := hI
  Stacks.Cohomology.PushforwardAcyclic.pushforward_injective_rightAcyclic f I V

end RingedSpace

end Stacks.Cohomology.DerivedPushforwardSections

end
