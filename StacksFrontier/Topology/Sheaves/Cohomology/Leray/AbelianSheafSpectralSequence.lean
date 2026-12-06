module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory
public import StacksFrontier.Algebra.Homology.MapTotalComplex
public import StacksFrontier.Algebra.Homology.SpectralSequence.DoubleComplex.Convergence
public import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso
public import StacksFrontier.Homology.DerivedIndexing.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Leray spectral sequence of a continuous map, for sheaves of abelian groups

Let `f : X ⟶ Y` be a continuous map of topological spaces and let `K` be an object of
`D⁺(Sh(X, Ab))`. Taking global sections on `X` is taking global sections on `Y` of the direct
image, `Γ(X, -) = Γ(Y, -) ∘ f_*`, and the direct image of a sheaf of abelian groups carries
injective objects to injective objects. The Grothendieck spectral sequence of
[Stacks, Tag 015N] for this composition is a spectral sequence
```
E_2^{p,q} = H^p(Y, R^q f_* K)
```
which is bounded, converges to `H^*(X, K)` and induces a finite filtration on each
`H^n(X, K)`. As in [Stacks, Tag 015N], a spectral sequence converging to `H^*(K)` is presented
through a filtered complex whose spectral sequence it is, with pages the quotients
`Z_r^{p,q}/D_r^{p,q}` of [Stacks, Tag 012M].

The low-degree consequence of such a spectral sequence, the five term exact sequence
```
0 ⟶ E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2,
```
is proved here for an arbitrary first quadrant `E₂` cohomological spectral sequence together
with a finite filtration of its abutment, in the section `FirstQuadrant`.

## Main definitions

* `sectionsFunctor`: the functor of sections over an open subset, `Γ(U, -)`.
* `pushforward`: the direct image `f_*` of sheaves of abelian groups.
* `inverseImage`: the inverse image `f^{-1}` of sheaves of abelian groups, the left adjoint
  of `pushforward`.
* `FirstQuadrantAbutment`: convergence data for a first quadrant `E₂` cohomological spectral
  sequence: a finite decreasing filtration of each term of a graded object, whose graded
  pieces are the terms of the infinity page.
* `FirstQuadrantAbutment.inflation`, `FirstQuadrantAbutment.restriction` and
  `FirstQuadrantAbutment.transgression`: the three edge maps of the five term exact sequence.

## Main results

* `pushforward_preservesInjectiveObjects`: `f_*` carries injective sheaves of abelian groups to
  injective sheaves of abelian groups.
* `rightAcyclic_of_injective`: an injective object is right acyclic for every additive functor.
* `rightAcyclic_pushforward_obj_of_injective`: the hypothesis of [Stacks, Tag 015N] for the
  pair `(f_*, Γ(Y, -))`, that is, `f_*` carries injective sheaves of abelian groups to
  `Γ(Y, -)`-acyclic sheaves.
* `exists_spectralSequence_sectionsFunctor_comp_pushforward`: the Leray spectral sequence
  `H^p(Y, R^q f_* K) ⇒ H^{p+q}(X, K)` for sheaves of abelian groups.
* `FirstQuadrantAbutment.mono_inflation`,
  `FirstQuadrantAbutment.exact_inflation_restriction`,
  `FirstQuadrantAbutment.exact_restriction_d` and
  `FirstQuadrantAbutment.exact_d_transgression`: the five term exact sequence in low degrees
  of a first quadrant `E₂` cohomological spectral sequence.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 015N](https://stacks.math.columbia.edu/tag/015N)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 01EZ](https://stacks.math.columbia.edu/tag/01EZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Stacks.Cohomology.Leray

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Sheaves of abelian groups on a topological space, presented as sheaves for the
open-cover topology on the poset of open subsets. -/
abbrev AbelianSheaf (X : TopCat.{u}) :=
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The functor `Γ(U, -)` of sections of a sheaf of abelian groups over an open subset `U`. -/
noncomputable abbrev sectionsFunctor (X : TopCat.{u}) (U : Opens X) :
    AbelianSheaf X ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)

/-- Taking sections over an open subset is an additive functor. -/
instance sectionsFunctor_additive (X : TopCat.{u}) (U : Opens X) :
    (sectionsFunctor X U).Additive := by
  change (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).Additive
  infer_instance

section

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The direct image `f_*` of sheaves of abelian groups along a continuous map, given on
sections by `(f_*F)(V) = F(f^{-1}V)`. -/
noncomputable abbrev pushforward : AbelianSheaf X ⥤ AbelianSheaf Y :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The inverse image `f^{-1}` of sheaves of abelian groups along a continuous map: the chosen
left adjoint of the direct image. -/
noncomputable abbrev inverseImage : AbelianSheaf Y ⥤ AbelianSheaf X :=
  (Opens.map f).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The adjunction `f^{-1} ⊣ f_*` for sheaves of abelian groups. -/
noncomputable def inverseImagePushforwardAdjunction : inverseImage f ⊣ pushforward f :=
  (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The inverse image of sheaves of abelian groups is left exact. -/
instance preservesFiniteLimits_inverseImage : PreservesFiniteLimits (inverseImage f) :=
  Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat ..

/-- **The direct image of sheaves of abelian groups preserves injective objects.** -/
instance pushforward_preservesInjectiveObjects :
    (pushforward f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (inverseImagePushforwardAdjunction f)

end

/-- **An injective object is right acyclic for every additive functor.** -/
theorem rightAcyclic_of_injective {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    [EnoughInjectives A] (I : A) (hI : Injective I) : F.stacksRightAcyclic I := by
  have : ∀ m : ℤ, Injective (((HomotopyCategory.Plus.singleFunctor A 0).obj I).obj.as.X m) := by
    intro m
    exact inferInstanceAs
      (Injective (((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj I).X m))
  change IsIso _
  infer_instance

section

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

end

section FirstQuadrant

variable {C : Type*} [Category* C] [Abelian C]

namespace FirstQuadrantAbutment

variable {E : CohomologicalSpectralSequenceNat C 2} {H : ℕ → C}

section

variable (E)

end

end FirstQuadrantAbutment

end FirstQuadrant

end Stacks.Cohomology.Leray

end
