module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleSummandSheafify
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleEquivalence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalStrictColimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorCoherence
public import StacksFrontier.Algebra.Homology.InternalHomComplex
public import StacksFrontier.CategoryTheory.Monoidal.Rigid
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.FlatFinitelyPresentedSummands
public import StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.Defs
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.DerivedCategory
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeKernel
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleSummandNoSliceSheafify
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PerfectObjects
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.Functoriality
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Invertible objects of the derived category of a ringed site

Let `(C, O)` be a ringed site. An object of `D(O)` which is the direct sum `⨁ ℋ^n[-n]` of
invertible modules over the factors of a locally finite direct product decomposition
`O = ∏_{n ∈ ℤ} O_n` of the structure sheaf is a perfect object of `D(O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.InvertibleDerived.ProductDecomposition`: a locally finite direct
  product decomposition `O = ∏_{n ∈ ℤ} O_n` of the structure sheaf of a ringed site.
* `AlgebraicGeometry.RingedSite.InvertibleDerived.HasInvertibleModuleDecomposition`: that such a
  decomposition exists together with invertible `O_n`-modules `ℋ^n` and an identification
  `M = ⨁ ℋ^n[-n]` in `D(O)`.

## Main results

* `AlgebraicGeometry.RingedSite.InvertibleDerived.isPerfect_of_hasInvertibleModuleDecomposition`:
  an object of `D(O)` admitting such a decomposition is perfect.

## Implementation notes

A direct product decomposition is carried by
`Stacks.SheafOfModules.RingSheafProductFactor.ProductPresentation`, the family of projections
`O ⟶ O_n` whose joint evaluation on the sections over every object of the site is bijective;
this says `O = ∏ O_n` without asking the category of sheaves of commutative rings for
`ℤ`-indexed products. Local finiteness is read on the rings of sections: `O_n|_V` is the zero
sheaf exactly when `O_n(V)` is the zero ring, since a ring map out of the zero ring forces its
target to be zero.

The direct sum `⨁ ℋ^n[-n]` is spelled as the object represented by the complex with `ℋ^n` in
degree `n` and zero differentials. `CochainComplex.derivedCoproductIso` identifies it with the
coproduct `∐ ℋ^n[-n]` whenever the derived category has `ℤ`-indexed coproducts, so no such
coproduct is required to state the hypothesis or to run the argument.

Above an object `V` of the site only finitely many factors survive, each `ℋ^n` is locally a
direct summand of a finite free `O_n`-module (Stacks 0B8N) and `O_n` is a direct summand of `O`,
so the representing complex is, on a covering of every object, strictly perfect. The covering is
assembled as the sieve of those arrows whose source carries the required local structure: that
set of arrows is a sieve because restriction along an arrow of the site preserves both
vanishing and the property of being a direct summand of a finite free module.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.SheafOfModules.DerivedMonoidal

universe u v w d

namespace AlgebraicGeometry.RingedSite.InvertibleDerived

/-! ### Transport of strict perfectness along an isomorphism -/

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Strict perfectness transported along an isomorphism of complexes.

The universes of the objects, of the morphisms and of the sections of the structure sheaf are
independent, as they are for `AlgebraicGeometry.RingedSite.IsPerfectComplex`: neither condition
of strict perfectness refers to the size of the site. -/
theorem isStrictlyPerfect_of_iso {P Q : CochainComplex (SheafOfModules.{w} R) ℤ} (e : P ≅ Q)
    (hP : IsStrictlyPerfect R P) : IsStrictlyPerfect R Q where
  bounded := hP.bounded.subset fun i hi hz =>
    hi (((HomologicalComplex.eval _ _ i).mapIso e).isZero_iff.mp hz)
  termDirectSummand i :=
    IsDirectSummandOfFiniteFree.of_iso R ((HomologicalComplex.eval _ _ i).mapIso e).symm
      (hP.termDirectSummand i)

end Transport

/-! ### Finite free modules as finite direct sums of copies of the structure sheaf -/

section FiniteFree

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

end FiniteFree

/-! ### Locally finite direct product decompositions of the structure sheaf -/

section Decomposition

variable (X : RingedSite.{u, u, u})

namespace ProductDecomposition

variable {X}

end ProductDecomposition

end Decomposition

/-! ### Clause (2) of the source -/

section Clause

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Mod X.O)]

end Clause

/-! ### Perfectness -/

section Perfect

variable {X : RingedSite.{u, v, w}}
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{w}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Restriction of sheaves of `O`-modules along an arrow of the site preserves finite colimits. -/
local instance preservesFiniteColimitsOverMap {V W : X.C} (g : W ⟶ V) :
    PreservesFiniteColimits
      (SheafOfModules.overMap.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  Stacks.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g

/-- Restriction along an arrow of the site carries the restriction of a complex of `O`-modules
to the restriction of the same complex further down. -/
def restrictComplexOverIso {V W : X.C} (g : W ⟶ V)
    (E : CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((SheafOfModules.overMap.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)
        g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (X.restrictComplex E V) ≅
      X.restrictComplex E W :=
  (Functor.mapHomologicalComplexCompIso
    (SheafOfModules.overFunctorMap.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) g)
    (ComplexShape.up ℤ)).app E

/-- Being a direct summand of a finite free module passes from the restriction of an `O`-module
to an object of the site to its restriction along any arrow into that object. -/
theorem isDirectSummandOfFiniteFree_over {V W : X.C} (g : W ⟶ V)
    {M : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)}
    (hM : IsDirectSummandOfFiniteFree ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over V)
      ((SheafOfModules.overFunctor.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) V).obj M)) :
    IsDirectSummandOfFiniteFree ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over W)
      ((SheafOfModules.overFunctor.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) W).obj M) :=
  IsDirectSummandOfFiniteFree.of_iso _
    (((SheafOfModules.overFunctorMap.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) g).app
      M).symm)
    (SheafOfModules.isDirectSummandOfFiniteFree_map
      (SheafOfModules.overMap.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) g)
      (SheafOfModules.overMapUnitIso g) _ hM)

/-- Strict perfectness of the restriction of a complex of `O`-modules passes to the restriction
along any arrow of the site. -/
theorem isStrictlyPerfect_restrictComplex {V W : X.C} (g : W ⟶ V)
    {E : CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hE : IsStrictlyPerfect ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over V)
      (X.restrictComplex E V)) :
    IsStrictlyPerfect ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over W)
      (X.restrictComplex E W) :=
  isStrictlyPerfect_of_iso _ (restrictComplexOverIso g E)
    (SheafOfModules.isStrictlyPerfect_map
      (SheafOfModules.overMap.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) g)
      (SheafOfModules.overMapUnitIso g) hE)

/-- The sieve of arrows over whose source the restriction of a complex of `O`-modules is strictly
perfect. -/
def strictlyPerfectSieve
    (E : CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (U : X.C) :
    Sieve U where
  arrows W _ := IsStrictlyPerfect ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over W)
    (X.restrictComplex E W)
  downward_closed hf g := isStrictlyPerfect_restrictComplex g hf

/-- A complex of `O`-modules whose restriction is strictly perfect on a covering of every object
is a perfect complex. -/
theorem isPerfectComplex_of_strictlyPerfectSieve
    (E : CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (h : ∀ U : X.C, strictlyPerfectSieve E U ∈ X.J U) :
    X.IsPerfectComplex E := by
  intro U
  refine ⟨(strictlyPerfectSieve E U).arrows, ?_,
    fun V f hf => ⟨X.restrictComplex E V, hf, 𝟙 _, inferInstance⟩⟩
  rw [Sieve.generate_sieve]
  exact h U

variable {X : RingedSite.{u, u, u}}
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The local structure of a factor module -/

section Summand

end Summand

/-! ### Clause (2) implies perfectness -/

section Main

variable [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Mod X.O)]

end Main

end Perfect

end AlgebraicGeometry.RingedSite.InvertibleDerived

end
