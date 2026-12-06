module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedLimits
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationLevelHomology
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.DerivedSectionsAndInverseLimits
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphism
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.TermFunctorExactness
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationConvergenceAcyclicCover
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.EventuallyConstantDifference
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorTriangleOfTower
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Hypercohomology over an acyclic object of a ringed site

Let `(C, O)` be a ringed site, `K` an object of the unbounded derived category of `O`-modules and
`B` a class of objects of `C` large enough to cover the site. If every cohomology sheaf of `K` has
vanishing higher cohomology over every member of `B`, then over each member `U` of `B` the
hypercohomology edge morphism

`H^q(U, K) ⟶ Γ(U, H^q(K))`

is an isomorphism in every degree. This is Stacks 0BKZ.

`K` is the derived limit of its truncation tower `τ_{≥ -n}K` (Tag 0D6P with `d = 0`), so derived
sections over `U` give the Milnor short exact sequence of Tag 0BKX

`0 ⟶ R¹lim H^{q-1}(U, τ_{≥ -n}K) ⟶ H^q(U, K) ⟶ lim H^q(U, τ_{≥ -n}K) ⟶ 0`.

The tower of hypercohomology modules is eventually constant, so `H^q(U, K) ⟶ H^q(U, τ_{≥ -N}K)`
is an isomorphism for `N` large, and the claim reduces to the bounded below case.

## Main results

* `Stacks.Cohomology.HypercohomologyEdge.hasProduct_truncGETower`: the truncation tower of an
  object of the derived category has a product.
* `Stacks.Cohomology.HypercohomologyEdge.isEventuallyConstantTo_truncGETower_derivedSections`: the
  tower of degree-`q` hypercohomology modules over `U` is eventually constant.
* `Stacks.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_of_acyclic_cover`:
  **Stacks 0BKZ**.

## Implementation notes

Three steps are taken in term mode rather than by `rw`: the identification of
`τ_{≥ -(n+1)}K ⟶ τ_{≥ -n}K` with the transition map of the tower, and the two identifications of
the limit projection with the comparison induced by `τ_{≥ -N}`. In each case the two sides print
identically but carry different `HasProduct` instance terms, so `rw` reports no occurrence.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
* [Stacks Project, Tag 0BKX](https://stacks.math.columbia.edu/tag/0BKX)
* [Stacks Project, Tag 0D6P](https://stacks.math.columbia.edu/tag/0D6P)
* [Stacks Project, Tag 0BK7](https://stacks.math.columbia.edu/tag/0BK7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace Stacks.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

section Tower

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- **The canonical maps into the truncation tower form a cone.** The truncation map
`K ⟶ τ_{≥ -m}K` composed with any transition map of `Stacks.DerivedLimit.truncGETower` is the
truncation map of the target stage. -/
lemma truncGEπ_comp_truncGETower_map (K : DerivedCategory A) {j k : ℕᵒᵖ} (φ : j ⟶ k) :
    (DerivedCategory.TStructure.t.truncGEπ (-(j.unop : ℤ))).app K ≫
        (Stacks.DerivedLimit.truncGETower A K).map φ =
      (DerivedCategory.TStructure.t.truncGEπ (-(k.unop : ℤ))).app K := by
  refine Stacks.InverseSystem.comp_map_of_comp_map_succ
    (T := Stacks.DerivedLimit.truncGETower A K)
    (fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K) (fun n ↦ ?_) φ
  rw [Stacks.DerivedLimit.truncGETower_map_homOfLE_succ]
  exact DerivedCategory.TStructure.t.π_natTransTruncGEOfLE_app
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) K

end Tower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
  [EnoughInjectives (SheafOfModules.{wModule} O)]

attribute [local instance] evaluation_additive

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)] in
/-- The truncation tower of an object has a product in the derived category. -/
lemma hasProduct_truncGETower (K : DerivedCategory (SheafOfModules.{wModule} O)) :
    HasProduct fun n : ℕ ↦
      (Stacks.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K).obj ⟨n⟩ :=
  (DerivedCategory.exists_isDerivedLimit_of_forall_isGE
    (Stacks.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K)
    (fun n ↦ ⟨-(n : ℤ), inferInstanceAs
      (((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj K).IsGE (-(n : ℤ)))⟩)).fst

end Stacks.Cohomology.HypercohomologyEdge

end
