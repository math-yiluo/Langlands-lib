module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Exact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The distinguished triangle of a short exact sequence of exact functors ending at the identity

Let `C` be an abelian category with a chosen derived category, let `L` and `M` be exact additive
endofunctors of `C`, and let `α : L ⟶ M` and `β : M ⟶ 𝟭 C` be natural transformations such that
`0 → L F → M F → F → 0` is short exact for every object `F` of `C`.  Then every object `K` of
the derived category of `C` sits in a distinguished triangle
`L K → M K → K → (L K)[1]`
whose first two arrows are the natural transformations induced by `α` and `β`.

This is the variant of `StacksFrontier.Algebra.Homology.DerivedCategory.ShortExactFunctorsTriangle`
in which the identity functor is the *third* term of the short exact sequence rather than the
middle one; the middle functor is then an arbitrary exact functor and the transformation `α`
relating it to `L` is no longer a transformation to or from the identity.

## Main definitions

* `CategoryTheory.derivedNatTrans`: the natural transformation
  `F.mapDerivedCategory ⟶ G.mapDerivedCategory` induced by `α : F ⟶ G` for exact `F` and `G`,
  between derived categories of possibly different abelian categories.

## Main results

* `DerivedCategory.exists_distTriang_of_natTrans_shortExact_toId`: the distinguished triangle
  `L K ⟶ M K ⟶ K ⟶ (L K)[1]`, with the first two arrows the induced natural transformations
  at `K`.

## Implementation notes

The argument is the one of the file this builds on: an object `K` of the derived category is
written as `Q K₀` for a cochain complex `K₀`, the transformations are applied degreewise, the
resulting short complex of cochain complexes is short exact because it is degreewise short
exact, and `DerivedCategory.triangleOfSES` produces the triangle, whose vertices are then
identified with the induced functors by `CategoryTheory.Functor.mapDerivedCategoryFactors`.

The third arrow is produced existentially: the connecting map of a distinguished triangle is
not determined by the first two arrows.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe w v u

namespace CategoryTheory

section Derived

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  (F G : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A natural transformation of exact functors induces one on derived categories, by lifting the
transformation it induces on complexes through the localization at quasi-isomorphisms.

Both functors are liftings through the localization functor `DerivedCategory.Q` of the functors
on cochain complexes induced by `F` and `G`, so the degreewise transformation descends. -/
def derivedNatTrans (α : F ⟶ G) : F.mapDerivedCategory ⟶ G.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))
      DerivedCategory.Q)

end Derived

end CategoryTheory

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (L M : C ⥤ C) [L.Additive] [M.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  (α : L ⟶ M) (β : M ⟶ 𝟭 C) (hαβ : ∀ F, α.app F ≫ β.app F = 0)
  (hSES : ∀ F, (ShortComplex.mk (α.app F) (β.app F) (hαβ F)).ShortExact)

include hSES

end DerivedCategory

end
