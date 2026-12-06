module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
public import StacksFrontier.RingTheory.OrderOfVanishing.Norm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Transporting stalks, function fields and orders of vanishing

This file proves transport lemmas for stalks, function fields and orders of vanishing.

* The identification of a stalk at a point with the stalk at an equal point is compatible with
  germs, residue fields and the stalk map of a morphism, and Mathlib's
  `TopCat.Presheaf.stalkCongr` agrees with the `eqToHom` of the equality
  (`Stacks.Chow.eqToHom_stalkCongr`).
* A dominant morphism of integral schemes that is an isomorphism on local rings, an open immersion
  for instance, identifies the function fields and, where it preserves codimension, the orders of
  vanishing. The residue degree of a morphism is unchanged by precomposition or postcomposition
  with an open immersion.
* `Ring.ord`, `Ring.ordFrac` and `ordInt` are invariant under ring isomorphisms.

## Main results

* `Stacks.Chow.dominantFunctionFieldMap_comp` — the function-field map of a dominant morphism of
  integral schemes is functorial.
* `Stacks.Chow.functionFieldEquiv_of_isIso_stalkMap`,
  `Stacks.Chow.functionFieldEquiv_openImmersion` — a dominant morphism of integral schemes that is
  an isomorphism on the local ring at the generic point, an open immersion in particular,
  identifies the function fields.
* `Stacks.Chow.ord_dominantFunctionFieldMap_of_isIso_stalkMap`,
  `Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion` — the order of vanishing depends
  only on the local ring, so it is in particular local.
* `Stacks.Chow.residueDegree_comp_of_bijective_residueFieldMap`,
  `Stacks.Chow.residueDegree_of_bijective_residueFieldMap_comp`,
  `Stacks.Chow.residueDegree_comp_isOpenImmersion`,
  `Stacks.Chow.residueDegree_isOpenImmersion_comp`,
  `Stacks.Chow.residueDegree_morphismRestrict` — the residue degree does not see a factor that is
  bijective on residue fields, so it is in particular local.
* `Stacks.Chow.ordFrac_congr` — `Ring.ordFrac` is invariant under a compatible pair of ring
  isomorphisms, hence so is `ordInt` (`Stacks.Chow.ordInt_congr`).
* `Stacks.Chow.ord_eq_ordInt` — the order of vanishing of a scheme at a point of codimension one
  is the `ordInt` of its stalk.

## References

* [Stacks Project, Tag 02RT](https://stacks.math.columbia.edu/tag/02RT)
* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace Stacks.Chow

/-! ### Stalks at equal points -/

/-- The `eqToHom` of an equality of stalks is the inverse of Mathlib's stalk congruence. -/
theorem eqToHom_stalkCongr {X : TopCat} (F : TopCat.Presheaf CommRingCat X) {x y : X}
    (h : x = y) :
    eqToHom (congrArg F.stalk h) = (F.stalkCongr (Inseparable.of_eq h.symm)).inv := by
  cases h
  simp

/-- The inverse of the stalk congruence of an equality is the forward map of the reversed
equality. -/
theorem stalkCongr_inv_hom {T : TopCat.{u}} (F : T.Presheaf CommRingCat.{u}) {x y : T}
    (h : x = y) :
    (F.stalkCongr (Inseparable.of_eq h)).inv = (F.stalkCongr (Inseparable.of_eq h.symm)).hom := by
  cases h
  rfl

/-- Transporting the stalk map of a morphism along an equality of its target point is
precomposition with the stalk congruence. -/
theorem stalkMap_cast_target {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) {y : Y} (h : f.base x = y) :
    h ▸ f.stalkMap x =
      (Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ f.stalkMap x := by
  cases h
  simp

/-! ### Functoriality of the function-field map -/

/-! ### Morphisms that are isomorphisms on local rings -/

/-! ### Open immersions -/

/-! ### Invariance of the order of vanishing -/

/-! ### Germs and the function field -/

end Stacks.Chow

end
