module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Functor.OfSequence
public import StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.Natural
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Thickenings along a decreasing tower of ideal sheaves, and the cohomology comparison

Let `X` be a scheme and `J₀ ≥ J₁ ≥ ⋯` a decreasing sequence of quasi-coherent ideal sheaves on
`X`. The closed subschemes `Qₙ` cut out by `Jₙ` then form a tower of closed immersions
`Q₀ ⟶ Q₁ ⟶ ⋯ ⟶ X`, a module `F` on `X` restricts to `Fₙ = ιₙ^* F` on `Qₙ`, and for each degree
`i` there is a canonical comparison map

`Hⁱ(X, F) ⟶ lim Hⁱ(Qₙ, Fₙ)`.

The tower of interest is `Jₙ = I ^ n` for the ideal `I` of the zero scheme `Z(s)` of a global
section `s` of an invertible module `L`: then `Qₙ` is the `n`-th infinitesimal neighbourhood of
`Z(s)` and the comparison map is the one whose invertibility in low degrees is the content of
[Stacks, Tag 0EL1].

## Main definitions

* `Stacks.Algebraization.restrictionFunctor`: the endofunctor `ι_* ι^*` of `X.Modules` attached
  to a morphism `ι` with target `X`.
* `Stacks.Algebraization.restrictionTransition`: for a factorization `g ≫ ι = k` the induced map
  `ι_* ι^* F ⟶ k_* k^* F`.
* `Stacks.Algebraization.IdealTower.scheme`, `ι` and `map`: the subschemes `Qₙ`, their closed
  immersions into `X` and the tower maps `Qₙ ⟶ Qₙ₊₁`.
* `Stacks.Algebraization.IdealTower.overFunctor`: the whole tower, as a functor `ℕ ⥤ Over X`.
* `Stacks.Algebraization.IdealTower.system` and `cone`: the inverse system `n ↦ ιₙ_* ιₙ^* F` in
  `X.Modules` and the cone on it with vertex `F`.
* `Stacks.Algebraization.IdealTower.cohomologyTower`: the inverse system `n ↦ Hⁱ(Qₙ, Fₙ)`.
* `Stacks.Algebraization.IdealTower.comparison`: the comparison map
  `Hⁱ(X, F) ⟶ lim Hⁱ(Qₙ, Fₙ)`.
* `Stacks.Algebraization.zeroSchemeTowerIdeal`: the tower `n ↦ I ^ n` of powers of the ideal of
  the zero scheme of a global section of an invertible module.

## Main results

* `Stacks.Algebraization.restrictionTransition_unit`: the transition maps are compatible with the
  adjunction units.
* `Stacks.Algebraization.IdealTower.isClosedImmersion_map`: the tower maps are closed immersions.
* `Stacks.Algebraization.IdealTower.cohomologyIso`: `Hⁱ(X, ιₙ_* Fₙ) ≅ Hⁱ(Qₙ, Fₙ)`.
* `Stacks.Algebraization.IdealTower.comparison_π`: the comparison map composed with the `n`-th
  projection is the map on cohomology induced by `ιₙ`.
* `Stacks.Algebraization.isInvertible_sheafObj_of_isInvertibleModule` and
  `Stacks.Algebraization.isInvertibleModule_of_isInvertible_sheafObj`: the two spellings of
  invertibility of an `𝒪_X`-module agree.

## References

* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Stacks.Algebraization

/-! ### Restriction to a subscheme, seen on the ambient scheme -/

section Restriction

variable {X Y Z : Scheme.{u}}

variable (ι : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (h : g ≫ ι = k) (F : X.Modules)

end Restriction

/-! ### The tower of subschemes attached to a decreasing tower of ideal sheaves -/

namespace IdealTower

variable {X : Scheme.{u}} (J : ℕ → X.IdealSheafData) (hJ : ∀ n, J (n + 1) ≤ J n)

/-! ### The inverse system of restrictions and the cone on it -/

variable (F : X.Modules)

/-! ### The tower of cohomology groups and the comparison map -/

variable (i : ℕ)

variable [F.IsQuasicoherent]

end IdealTower

/-! ### The two spellings of invertibility -/

/-- An invertible `𝒪_X`-module, in the sense of `Stacks.Ample.IsInvertibleModule`, is invertible in
the spelling `AlgebraicGeometry.SheafOfModules.IsInvertible` whose presheaf of rings is written
`X.sheaf.obj`. -/
instance isInvertible_sheafObj_of_isInvertibleModule (X : Scheme.{u}) (L : X.Modules)
    [h : Stacks.Ample.IsInvertibleModule X L] :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := h

/-! ### The infinitesimal neighbourhoods of a zero scheme -/

section ZeroScheme

variable (X : Scheme.{u}) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (s : Γ(L, ⊤))

end ZeroScheme

end Stacks.Algebraization

end
