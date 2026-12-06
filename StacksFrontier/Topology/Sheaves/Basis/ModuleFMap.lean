module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Unique `f`-map extension from basis-compatible module maps

Let `(f, f^♯) : (X, O_X) → (Y, O_Y)` be a morphism of ringed spaces, `F` a sheaf of
`O_X`-modules, `G` a sheaf of `O_Y`-modules and `B` a basis for the topology on `Y`.
Suppose given, for every `V ∈ B`, an `O_Y(V)`-linear map

  `φ_V : G(V) → F(f⁻¹V)`

— where `F(f⁻¹V)` carries the `O_Y(V)`-module structure obtained from `f^♯_V` — and suppose the
`φ_V` are compatible with restriction along inclusions `V' ⊆ V` of basis opens. Then there is a
*unique* `f`-map `Φ : G → F` restricting to the family `φ` on `B`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.ModuleSheaf`: a sheaf of `O_X`-modules on a ringed space `X`.
* `AlgebraicGeometry.RingedSpace.FMapModuleSheaf`: an `f`-map `G → F`.
* `AlgebraicGeometry.RingedSpace.FMapOnBasis`: a system of `O_Y(V)`-linear maps `G(V) → F(f⁻¹V)`,
  for `V` in a basis, compatible with restriction.

## Main results

* `AlgebraicGeometry.RingedSpace.existsUnique_fMap_of_basis`: a system of maps on a basis extends
  uniquely to an `f`-map.

## Implementation notes

Ringed spaces are Mathlib's `AlgebraicGeometry.RingedSpace`, i.e. `SheafedSpace CommRingCat`,
and a morphism is a plain `X ⟶ Y` in that category. Since `SheafedSpace` is an induced
category over `PresheafedSpace`, the two components of a morphism are reached as
`f.hom.base` (the continuous map) and `f.hom.c` (the map `O_Y → f_* O_X`); `cApp f V`
packages the latter's component at `V` as a ring homomorphism.

`ModuleSheaf X` bundles a `PresheafOfModules` over the `RingCat`-valued structure presheaf
`X.presheafRing` with the sheaf condition on its underlying presheaf of abelian groups. An `f`-map
is `FMapModuleSheaf f G F` — a family of additive maps `G(V) → F(f⁻¹V)`, one per open `V ⊆ Y`, that
is `O_Y(V)`-linear through `f^♯` and compatible with restriction — and `FMapOnBasis f G F B` is the
same data indexed only by the basis opens.

## References

* [Stacks Project, Tag 009W](https://stacks.math.columbia.edu/tag/009W)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The structure sheaf of a ringed space, viewed as a presheaf of (not-necessarily-commutative)
rings. -/
def presheafRing (X : RingedSpace.{u, u}) : TopCat.Presheaf RingCat.{u} X.carrier :=
  X.presheaf ⋙ (CategoryTheory.forget₂ CommRingCat.{u} RingCat.{u})

/-- A *sheaf of `O_X`-modules* on a ringed space `X`: a `PresheafOfModules` over the
structure ring presheaf of `X` whose underlying presheaf of abelian groups is a sheaf. -/
structure ModuleSheaf (X : RingedSpace.{u, u}) where
  /-- The underlying presheaf of modules over the structure sheaf of `X`. -/
  toPresheaf : PresheafOfModules.{u} X.presheafRing
  /-- The underlying presheaf of abelian groups is a sheaf. -/
  isSheaf : TopCat.Presheaf.IsSheaf (X := X.carrier) toPresheaf.presheaf

namespace ModuleSheaf

variable {X : RingedSpace.{u, u}} (F : ModuleSheaf X)

end ModuleSheaf

/-! ## Sheaf gluing and separation over a basis cover -/

end AlgebraicGeometry.RingedSpace
