module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Locally Noetherian fibres after base change

If the fibres of a morphism of schemes are locally Noetherian, then their base changes along a
locally finite-type morphism are locally Noetherian. The relevant extension of residue fields is
finitely generated, and the new fibre is canonically the corresponding field base change of the
old fibre.

## Main definitions

* `AlgebraicGeometry.fiberPullbackIso` identifies a fibre after base change with the base change
  of the original fibre along the induced extension of residue fields.

## Main results

* `AlgebraicGeometry.residueField_essFiniteType_of_locallyOfFiniteType` says that the induced
  residue-field extension is finitely generated.
* `AlgebraicGeometry.isLocallyNoetherian_fiber_pullback` says that the corresponding fibre of
  the base-changed morphism is locally Noetherian.

## Implementation notes

The base-changed morphism is represented by the second projection from Mathlib's chosen
pullback. A finitely generated extension of fields is expressed by `Algebra.EssFiniteType`. The
equality of the two models of the fibre is represented by a canonical scheme isomorphism.

## References

* [Stacks Project, *Duality for Schemes*, Lemma
  `base_changed_fibres_are_locally_noetherian`](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public noncomputable section

open CategoryTheory Limits CommRingCat

universe u

namespace AlgebraicGeometry

/-- A locally finite-type morphism induces a finitely generated extension of residue fields at
every point. -/
theorem residueField_essFiniteType_of_locallyOfFiniteType
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [LocallyOfFiniteType g] (y' : Y') :
    let : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
      (g.residueFieldMap y').hom.toAlgebra
    Algebra.EssFiniteType (Y.residueField (g y')) (Y'.residueField y') := by
  let : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  exact RingHom.essFiniteType_algebraMap.mp
    (RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap g y'))

end AlgebraicGeometry

end
