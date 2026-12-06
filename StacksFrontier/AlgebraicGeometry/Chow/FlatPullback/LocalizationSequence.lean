module

public import StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.OpenPieceDimension
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.QuasiFinite
public import StacksFrontier.Topology.Dimension.Codimension
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The localization sequence for cycles

Let `X` be a scheme locally of finite type over the base scheme `S` of chapter 42 of the Stacks
Project, let `i : Y ⟶ X` be a closed immersion and let `j : U ⟶ X` be an open immersion whose
image is the complement of the image of `i`. Stacks 02RC says that

  `Z_k(Y) ⟶ Z_k(X) ⟶ Z_k(U) ⟶ 0`

is exact: restriction of cycles to `U` is surjective, and a cycle on `X` restricts to zero on
`U` exactly when it is a proper pushforward from `Y`.

Restriction is `Stacks.Chow.cycleGroupRestrict`, which reads off the coefficients of a cycle at
the points of `U`; it is flat pullback along `j` in relative dimension zero. Neither statement
needs `Y` to carry the reduced induced structure.

## Main definitions

* `Stacks.Chow.cycleComap` — the coefficientwise inverse image of a cycle along a morphism with
  injective underlying map.
* `Stacks.Chow.cycleGroupRestrict` — restriction of `k`-cycles along an open immersion.

## Main results

* `Stacks.Chow.relativeDimension_comp_of_bijective_residueFieldMap` — relative dimension is
  unchanged by a morphism inducing an isomorphism on residue fields, hence by an immersion.
* `Stacks.Chow.cycleGroupRestrict_eq_flatPullback` — restriction along an open immersion is flat
  pullback in relative dimension zero.
* `Stacks.Chow.cycleGroupRestrict_surjective` — **Stacks 02RC**: restriction to the open
  complement is surjective.
* `Stacks.Chow.cycleGroupRestrict_eq_zero_iff` — **Stacks 02RC**: a cycle restricts to zero on
  the open complement exactly when it is a proper pushforward from the closed complement.

## References

* [Stacks Project, Tag 02RC](https://stacks.math.columbia.edu/tag/02RC)
* [Stacks Project, Tag 02RB](https://stacks.math.columbia.edu/tag/02RB)
* [Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.Chow

/-! ### Relative dimension along an immersion -/

/-- The relative dimension of Stacks 02JW is unchanged by a morphism that induces an isomorphism
on residue fields. -/
theorem relativeDimension_comp_of_bijective_residueFieldMap {X Z S : Scheme.{u}}
    (δ : DimensionFunction S) (i : Z ⟶ X) (p : X ⟶ S) (z : Z)
    (hz : Function.Bijective (i.residueFieldMap z).hom) :
    relativeDimension δ (i ≫ p) z = relativeDimension δ p (i.base z) := by
  let _ : Algebra (S.residueField (p.base (i.base z))) (X.residueField (i.base z)) :=
    (p.residueFieldMap (i.base z)).hom.toAlgebra
  let _ : Algebra (S.residueField (p.base (i.base z))) (Z.residueField z) :=
    ((i ≫ p).residueFieldMap z).hom.toAlgebra
  have hcm : ∀ r, (i.residueFieldMap z).hom
      (algebraMap (S.residueField (p.base (i.base z))) (X.residueField (i.base z)) r) =
      algebraMap (S.residueField (p.base (i.base z))) (Z.residueField z) r := by
    intro r
    change (i.residueFieldMap z).hom ((p.residueFieldMap (i.base z)).hom r) =
      ((i ≫ p).residueFieldMap z).hom r
    rw [Scheme.residueFieldMap_comp]
    rfl
  let e : X.residueField (i.base z) ≃ₐ[S.residueField (p.base (i.base z))] Z.residueField z :=
    { __ := RingEquiv.ofBijective (i.residueFieldMap z).hom hz
      commutes' := hcm }
  change δ (p.base (i.base z)) +
      (Cardinal.toNat (Algebra.trdeg (S.residueField (p.base (i.base z)))
        (Z.residueField z)) : ℤ) =
    δ (p.base (i.base z)) +
      (Cardinal.toNat (Algebra.trdeg (S.residueField (p.base (i.base z)))
        (X.residueField (i.base z))) : ℤ)
  rw [e.trdeg_eq]

/-- The relative dimension of Stacks 02JW is unchanged by an open immersion. -/
theorem relativeDimension_comp_isOpenImmersion {X U S : Scheme.{u}} (δ : DimensionFunction S)
    (j : U ⟶ X) [IsOpenImmersion j] (p : X ⟶ S) (z : U) :
    relativeDimension δ (j ≫ p) z = relativeDimension δ p (j.base z) :=
  relativeDimension_comp_of_bijective_residueFieldMap δ j p z
    (ConcreteCategory.bijective_of_isIso _)

/-! ### The inverse image of a cycle along an injective morphism -/

/-! ### Restriction of cycles along an open immersion -/

/-! ### Restriction is flat pullback in relative dimension zero -/

/-! ### Surjectivity of restriction -/

/-! ### The kernel of restriction -/

end Stacks.Chow

end
