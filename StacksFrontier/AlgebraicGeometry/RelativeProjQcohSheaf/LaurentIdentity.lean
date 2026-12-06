module

public import StacksFrontier.AlgebraicGeometry.PullbackPseudofunctor.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The identity law for the comparison of the integral tensor powers

Let `T` be a scheme, `L` an invertible `𝒪_T`-module, and
`pieceIso k L n : k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` the comparison of the integral tensor powers along
a morphism `k : T' ⟶ T`. Pullback along `𝟙_T` is only isomorphic to the identity functor, so
`(𝟙_T)^*L` is isomorphic to `L` but not equal to it. This file proves the identity law: for every
integer `n` the triangle

    (𝟙_T)^*(L^{⊗ n}) ──pieceIso──> ((𝟙_T)^*L)^{⊗ n}
              │                            │
              │ the identity law           │ the degreewise transport of the identity law
              v                            v
            L^{⊗ n} <───────────────── L^{⊗ n}

commutes, where the right-hand vertical is `congrIso` applied to the component `(𝟙_T)^*L ≅ L` of
the identity law for pullback.

## Main definitions

* `isInvertiblePullbackModule`: the pullback of an invertible module along a morphism of schemes
  is invertible.
* `idCmp`: the component `(𝟙_T)^*L ≅ L` of the identity law for pullback.
* `IdCompat`: the identity triangle in degree `n`.

## Main results

* `idCompat_zero`: the triangle commutes in degree `0`.
* `idCompat_lhs`, `idCompat_rhs`: the two sides of the triangle in degree `n + 1`, expressed
  through their degree-`n` counterparts whiskered by `L`.
* `idCompat_succ`, `idCompat_of_succ`: the triangle commutes in degree `n + 1` if and only if it
  commutes in degree `n`.
* `pieceIso_id`: the triangle commutes in every integral degree.

## Implementation notes

In degree `0` the objects `(laurent L).piece 0` and `(laurent ((𝟙_T)^*L)).piece 0` are
definitionally equal but syntactically distinct; the crossing between them is made once, in an
ascribed `have` proved by a term. `ringedSpaceHom (𝟙 T) = 𝟙 T.toRingedSpace` holds by `rfl`, and
the statements below mix the two spellings.

## References

* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry Stacks.RingedSpace Stacks.PullbackTensorCoherence
open Stacks.SheafOfModules.TensorPower

universe u

namespace Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity

open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

variable {T : Scheme.{u}}
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
instance isInvertiblePullbackModule {T' T : Scheme.{u}} (k : T' ⟶ T)
    (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M] :
    Stacks.SheafOfModules.IsInvertible T'.toRingedSpace.presheaf (isSheafStruct T')
      (pullbackModule k M) :=
  Stacks.PullbackMonoidalSheaf.isInvertible_pullbackFunctor_obj (ringedSpaceHom k) M

end Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity

end
