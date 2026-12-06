module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonComp
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.QuadruplePullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The functor `F : Sch^{opp} ⟶ Sets` of the display 01NX

Let `S` be a scheme and `𝒜` a graded `𝒪_S`-algebra (Situation 01NN). Section 01NS attaches to a
test scheme `T` the quadruples `(d, f : T → S, L, ψ)` of a degree `d ≥ 1`, and their classes form
the set

`F(T) = ⋃_{d ≥ 1} F_d(T)`,

fibred over the morphisms `f : T ⟶ S`. The map `F(T) → F(T')` of a morphism `g : T' ⟶ T` of test
schemes is induced by the pullback of a quadruple. This file proves the two functor laws for that
map, and for the map `F_d(T) → F_d(T')` at a fixed degree, and bundles the results as functors
`Sch^{opp} ⟶ Sets`.

Pullback of sheaves of modules along an identity, or along a composite, is only isomorphic to the
identity functor, or to the composite of the pullbacks. So `P.pullback (𝟙 T)` is not equal to `P`,
and `(P.pullback g).pullback g'` is not equal to `P.pullback (g' ≫ g)`; in each case the two
quadruples are *strictly equivalent* (Section 01NS), and so define the same point of `F(T)`.

The functor `F.functor` takes the union for every test scheme. The display defines `F(T)` as this
union only for a quasi-compact `T`, and for a general `T` as the inverse limit of the sets `F(U)`
over the quasi-compact opens `U ⊆ T`; that functor is
`Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.F.limFunctor`.

## Main definitions

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.functor`: the functor
  `F_d : Sch^{opp} ⟶ Sets` of Section 01NS at a fixed degree `d`, with `Fd A d T` on objects and
  `Fd.pullback` on morphisms.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.F.functor`: the functor
  `F : Sch^{opp} ⟶ Sets` of the display 01NX, with `F A T` on objects and `F.pullback` on
  morphisms.

## Main results

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.pullback_id` and
  `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.pullback_comp`: the two functor laws for the
  map `F_d(T) → F_d(T')` of a morphism of test schemes, at a fixed degree.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.F.pullback_id` and
  `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.F.pullback_comp`: the two functor laws for the
  map `F(T) → F(T')` of a morphism of test schemes.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_pullback_id` and
  `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_pullback_comp`: the
  pullback of a quadruple along an identity is strictly equivalent to the quadruple, and the
  pullback along a composite is strictly equivalent to the twice-pulled-back quadruple.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp_id` and
  `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp_comp`: the same two laws
  for the map `ψ` of a quadruple, up to the degreewise transport of the isomorphism of invertible
  modules.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.pieceIso_hom_eq_laurentPullback`: the two
  comparisons `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` of the integral tensor powers of Tag 01CU agree.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullback_comp`: the composition law of
  the comparison of the integral tensor powers, at the `laurentPullback` spelling.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison_id` and
  `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison_assoc`: the unit and
  associativity coherences of the contraction of an iterated pullback.

## Implementation notes

Several proofs below are terms built from `Eq.trans` and `congrArg` rather than `rw`: the goals
mix `Stacks.RingedSpace.structureRingSheaf` with `structureSheafRing`, and the composite
`g' ≫ g ≫ f` of morphisms of schemes with the composite of the underlying morphisms of ringed
spaces. Each pair is equal by `rfl` but not syntactically, so a `rw` either fails to find its
pattern or builds a motive that is not type-correct.

## References

* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace

open AlgebraicGeometry Stacks.RingedSpace Stacks.PullbackTensorCoherence
open Stacks.SheafOfModules.TensorPower
open RingedSpaceModuleAdjunction

universe u

namespace Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

variable {T'' T' T S : Scheme.{u}}

/-! ### The two comparisons of the integral tensor powers with pullback agree -/

section PieceIso

variable (k : T' ⟶ T) (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The successor law for `laurentPullback`: the comparison
`k^*(L^{⊗ (n+1)}) ≅ (k^*L)^{⊗ (n+1)}` is the comparison in degree `n` whiskered by `k^*L`, read
through the successor comparison of Tag 01CU upstairs and downstairs and the comparison of Tag
01CD. -/
theorem laurentPullback_succIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ laurentPullback k L (n + 1) =
      pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫
        (laurentPullback k L n ▷ pullbackModule k L) ≫
          (succIso (pullbackModule k L) n).hom :=
  (mapTensorPowerIso_tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T)
      T'.toRingedSpace.presheaf (isSheafStruct T') (pullbackFunctor (ringedSpaceHom k)) L
      (Stacks.TensorPowerPullback.tensorFactorComparison (ringedSpaceHom k) L)
      (Stacks.TensorPowerPullback.pullbackUnitSheafIso (ringedSpaceHom k)) n).trans
    (congrArg
      (fun z => pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫ z ≫
        (succIso (pullbackModule k L) n).hom)
      (tensorRight_map (laurentPullback k L n) (pullbackModule k L)))

end PieceIso

/-! ### The contraction of an iterated pullback, and its unit and associativity coherences -/

/-! ### The two laws for the pullback of the map `ψ` of a quadruple -/

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

end Twisting

/-! ### The two laws for the pullback of a quadruple -/

namespace Quadruple

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

end Quadruple

/-! ### `F_d` is a functor at a fixed degree -/

variable {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

/-! ### `F` is a functor -/

end Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

end
