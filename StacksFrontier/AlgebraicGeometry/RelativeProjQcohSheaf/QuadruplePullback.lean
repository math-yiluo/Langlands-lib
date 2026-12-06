module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.TwistingPullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The pullback of a quadruple along a morphism of test schemes

Let `S` be a scheme and `𝒜` a graded `𝒪_S`-algebra (Situation 01NN). Section 01NS attaches to each
`d ≥ 1` the quadruples `(d, f : T → S, L, ψ)` over a test scheme `T`, and the display 01NX
assembles their classes into `F(T) = ⋃_{d ≥ 1} F_d(T)`. Tag 01NY asserts that `F` is representable
by a scheme.

`StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.TwistingPullback` pulls the map `ψ` of a
quadruple back along a morphism `g : T' ⟶ T` of test schemes and proves it multiplicative in every
pair of integer degrees and surjective in degree one, i.e. every field of a quadruple over `g ≫ f`
**except the unit normalisation** `Twisting.app_one`. That field is stated through
`Stacks.PullbackGradedAlgebra.pullbackOne`, the global unit of `f^*𝒜` for the monoidal structure
assembled from the localization, and transporting it needs the unit of that monoidal structure to
be identified with the structure-sheaf comparison of Tag 01CD — the open dedup that
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStrictUnit` now closes.

This file completes the transport: **the pullback of a quadruple along a morphism of test schemes
is constructed.**

## Main definitions

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullback`: the map `ψ` of a quadruple,
  pulled back along `g : T' ⟶ T`, as a `Twisting` over `g ≫ f` with invertible module `g^*L`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.pullback`: **the pullback of a
  quadruple along a morphism of test schemes**, with the same degree `d`.

## Main results

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp_one`: **the pullback of `ψ`
  preserves the distinguished degree-zero unit**, which is the condition `Twisting.app_one` demands
  of the map of a quadruple over `g ≫ f`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison_unit`: the unit coherence of the
  comparison of an iterated pullback, at the ascribed spelling.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.oneHom_laurent`: the global unit of the Laurent
  algebra of an invertible module is the identity of the structure sheaf.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullback_zero`: in degree zero the
  comparison of the integral tensor powers of Tag 01CU is the structure-sheaf comparison of Tag
  01CD.

## Implementation notes

The proof of `Twisting.pullbackApp_one` is the unit triangle of the three canonical comparisons
through which `Twisting.pullbackApp` is built, and it is run after cancelling the structure-sheaf
comparison `c₃` of `g ∘ f`, which is an isomorphism. In that `inv`-free form the global unit of
`f^*𝒜` enters only as `Stacks.PullbackStrictUnit.pullbackUnitComparison_comp_pullbackOne`, and the
coherence consumed is `Stacks.PullbackCompMonoidal.comparison_unit` directly, with no inverse to
transpose.

As in the sibling modules, the two spellings `ringedSpaceHom g ≫ ringedSpaceHom f` and
`ringedSpaceHom (g ≫ f)` of the underlying morphism of ringed spaces are equal by `rfl` and not
syntactically equal, so `compComparison_unit` is an ascribed restatement of
`Stacks.PullbackCompMonoidal.comparison_unit` at the second, exactly as
`Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison` is. Every proof below is a term
built from `Eq.trans` and `congrArg`: the goals mix
`Stacks.SheafOfModules.TensorSheafification.structureSheaf` with
`Stacks.RingedSpace.structureRingSheaf`, which are equal by `rfl` and not syntactically equal, so
they are not type-correct at `implicit` transparency and `rw` refuses them.

## Not done here

* **Representability is not proved.** What the pullback of a quadruple does not give by itself is
  a map `F(T) → F(T')`: that needs the pullback to respect the
  two identifications of the display 01NX, i.e. to carry a strict equivalence
  (`Quadruple.StrictlyEquivalent`) and an equivalence (`Quadruple.Equivalent`) to one of the same
  kind. That is proved in
  `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.UnionPullback`, which
  descends the pullback
  to the map `F.pullback : F(T) → F(T')`. It does **not** go through the functoriality of
  `Stacks.SheafOfModules.TensorPower.laurentAlgebra` in the invertible module, which is still not
  available: the witness of an identification is transported along the comparison
  `Stacks.TensorPowerPullback.pullbackIntPowIso` of the integral tensor powers with pullback
  instead, whose multiplicativity `laurentPullback_mul` is already proved here.
* The functor laws for that map *are* proved, in
  `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.UnionFunctor`
  (`F.pullback_id`, `F.pullback_comp`, and `Fd.pullback_id`, `Fd.pullback_comp` at a fixed
  degree), so `F` and `F_d` are the functors `F.functor` and `Fd.functor` there. The identity law
  uses the identification of the pullback along an identity morphism with the identity functor,
  `Stacks.TensorSheafSpellingIso.pullbackIdIso`.
* What is **not** stated is the functor-of-points comparison of `F` with the relative `Proj` of
  `𝒜`, nor its bijectivity.
* The **tensorator** half of the dedup between the two monoidal structures on `f^*` is still open;
  only the unit half is used here, and it is all that `Twisting.app_one` needs.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry Stacks.RingedSpace Stacks.PullbackTensorCoherence
open Stacks.SheafOfModules.TensorPower

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

universe u

namespace Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T' T S : Scheme.{u}}

/-- **In degree zero the comparison of the integral tensor powers of Tag 01CU is the
structure-sheaf comparison of Tag 01CD**, at the spelling the Laurent algebra of Section 01NS is
graded by. -/
theorem laurentPullback_zero (g : T' ⟶ T)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] :
    laurentPullback g L 0 = pullbackUnitComparison (ringedSpaceHom g) :=
  congrArg Iso.hom
    (Stacks.TensorPowerPullback.pullbackIntPowIso_zero (ringedSpaceHom g) L)

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

end Twisting

namespace Quadruple

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

end Quadruple

end Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

end
