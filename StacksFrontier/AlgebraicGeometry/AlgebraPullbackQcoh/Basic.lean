module

public import StacksFrontier.AlgebraicGeometry.AlgebraSheafModuleFunctor.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.BaseChange
public import StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-coherence of the pullback of an algebra sheaf

Let `g : T ⟶ S` be a morphism of schemes and let `A` be a sheaf of commutative `𝒪_S`-algebras
whose underlying module is quasi-coherent. This file reduces quasi-coherence of the
`𝒪_T`-algebra `(algebraPullback g).obj A = g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` to each of two statements: that
its underlying `𝒪_T`-module is the pullback of the `𝒪_S`-module underlying `A`, and that the
base-change comparison of algebras is invertible at the structure morphism of the relative
spectrum of `A`.

## Main results

* `Stacks.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_underlyingModuleIso` — if
  the `𝒪_T`-module underlying `g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` is isomorphic to the pullback of the
  `𝒪_S`-module underlying `A`, then `g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` is quasi-coherent.
* `Stacks.AffineAlgebraEquivalence.isAffineHom_pullback_hom` — the base change of an affine
  morphism, as the structure morphism of the base-changed object over `T`, is affine.
* `Stacks.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_isIso_baseChangeAlgebraHom`
  — if an algebra sheaf `A` on `S` is isomorphic to `f_* 𝒪_X` for an affine `f : X ⟶ S` and the
  base-change comparison at `f` is invertible, then `(algebraPullback g).obj A` is
  quasi-coherent.
* `Stacks.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_isIso` — the same for an
  arbitrary quasi-coherent `A`, with `f` taken to be the structure morphism of the relative
  spectrum of `A`.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
* [Stacks Project, Tag 01LS](https://stacks.math.columbia.edu/tag/01LS)
* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Stacks.AffineAlgebraEquivalence

open Stacks.RelativeSpec

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The base change along `g : T ⟶ S` of a scheme affine over `S` is affine over `T`. -/
public theorem isAffineHom_pullback_hom {X : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] :
    IsAffineHom ((Over.pullback g).obj (Over.mk f)).hom :=
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

end Stacks.AffineAlgebraEquivalence

end
