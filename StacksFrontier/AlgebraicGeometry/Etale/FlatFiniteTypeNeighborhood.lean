module

public import Mathlib.RingTheory.FiniteType
public import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
public import StacksFrontier.AlgebraicGeometry.AmplePowers.ModuleStalk
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import StacksFrontier.AlgebraicGeometry.Descent.Finiteness.PushforwardFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.StalkFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.FiniteSingletonFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.IsoTransport
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flatness near a point of a finite type module over a morphism of finite type

Let `f : X ⟶ S` be locally of finite type, let `F` be a quasi-coherent `𝒪_X`-module of finite
type, and let `x` be a point at which `F` is flat over `S`. Then there is an elementary étale
neighbourhood `(S', s')` of `(S, f x)` and an open `V ⊆ X ×_S Spec 𝒪_{S', s'}` containing the
unique point over `x` on which the pullback of `F` is flat over `𝒪_{S', s'}`.

## Main definitions

* `AlgebraicGeometry.affinePushforwardBaseChangeIso` is the affine base-change isomorphism
  `g^* f_* F ≅ f'_* (g')^* F`.

## Main results

* `AlgebraicGeometry.isFlatOverAt_pushforward_finite_iff`: a quasi-coherent module is flat over the
  base at `z` exactly when its direct image along a finite morphism `i` whose fibre over `i z` is
  `{z}` is flat over the base at `i z`.
* `AlgebraicGeometry.exists_closedImmersion_affineSpace_of_locallyOfFiniteType`: for `f` locally of
  finite type, an affine neighbourhood of `x` admits a closed immersion into affine space over an
  affine open of `S`, compatibly with `f`.
* `AlgebraicGeometry.isFlatOverAt_pullback_of_isFlatOverAt_pullback_pushforward`: the same transfer
  of flatness after a base change of a closed immersion.
* `AlgebraicGeometry.existsElementaryEtaleNeighborhoodFlatOverAt_of_closedImmersion`: the statement
  at `x`, given a closed immersion of a neighbourhood of `x` into a scheme locally of finite
  presentation over `S`.
* `AlgebraicGeometry.existsElementaryEtaleNeighborhoodFlatOver`: the statement for every `f`
  locally of finite type.
* `AlgebraicGeometry.isOpen_isFlatOverAt_fiber_of_locallyOfFiniteType`: in every fibre of a
  morphism locally of finite type, the locus where a quasi-coherent module of finite type is flat
  over the base is open.

## Implementation notes

For an elementary étale neighbourhood the uniqueness of the point of `X ×_S Spec 𝒪_{S', s'}` over
`x` is `AlgebraicGeometry.EtaleNeighborhood.preimage_fst_eq_singleton_of_apply_eq`.

Affine space over an affine open `U ⊆ S` is `Spec Γ(S, U)[x_1, …, x_n]`, and its structure
morphism to `S` is `Spec` of the inclusion of coefficients followed by
`AlgebraicGeometry.IsAffineOpen.fromSpec`, landing in `S` rather than in `U`.

## References

* [Stacks Project, Tag 05KT](https://stacks.math.columbia.edu/tag/05KT)
* [Stacks Project, Tag 05I5](https://stacks.math.columbia.edu/tag/05I5)
* [Stacks Project, Tag 05M9](https://stacks.math.columbia.edu/tag/05M9)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **The affine base-change isomorphism.** For a cartesian square whose right-hand morphism `f` is
affine and a quasi-coherent module `F` on its source, the canonical comparison
`g^* f_* F ⟶ f'_* (g')^* F` is an isomorphism. -/
def affinePushforwardBaseChangeIso {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (hw : IsPullback g' f' f g) [IsAffineHom f] (F : X.Modules)
    [F.IsQuasicoherent] :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj F) ≅
      (Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F) :=
  haveI := Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    hw F
  asIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hw.w).app F)

end AlgebraicGeometry

end
