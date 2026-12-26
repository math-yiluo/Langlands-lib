# Compactness of the adelic component quotient: proof

`Langlands.Stabilization.TwistedElliptic.adelicComponentCompact` proves the
unchanged `Langlands.Stabilization.TwistedElliptic.AdelicComponentCompactStatement.{u}`
(module `Langlands.Stabilization.TwistedElliptic.ComponentCompact`) for every
universe `u`. For a number field `F` and a smooth affine group scheme `H` over
`F`, it gives `HasCompactOrbit (identityComponentι H)`: the coset space
`N \ H(𝔸_F)` is compact, where `N` is the image of `H°(𝔸_F) → H(𝔸_F)`.

The statement records a consequence of the proof of Labesse (2001), §1.2,
Lemma 1.1, p. 410, where compactness comes from writing `H(𝔸_F) = H°(𝔸_F)·C`
with `C` compact. The Lean proof takes a different route, through the finite
étale quotient `H / H°`. The auxiliary declarations lie in the namespace
`Langlands.Stabilization.TwistedElliptic.ComponentCompactProof`.

## The quotient by the identity component

Over any field `k`, `componentQuotient H` is the smooth normal quotient of `H`
by `H°`, given by `SmoothNormalQuotient.ofClosedNormal`. Its hypotheses come
from the Library: `H° → H` is a closed subgroup
(`IdentityComponent.isClosedSubgroup_identityComponentι`) and its range is
normal (`IdentityComponent.isNormal_range_identityComponentι`). Write `Q` for
the quotient group and `q : H → Q` for the projection. It is smooth and
surjective, and it is an fppf quotient by the range of `H°`.

- `fibers`: two points `g, h` of `H` have the same image under `q` exactly when
  `g⁻¹ h` lies in the range of `H°`. This is the fibre description of the fppf
  quotient (`fibers_iff`), using that the range functor is represented by
  `H° → H`.
- `etale_quotient`: `Q` is étale over `k`. This is
  `etale_of_open_subgroup_quotient`, applied because `H°` is an open subgroup
  and `q` is smooth and surjective with the fibres above.
- `isFinite_quotient`: `Q` is finite over `k`. An étale morphism is formally
  unramified and locally of finite type, so it is locally quasi-finite. The
  lemma `Langlands.AlgebraicGeometry.GenericFiniteness.locallyQuasiFinite_of_formallyUnramified` proves this, checking the
  ring-hom property on affine opens. With quasi-compactness of `Q`,
  Mathlib's `IsFinite.of_locallyQuasiFinite` makes `Q → Spec k` finite.
- `geometricallyConnected_projection`: `q` has geometrically connected
  fibres. The kernel of `q` is isomorphic to `H°` over `k`
  (`isFppfQuotient.kernelIso`). So the kernel's structure morphism is
  geometrically connected, because geometric connectedness is stable under
  base change and hence respects isomorphisms. `connectedKernelHomGeometry`
  then passes from the kernel to the fibres of the surjective homomorphism
  `q`.

## Adelic points

Now let `F` be a number field. Adelic points carry the affine point topology.

- `adelic_open`: let `p : X → Y` be a smooth surjective morphism with
  geometrically connected fibres between affine `F`-schemes of finite type.
  Then `x ↦ x ≫ p` is an open map on `𝔸_F`-points. This is Conrad's
  Theorem 4.5 (Conrad, *Weil and Grothendieck approaches to adelic points*,
  2011), stated in the Library as `adelicSpreadSmoothOpen`. The proof applies
  it to spreads from `numberFieldSpreadExistence` and transfers the result to
  the affine point topology with `numberFieldSpreadAffineTopology`.
- `compactSpace_ringPoint`: an affine scheme that is proper over `F` has
  compact `𝔸_F`-points. This comes from `numberFieldSpreadCompactness` in the
  same way.
- `isOpenMap_map`: the induced homomorphism `φ : H(𝔸_F) → Q(𝔸_F)` is open.
  The homeomorphisms `affinePointsRingPointHomeomorph` turn `φ` into
  composition with `q` on ring points, and `adelic_open` applies to `q`.
- `compactSpace_quotient`: `Q(𝔸_F)` is compact. `Q` is finite, hence proper,
  and affine, so `compactSpace_ringPoint` applies.
- `map_eq_one_iff`: `φ x = 1` exactly when `x` lies in the image `N` of
  `H°(𝔸_F)`. The kernel of `q` equals the range of `H°` as a subgroup functor
  (the last clause of the fppf quotient condition), evaluated on
  `𝔸_F`-points.

## The compactness argument

`hasCompactOrbit` proves the statement. By `map_eq_one_iff`, two points have
the same coset under `N` exactly when they have the same image under `φ`. So
`φ` descends to a continuous injective map `ψ : N \ H(𝔸_F) → Q(𝔸_F)`. It is
open because the image of an open set is the image under the open map `φ` of
its preimage in `H(𝔸_F)`. So `ψ` is an open embedding. Its range is the range
of `φ`. That range is an open subgroup, hence closed, hence compact in the
compact group `Q(𝔸_F)`. Since `ψ` is an embedding, the whole coset space is
compact.

The proof uses neither reductivity nor connectedness of `H`, only that `H` is
smooth and affine over a number field.
