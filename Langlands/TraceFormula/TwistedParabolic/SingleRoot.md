# The twisted standard data of a group with a single simple root

This module defines `SingleRootTable`, a proposition that collects checks of the interfaces of [Based](Based.md) and [Cutoff](Cutoff.md) on a group whose only simple root is a given character `α`. It is used by [GeneralLinearTwoStatement](GeneralLinearTwoStatement.md) for split GL₂ and by [SpecialLinearTwoStatement](SpecialLinearTwoStatement.md) for split SL₂. The definition asserts nothing by itself.

`SingleRootTable hG hi ν α` collects the checks for a group whose only simple root is `α`. It takes a connected reductive `G` with affine structure morphism and a maximal split torus `i` with monomorphic inclusion. It asserts:

* `simpleRelativeRoots i ν = {α}`, and `standardParabolic i ν {α} = ⊤`;
* the identity automorphism satisfies `FixesPair` and has a `BasedAction`;
* for every automorphism `θ` of `G` and every `b : BasedAction i ν θ`:
  * `b.perm = 1`, there is exactly one orbit, and every index `I : Index b.perm` is `∅` or `Set.univ`;
  * `roots b.perm ∅ = ∅` and `roots b.perm Set.univ = {α}`, so the twisted standard parabolics are the minimal one and the whole group;
  * `exponent` is `1` at `∅` and `0` at `Set.univ`, with signs `-1` and `1`;
  * for all relative reflection data `D` and all `v`, `tauHat hG hi D b.perm ∅ v` is `1` exactly when the fundamental weight `ArthurRelative.weight hG hi ν D Δ α` is positive at `v`. This equals Arthur's `ArthurRelative.tauHat hG hi ν D ∅ Δ v` for the minimal parabolic. Also `tauHat hG hi D b.perm Set.univ v = 1`.

Mathematically, a permutation of a one-element set is trivial. The single orbit has one member, so the orbit weight in `orbitWeight` is the weight of `α` itself. The cutoff of `Set.univ` tests positivity on an empty family of coordinates.

## Sources

The twisted standard parabolics, the orbit index and the cutoff follow the rational class sum of Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, ch. 2 lines 4495–4576 and ch. 3 lines 5643–5665, as in [CutoffStatement](CutoffStatement.md). The list of checks is a direct consequence of those definitions for one simple root and is not quoted from a source.
