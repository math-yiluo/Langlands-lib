# The vectors of an irreducible summand fixed by a compact tail

Module `Langlands.TraceFormula.L2Factorization.Spherical`.

Throughout, `U v ≤ G(F_v)` are open subgroups at the finite places, `Rb` is the right regular
representation of `G(𝔸_F)` on the canonical `L²([G])` (the `L²` space of `RestrictionSplitCentre.canonicalMeasure`),
`αinf` its restriction to `G(F_∞)` and `αq p` its restriction to `G(F_p)` (these are fixed in
`AdelicSetting`).

## Fixed vectors of a compact tail

For a finite set `S` of finite places, `RestrictedTensor.compactTail U S` is the subgroup of the
adelic points with trivial archimedean component, trivial components at the places of `S` and
`v`-component in `U v` at the finite places `v ∉ S`.

* `tailFixed U S`: the closed subspace of the vectors fixed by every `Rb k`,
  `k ∈ compactTail U S` (`mem_tailFixed`); it is `RestrictedTensor.fixedSubspace` of the
  restriction of `Rb` to the compact tail.
* `placeFixed U p`: the closed subspace of the vectors fixed by `Rb (ofPlace p u)`, `u ∈ U p`
  (`mem_placeFixed`).
* `tailFixed_invariant_inf`, `tailFixed_invariant_place`: `tailFixed U S` is invariant under
  `G(F_∞)` and under `G(F_p)` for `p ∈ S`, because these subgroups commute with the compact tail
  (`RestrictedTensor.commute_ofInfinite_of_mem_compactTail`,
  `RestrictedTensor.commute_ofPlace_of_mem_compactTail`).
* `starProjection_tailFixed_mem`: the orthogonal projection onto `tailFixed U S` maps every
  closed `G(𝔸_F)`-invariant subspace `P` into itself (the two orthogonal projections commute).

## The double coset computation

`inner_ofPlace_eq_zero_of_doubleCoset`: let `U p` be compact, `ν` a Haar measure on `G(F_p)`,
`p ∉ S`, and `z, q ∈ tailFixed U S` with `⟪z, q⟫ = 0`. Suppose the double coset element
`h = Hecke.HeckeAlgebra.Corner.doubleCoset (U p) y₀`, equal to `ν(U p)⁻¹ · 1_{U p y₀ U p}`,
satisfies `∫ h(y) • αq p y q dν(y) = c • q` for some `c ∈ ℂ`. Then `⟪z, αq p y₀ q⟫ = 0`.
Indeed `y ↦ ⟪z, αq p y q⟫` is constant on the double coset (both vectors are `U p`-fixed,
`RestrictedTensor.ofPlace_mem_compactTail`), so
`0 = c ⟪z, q⟫ = ν(U p)⁻¹ ν(U p y₀ U p) ⟪z, αq p y₀ q⟫`, and the double coset is open and
compact, of positive finite measure.

## The closed invariant subspaces of `E_S`

`spherical_irreducible`: let `P` be an irreducible subrepresentation of `L²([G])` (nonzero,
closed, `G(𝔸_F)`-invariant, with no closed invariant subspaces other than `0` and `P`), let every `U v`
be compact, let every adelic point have `v`-component in `U v` for all but finitely many `v`,
let `μp v` be Haar measures, and let `S` be a finite set such that for every `p ∉ S` and every
`y₀ ∈ G(F_p)` there is `c ∈ ℂ` with `∫ h(y) • αq p y x dμp(y) = c • x` for every `U p`-fixed
`x ∈ P`, `h` the double coset element of `U p y₀ U p` (`hHecke`). Let `l` be a list with the
same members as `S`. Then every closed subspace of `E_S = P ⊓ tailFixed U S` invariant under the
operators `gens αq αinf l` (those of `G(F_∞)` and of `G(F_p)`, `p ∈ S`) is `0` or `E_S`
(`IrredUnder`). This holds trivially when `E_S = 0`; when `E_S ≠ 0` it says that `E_S` is
topologically irreducible under these groups. The theorem itself does not assert `E_S ≠ 0`:
the scalar hypothesis allows `E_S = 0`, and its users supply a nonzero vector of `E_S`
separately (in `TraceTransfer`, a nonzero vector `x₀ ∈ P` fixed by `compactTail U E₀` for a
finite set `E₀ ⊆ S`; since `compactTail U S ≤ compactTail U E₀`, it lies in `E_S`).

Proof given in the module: let `Q ≤ E_S` be closed and invariant, `Z = E_S ⊓ Qᗮ`, and call `w`
good if it is orthogonal to `Z`. A good vector of `E_S` lies in `Q`. Goodness of `Rb a q` for
`q ∈ Q` is shown

* for `a ∈ compactTail U S` (then `Rb a q = q`);
* for `a` with trivial archimedean component, by induction over a finite set `T` of finite
  places such that `a_v ∈ U v` for every `v ∉ T` and `a_v = 1` for every `v ∈ S` with `v ∉ T`
  (the base case `T = ∅` is `a ∈ compactTail U S`): at a new place `p` write
  `a = ofPlace(a_p) · a'`. For `p ∈ S` the invariance of `Z` under `G(F_p)` suffices. For
  `p ∉ S` the vector `w = Rb a' q` lies in `P`, is `U p`-fixed and good. Its projection `w'` to
  `tailFixed U S` lies in `P` and is good, so `w' ∈ Q`, and `⟪z, αq p y w'⟫ = 0` by the double
  coset computation and `hHecke`. The rest `u = w - w'` is `U p`-fixed and orthogonal to
  `tailFixed U S`, and `⟪z, αq p y u⟫ = ⟪v, u⟫` with `v = αq p y⁻¹ z` fixed by
  `compactTail U (insert p S)`; replacing `v` by its projection to `placeFixed U p`, which lies
  in `tailFixed U S` (`RestrictedTensor.fixedSubspace_compactTail_eq_inf`), shows that this is
  `0`;
* for general `a`, by moving the archimedean component of `a` to `Z`, which is
  `G(F_∞)`-invariant.

So the closed span of the translates `Rb a q`, `q ∈ Q`, is a closed invariant subspace of `P`
orthogonal to `Z`. By the irreducibility of `P` either it is `0`, and then `Q = 0`, or it is
`P`, and then `Z ⊥ P`, so `Z = 0` and `Q = E_S`.

## Relation to the literature

D. Flath, *Decomposition of representations into tensor products* (Corvallis 1979, Part I),
proves in §3, Theorem 3 (printed pp. 181–182) that every irreducible admissible representation
of `G(𝔸_F)` is a restricted tensor product of irreducible admissible local representations, and
in §4, Theorem 4(1) (printed p. 182) that a continuous irreducible unitary representation `π` of
`G(𝔸_F)` on a Hilbert space is isomorphic to a Hilbert restricted tensor product `⊗̂ π_v` of
irreducible unitary local representations. In that Hilbert factorization, when for every finite
place `p ∉ S` the `U p`-fixed space of `π_p` is a line, the `compactTail U S`-fixed vectors of
`π` form the Hilbert tensor product of `π_∞` and of the `π_p`, `p ∈ S`, which is irreducible
under `G(F_∞)` and the `G(F_p)`, `p ∈ S`; this is the fixed-space property proved here. The
module does not use either factorization: the double coset argument above is its own proof,
with the scalar action of the double coset operators (`hHecke`) in place of the
one-dimensionality of the local fixed spaces.
