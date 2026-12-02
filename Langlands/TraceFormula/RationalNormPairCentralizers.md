# Norm-one representatives of a rational norm pair

## Setting

Let `L/K` be a finite extension of number fields (in one universe) and `n` a
natural number. Write `G = GL_n` over `K` (`cyclicBaseGroup K n`),
`W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`) and
`Φ = cyclicWeilAdelicMap K L n : W(𝔸_K) → GL_n(𝔸_L)` for the adelic
comparison map. The rational points of the two groups have matrix
coordinates

* `GeneralLinearGroupPoints.rationalEquiv K n : G(K) ≃ GL_n(K)` and
* `rationalWeilGLEquiv K L n : W(K) ≃ GL_n(L)`.

For an affine group scheme `H` over `K`, `rationalNormOne K H` sends a
rational point to its diagonal image in the norm-one adelic group
`normOneSubgroup K H`, and `rationalNormOneSubgroup K H` is the range of
that map. For an endomorphism `θ` of a group and an element `δ`,
`twistedCentralizer θ δ` is the subgroup of the `x` with `x⁻¹ δ θ(x) = δ`.

## Statement

`RationalNormPairCentralizersStatement K L n` asserts the following for
every `K`-algebra automorphism `sigma` of `L`, every natural number
`degree`, every `delta ∈ GL_n(L)`, every `gamma ∈ GL_n(K)` and every finite
place `v` of `K`. Assume that

* `IsCyclicAlgebra sigma degree` holds; for the field `L` this says that
  `L` has dimension `degree` over `K`, that `sigma` has order `degree`, and
  that every element of `L` fixed by `sigma` lies in `K`;
* `IsNormAssociated sigma degree delta gamma` holds: the norm
  `delta · sigma(delta) ⋯ sigma^{degree-1}(delta)` (`cyclicNorm`) is
  conjugate in `GL_n(L)` to the image of `gamma`;
* `gamma` is regular semisimple: its characteristic polynomial is
  separable;
* the image of `gamma` in `GL_n(K_v)` is regular elliptic: its
  characteristic polynomial over the completion `K_v` is separable and
  irreducible.

Let `qG ∈ G(K)` and `qW ∈ W(K)` be the rational points with matrix
coordinates `gamma` and `delta`, let `rG` and `rW` be their images in
`rationalNormOneSubgroup K G` and `rationalNormOneSubgroup K W`, and let `θ`
be the automorphism of `normOneSubgroup K W` induced by the Galois
automorphism `unitGaloisAut K L G sigma` of `W`. Then

1. `Φ(rW) = AdelicGL.rational L n delta`, the diagonal image of `delta` in
   `GL_n(𝔸_L)`;
2. `GeneralLinearGroupPoints.adelicHomeomorph K n` sends `rG` to
   `AdelicGL.rational K n gamma`, the diagonal image of `gamma` in
   `GL_n(𝔸_K)`;
3. `BaseChangeNormRelated sigma degree rW rG` holds: there is a
   `y ∈ GL_n(L)` such that the matrix coordinate under `Φ` of the ordered
   product of the `θ^k(rW)`, `0 ≤ k < degree`, is conjugated by the diagonal
   image of `y` to the entrywise inclusion in `GL_n(𝔸_L)` of the matrix
   coordinate of `rG`;
4. the centralizer of `rG` in `normOneSubgroup K G`
   (`twistedCentralizer` for the identity endomorphism) is commutative;
5. the twisted centralizer `twistedCentralizer θ rW` in
   `normOneSubgroup K W` is commutative.

The module also proves `cyclicWeilAdelicMap_rationalPoint`: for every
rational point `q` of `W`, `Φ` sends the diagonal image of `q` in `W(𝔸_K)`
to `AdelicGL.rational L n (rationalWeilGLEquiv K L n q)`.

## Proof

`cyclicWeilAdelicMap_rationalPoint` is checked entry by entry at every
place of `L`. At an infinite place `w` over the place `v` of `K`,
`cyclicWeilAdelicMap_infiniteProjection` expresses the component of `Φ(x)`
at `w` as the image under `infiniteTensorMap` of the local coordinate of
`x` at `v`; for a rational point this local coordinate has entries
`1 ⊗ a` with `a` the entries of the rational matrix
(`localPointsEquiv_atPlace_rational`), and `infiniteTensorMap_one_tmul`
sends `1 ⊗ a` to the image of `a` in the completion at `w`. The finite
places are treated in the same way with
`cyclicWeilAdelicMap_finiteProjection` and `finiteTensorMap_one_tmul`.
The two projection formulas are in the module `WeilAdelicLocalCoordinates`.

`rationalNormPairCentralizers` uses affineness and local finite type for the
Weil restriction to compare its norm-one points and their centralizers.
Item 1 uses the lemma above at `qW`, and item 2 uses
`GeneralLinearGroupPoints.adelicHomeomorph_rational` applied to `qG`. With
these two coordinate identities, `baseChangeNormRelated_iff` turns the
association of `delta` and `gamma` into item 3. By item 2 and
`localProjection_finite_rational`, the component of `rG` at `v` is the
image of `gamma` in `GL_n(K_v)`, which is regular elliptic, so
`generalLinearRegularCentralizerCommutative` gives item 4. For item 5,
`exists_baseChangeCentralizerEquiv`, applied with the cyclicity hypothesis,
the two coordinate identities, the conjugating matrix of item 3 and the
regular semisimplicity of `gamma`, gives an isomorphism of topological groups from
the twisted centralizer of `rW` to the centralizer of `rG`. The lemma
`centralizer_mul_comm_of_equiv` uses multiplicativity to compare the two
products after mapping, and uses injectivity to conclude commutativity.

## Sources

The statement is an internal auxiliary result. The association of
`delta` and `gamma` through the norm is Henniart–Lemaire (2011), I.1.2, and
Arthur–Clozel (1989), Ch. 1, §1. That the twisted centralizer of `delta`
is an inner form of the centralizer of the norm, here a torus, is
Arthur–Clozel (1989), Ch. 1, Lemma 1.1; the adelic form used here is
`exists_baseChangeCentralizerEquiv`.
