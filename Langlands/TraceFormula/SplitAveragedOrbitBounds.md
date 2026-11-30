# Compact elliptic bounds for averaged ordinary and Weil tensors

## Setting

Let `L/K` be a finite extension of number fields (in one universe), `m` and
`n` natural numbers and `v` a finite place of `K`. Write `G = GL_n` over `K`
(`cyclicBaseGroup K n`), `W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`),
`A = K_v`, `B = A ⊗_K L` (`LocalBaseChangeAlgebra K L (Sum.inr v)`) and
`C = A^{m+1}`. For a finite place `w` of `K` let `JG w = GL_n(O_w) ⊆ G(K_w)`
(`glIntegralFamily K n (Sum.inr w)`) and
`JW w = GL_n(O_{E_w}) ⊆ W(K_w)` (`localIntegralFamily K L n (Sum.inr w)`) be
the local integral subgroups.

`SplitAveragedOrbitBoundsStatement K L m n v` quantifies over the following
data.

* A `K`-algebra automorphism `σ` of `L` and an `A`-algebra isomorphism
  `c : B ≃ C` carrying `id ⊗ σ` (`localGalois K L σ (Sum.inr v)`) to the
  forward cyclic shift `splitCyclicShift A (m + 1)`.
* A commutative group scheme `T` over `K`, isomorphic to a split torus on a
  finite index type, with homomorphisms `iG : T → G` and `iW : T → W` whose
  restrictions of rational characters are injective with image of finite
  index. These are the data of the norm-one subgroups `HG`, `HW`
  (`normOneSubgroup`) and of the positive averages
  `normOnePositiveAverage`.
* A finite set `s` of finite places of `K` containing `v`.
* The hypotheses that the tails `finiteTensorTail K G s JG` and
  `finiteTensorTail K W s JW` (finite adelic points with integral
  components outside `s`) are clopen in the finite adelic groups, and that
  the sets of finite adelic points of `G` and of `W` all of whose components
  are integral are compact.
* Compact subsets `IG`, `IW` of the infinite adelic groups of `G` and `W`.
* For every finite place `w` subsets `offG w ⊆ G(K_w)` and
  `offW w ⊆ W(K_w)`, compact and clopen for every `w ∈ s` with `w ≠ v`.
* Compact clopen sets `lower ⊆ GL_n(A)` and `upper ⊆ GL_n(A)^{m+1}` such
  that every element of `lower` is regular elliptic and for every tuple
  `x ∈ upper` the ordered product `x_0 x_1 ⋯ x_m` is regular elliptic.

Let `eG : G(K_v) ≃ GL_n(A)` be `localGLHomeomorph K n (Sum.inr v)` and
`eW : W(K_v) ≃ GL_n(A)^{m+1}` the composition of
`localPointsHomeomorph K L n (Sum.inr v) : W(K_v) ≃ GL_n(B)`, the
isomorphism `localSplitGLHomeomorph` induced by `c`, and
`splitGLCoordinates`. Let `CG w = offG w` and `CW w = offW w` for `w ≠ v`,
`CG v = eG⁻¹(lower)` and `CW v = eW⁻¹(upper)`. Let

* `ΩG` be the set of `x ∈ G(𝔸_K)` whose infinite part lies in `IG`, whose
  component at every finite `w ∉ s` lies in `JG w`, and whose component at
  every `w ∈ s` lies in `CG w`;
* `ΩW` be the set of `x ∈ W(𝔸_K)` defined in the same way from `IW`, `JW`
  and `CW`.

Write `Φ = cyclicWeilAdelicMap K L n : W(𝔸_K) → GL_n(𝔸_L)` and
`N(x) = θ_0(x) · θ_1(x) ⋯ θ_m(x)`, where `θ_k` is the automorphism of
`W(𝔸_K)` attached to `unitGaloisAut K L (cyclicBaseGroup K n) (σ ^ k)`.

## Statement

There are a finite place `w` of `L` and subsets `DG ⊆ HG`, `DW ⊆ HW` such
that

1. `DG` and `DW` are compact;
2. for every `x ∈ DG`, the component of `x` at `v`, read in `GL_n(A)`
   through `eG`, is regular elliptic;
3. for every `x ∈ DW`, the component at `w` of `Φ(N(x))` is regular
   elliptic;
4. for every measure `ρ` on the positive points of `T` and every function
   `f` on `G(𝔸_K)` with support in `ΩG`, the support of
   `normOnePositiveAverage K G T iG ρ f` is contained in `DG`;
5. for every measure `ρ` on the positive points of `T` and every function
   `f` on `W(𝔸_K)` with support in `ΩW`, the support of
   `normOnePositiveAverage K W T iW ρ f` is contained in `DW`.

The place `w` and the sets `DG`, `DW` do not depend on `ρ` or `f`. No
hypothesis is placed on `offG w`, `offW w` for `w ∉ s` or for `w = v`; these
sets do not enter `ΩG`, `ΩW`.

## Proof

The theorem `splitAveragedOrbitBounds` proves the statement. The sets
`CG w`, `CW w` are compact and clopen for every `w ∈ s`: for `w ≠ v` by
hypothesis, and at `v` because `eG` and `eW` are homeomorphisms.
`adelicSmoothingCompactBounds`, applied to `G` with the sets `CG` and to `W`
with the sets `CW`, gives compact sets `DG ⊆ HG` and `DW ⊆ HW` satisfying 4
and 5 and such that the component at every `w ∈ s` of a point of `DG`
(respectively `DW`) lies in `CG w` (respectively `CW w`).

At `w = v` this says that the component of `x ∈ DG` is carried by `eG` into
`lower`, which gives 2. For 3, `splitWeilNormProjection` gives a place of
`L` above `v` and a ring isomorphism `e : A ≃ L_w`, continuous in both
directions, such that the component at `w` of `Φ(N(x))` is the image under
`e` of the ordered product of the split coordinates
`splitWeilLocalCoordinates K L n v m c` of the component of `x` at `v`;
these coordinates are `eW` of that component, a tuple in `upper`. The
ordered product is regular elliptic by hypothesis, and regular ellipticity
is preserved by a ring isomorphism
(`generalLinearRingEquiv_isRegularElliptic_iff`). The powers
`unitGaloisAut … σ ^ k` occurring in `splitWeilNormProjection` equal
`unitGaloisAut … (σ ^ k)` because `unitGaloisAutHom` is a group
homomorphism.

## Sources

The statement is an internal auxiliary result. It gives, uniformly in the
test functions, the compact supports with elliptic components required of
the norm-one averages of adelic tests in the small-support arguments for
the simple trace formula and its twisted form: Arthur–Clozel (1989),
*Simple algebras, base change, and the advanced theory of the trace
formula*, Ch. 1, §4, and Henniart–Lemaire (2011), *Changement de base et
induction automorphe pour `GL_n` en caractéristique non nulle*, I.6.7. The
identification of the norm at a split place with the ordered product of the
coordinates is Arthur–Clozel (1989), Ch. 1, §5.
