# Selection of cutoff tests for rational adelic tensor families

## Setting

Let `L/K` be a finite extension of number fields (in one universe), `m` and
`n` natural numbers and `v₀` a finite place of `K` (`place` in the Lean
file). Write `G = GL_n` over `K` (`cyclicBaseGroup K n`),
`W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`), `HG`, `HW` for their adelic
norm-one subgroups (`normOneSubgroup`), `RG`, `RW` for the rational points
in them (`rationalNormOneSubgroup`), and for a finite place `v` of `K`

* `A_v = K_v` and `B_v = K_v ⊗_K L`
  (`LocalBaseChangeAlgebra K L (Sum.inr v)`);
* `EG_v : G(K_v) ≃ GL_n(A_v)` (`localGLHomeomorph K n (Sum.inr v)`) and
  `EW_v : W(K_v) ≃ GL_n(B_v)` (`localPointsHomeomorph K L n (Sum.inr v)`);
* `UG`, `UW` the families of local integral subgroups
  (`glIntegralFamily K n`, `localIntegralFamily K L n`; the whole group at
  infinite places).

For a finite set `S` of places, `IsAdelicFactorization K S loc U f` says that
the function `f` on the adelic points is the restricted tensor of the local
functions `loc_j` and the subgroups `U_j`: `f(x) = ∏_{j ∈ S} loc_j(x_j)` if
`x_j ∈ U_j` for all `j ∉ S`, and `f(x) = 0` otherwise.

`RationalCutoffTestSelectionStatement K L m n v₀` has the form
`GeneralLinearWeilAdelicTwistStatement → …`; the hypothesis is the
comparison of the adelic points of `W` with `GL_n(𝔸_L)`, which the Library
proves as `generalLinearWeilAdelicTwist`. After it the statement quantifies
over the following data.

* A `K`-algebra automorphism `σ` of `L` with `IsCyclicAlgebra σ (m + 1)`.
* An `A_{v₀}`-algebra isomorphism `c : B_{v₀} ≃ A_{v₀}^{m+1}` (`split`)
  carrying `id ⊗ σ` (`localGalois K L σ (Sum.inr v₀)`) to the forward cyclic
  shift `splitCyclicShift A_{v₀} (m + 1)`.
* A commutative group scheme `T` over `K` with an isomorphism to the split
  torus on a finite index type `I`, and homomorphisms `iG : T → G`,
  `iW : T → W` whose restrictions of rational characters
  (`characterRestrict`) are injective with image of finite index; `iG` is
  central (`IsCentral iG`). These are the data of the norm-one subgroups and
  of the positive averages
  `normOnePositiveAverage K G T iG ρ f (x) = ∫ f(positivePointMap(t) · x) dρ(t)`
  for a measure `ρ` on the positive points of `T` (`intrinsicSubgroup K T`),
  and likewise for `W`, `iW`.
* A finite set `s` of finite places of `K` containing `v₀`, with the
  hypotheses that the tails `finiteTensorTail K G s UG` and
  `finiteTensorTail K W s UW` are clopen in the finite adelic groups and
  that the sets of finite adelic points of `G` and of `W` all of whose
  components are integral are compact.
* Compact subsets `IG`, `IW` of the infinite adelic groups of `G` and `W`.
* Two families, indexed by `j ∈ Bool`, of Schwartz–Bruhat functions
  `fG_{j,v}` on `GL_n(A_v)` and `fW_{j,v}` on `GL_n(B_v)` at all finite
  places `v`.
* `δ ∈ GL_n(L)` and `γ ∈ GL_n(K)`, norm associated for `σ` and `m + 1`
  (`IsNormAssociated σ (m + 1) δ γ`), with `γ` regular semisimple and its
  image `γ_{v₀} ∈ GL_n(A_{v₀})` regular elliptic. `Q ∈ RG` and `D ∈ RW` are
  the rational norm-one points of `γ` and `δ` (`rationalNormOne`).
* Haar measures `ρF` on `GL_n(A_{v₀})` and `ρE` on `GL_n(A_{v₀}^{m+1})`
  with `IsSplitProductHaar ρF ρE`; `ρB = finiteSplitHaar K L v₀ m n c ρE` is
  the transport of `ρE` to `GL_n(B_{v₀})`.

Let `S = Finset.univ.disjSum s` be the set of all infinite places together
with the finite places of `s`, and `θ` the automorphism of `HW` induced by
`σ` (`normOneAut K (unitGaloisAut K L G σ)`).

## Statement

There are an element `a ∈ GL_n(A_{v₀})` and Schwartz–Bruhat functions `cutF`
on `GL_n(A_{v₀})` and `cutE` on `GL_n(B_{v₀})` such that, with
`shifted(g) = cutF(a g a⁻¹)` (`conjugateOrdinaryTest a cutF`):

1. `ρB` is a Haar measure, and `cutE` and `shifted` are concordant
   (`AreConcordant`) for `id ⊗ σ`, the degree `m + 1` and the measures `ρF`,
   `ρB`;
2. `shifted(x) ≥ 0` for all `x`, and `shifted(γ_{v₀}) > 0`;
3. every point of the closed support of `shifted` is regular elliptic;
4. for every `x` in the closed support of `cutE`, the ordered product of the
   split coordinates of `x` (the coordinates in `GL_n(A_{v₀})^{m+1}` of the
   image of `x` under `localSplitGLHomeomorph K L v₀ m n c`) is regular
   elliptic;
5. (ordinary isolation) let `j ∈ Bool`, `ρ` a measure on the positive points
   of `T`, `f` a function on `G(𝔸_K)` and `loc` a family of local functions
   such that
   * `IsAdelicFactorization K S loc UG f`,
   * for every `v ∈ s` with `v ≠ v₀`, `loc_v = fG_{j,v} ∘ EG_v`, and
     `loc_{v₀} = cutF ∘ EG_{v₀}`,
   * the infinite part of every `x` with `f(x) ≠ 0` lies in `IG`.

   Let `z` be the adelic point with component `EG_{v₀}⁻¹(a)` at `v₀` and one
   elsewhere (`finitePlacePointInclusion K G v₀ (EG_{v₀}⁻¹ a)`). If
   `q ∈ RG` and the positive average
   `normOnePositiveAverage K G T iG ρ (y ↦ f(z y z⁻¹))` is nonzero at
   `x⁻¹ q x` for some `x ∈ HG`, then `q` is conjugate to `Q` by an element
   of `RG` (`IsTwistedConjugate RG (MonoidHom.id HG) q Q`);
6. (twisted isolation) let `j ∈ Bool`, `ρ` a measure on the positive points
   of `T`, `f` a function on `W(𝔸_K)` and `loc` a family of local functions
   such that
   * `IsAdelicFactorization K S loc UW f`,
   * for every `v ∈ s` with `v ≠ v₀`, `loc_v = fW_{j,v} ∘ EW_v`, and
     `loc_{v₀} = cutE ∘ EW_{v₀}`,
   * the infinite part of every `x` with `f(x) ≠ 0` lies in `IW`.

   If `q ∈ RW` and `normOnePositiveAverage K W T iW ρ f` is nonzero at
   `x⁻¹ q θ(x)` for some `x ∈ HW`, then `q` is `θ`-twisted conjugate to `D`
   by an element of `RW` (`IsTwistedConjugate RW θ q D`).

The element `a` and the pair `cutF`, `cutE` are the same for both values of
`j` and do not depend on `ρ`, `f` or `loc`. In item 5 the restricted tensor
`f` has the unconjugated factor `cutF ∘ EG_{v₀}` at `v₀`, and the function
that is averaged is its conjugate `y ↦ f(z y z⁻¹)`; by
`IsAdelicFactorization.conjugate_atFinitePlace` that conjugate is the
restricted tensor whose factor at `v₀` is
`x ↦ cutF(EG_{v₀}(z₀ x z₀⁻¹))` with `z₀ = EG_{v₀}⁻¹(a)`, that is
`shifted ∘ EG_{v₀}`. Concordance, positivity and elliptic support in items
1–3 are stated for `shifted`. No hypothesis is placed on `loc` at infinite
places, nor on `fG_{j,v}`, `fW_{j,v}` for `v ∉ s` or `v = v₀`.

## Proof

`rationalCutoffTestSelection` proves the statement.

*Neighborhoods.* The images `δ_{v₀} ∈ GL_n(B_{v₀})` and `γ_{v₀}` are norm
associated for `id ⊗ σ` (`localize_normAssociated`).
`rationalSplitCutoffNeighborhoods` gives `a` with
`a γ_{v₀} a⁻¹ = P`, the ordered product of the split coordinates of
`δ_{v₀}`, a compact clopen set `upper ⊆ GL_n(A_{v₀})^{m+1}` containing the
coordinate tuple of `δ_{v₀}` all of whose tuples have regular elliptic
ordered product, and a compact clopen set `lower ⊆ GL_n(A_{v₀})` of regular
elliptic elements containing `P`.

*Compact bounds.* For a finite place `v` let `offG_v ⊆ G(K_v)` be the
preimage under `EG_v` of the union of the supports of `fG_{false,v}` and
`fG_{true,v}`, and `offW_v` the analogous set for `fW`; these are compact
and clopen, because a Schwartz–Bruhat function has compact open support.
`splitAveragedOrbitBounds`, applied to `IG`, `IW`, `offG`, `offW`, `lower`
and `upper`, gives a finite place `w` of `L` and compact sets `CG ⊆ HG`,
`CW ⊆ HW`, elliptic at `v₀` and at `w` respectively, containing the support
of the positive average of every function supported in the box `ΩG`,
respectively `ΩW`, built from these sets.

*Cutoffs.* `rationalSplitAdelicCutoff`, applied to `w`, `CG`, `CW`, `a`,
`upper` and `lower`, gives `cutE` and `cutF` with items 1–3, the support of
`cutE` inside the preimage of `upper` under the split coordinates, the
support of `cutF` inside `lower`, and the two isolation properties for
functions on `HG` supported in `CG` and on `HW` supported in `CW` whose
nonvanishing at `x` forces `cutF`, respectively `cutE`, to be nonzero at the
component of `x` at `v₀`. Item 4 follows from the support of `cutE` and the
property of `upper`.

*Isolation.* Let `f`, `loc` be as in item 5.
`IsAdelicFactorization.support_subset_of_finiteBounds` shows that the
support of `f` lies in `ΩG`: the closed support of `loc_v` for `v ∈ s`,
`v ≠ v₀` lies in `offG_v`, and that of `loc_{v₀}` in `EG_{v₀}⁻¹(lower)`.
Hence the support of the positive average of `f` lies in `CG`.
`IsAdelicFactorization.positiveAverage_local_ne_zero` shows that where this
average is nonzero, `cutF` is nonzero at the component at `v₀`. The ordinary
isolation of `rationalSplitAdelicCutoff` therefore applies to the average of
`f` itself. Finally
`exists_normOnePositiveAverage_conj_finitePlace_ne_zero_iff`, which uses
that `iG` is central, shows that the average of `y ↦ f(z y z⁻¹)` is nonzero
on the `HG`-conjugacy class of `q` if and only if the average of `f` is.
Item 6 is proved in the same way with `ΩW`, `CW` and `cutE`, without
conjugation.

## Sources

The statement is an internal auxiliary result. Test functions with small
support near a prescribed elliptic element at an auxiliary place, which
reduce the geometric side of the trace formula to one orbit, are used in
Arthur–Clozel (1989), *Simple algebras, base change, and the advanced
theory of the trace formula*, Ch. 1, §4, and Henniart–Lemaire (2011),
*Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, I.6.7–I.6.8. At a split place the norm is the ordered product of
the coordinates up to conjugation (Arthur–Clozel, Ch. 1, §5), which is the
reason for the conjugating element `a`.
