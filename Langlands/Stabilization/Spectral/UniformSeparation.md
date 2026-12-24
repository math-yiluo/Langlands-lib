# Simultaneous separation with a common set of inducing sources

`UniformSeparationStatement` reduces the ordinary and twisted height-zero identities of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206, to trace estimates on the same untwisted representations. This uniformity is a consequence of the Library realization of the inducing spaces.

Fix a connected reductive group over a number field, its smooth dimension and Euclidean coordinates on the real character dual. `UniformTwists` gives common Iwasawa data of that dimension, a finite family $R$ of proper sources for `ordinaryDatum`, a realization `ProperInputs` and finite enumerations of the ordinary regular classes. For any normalized datum $B$ with twist induced by a group scheme automorphism and continuous twisting character trivial on rational points, `SameSourceSeparation` gives a proper family $T$ with its own finite enumerations of regular classes. The Levi groups, source presentations and untwisted source actions agree with those of $R$. The last two equalities use `HEq` because the types depend on the presentations.

Both families satisfy `SeparatesAtEveryLabel` under the same two assumptions.

* `CanonicalDiscreteTraceClass` holds on the ambient group.
* `HasHilbertSchmidtTests` holds for the untwisted right action on each ordinary source.

Thus for restricted tensors the coefficient at zero equals the selected canonical compression trace plus the independent proper orbit sum, also identified with the integrated proper MW sum. When the split normalizing character is nontrivial, the canonical selection uses `canonicalLabel`. `OrdinarySourceSeparation` also supplies the existence of the untwisted counted spectra used by `RadiusInterchangeStatement`.

For every $n>0$ the second assertion supplies the ordinary and split pinned families on $GL_n$ at dimension $n^2$, with the same two trace assumptions. The normalized datum for the second family is `Pinned.datum`, with the signed inverse transpose and no fixed height directions. The estimates themselves remain hypotheses in both assertions. The Library reductions used here are `TraceCriterionStatement`, `nonempty_countedSpectrum_iff_canonicalTraceClass` in `ResidualTraceClass`, and `HasHilbertSchmidtTests.countedSpectrum` in `HilbertSchmidtCount`.
