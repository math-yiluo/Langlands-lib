# Simple trace comparison for restricted products with a cuspidal factor

`DivisionAlgebraCuspidalRangeProductTraceComparisonStatement` concerns a central
division algebra of dimension `n²` over a number field `E`. The algebra remains
division at the two indicated finite places and splits at all other places.
The statement produces, before the tests, a finite set `S₀` of finite places
containing the two division places, a splitting chart at every other finite
place and at the infinite places, a family `U'` of subgroups of the local
points of the unit group of the algebra, and a positive real scale `c`.

The family `U'` is a restricted-product model of the adelic unit group, in the
following four clauses of the Lean statement.

- `IsUniformlyIntegral E Gₐ U'`: for every regular function on the unit group
  scheme, at almost every finite place its values on the whole of `U' p` are
  integral.
- Every adelic point `x` of the unit group has its `p`-component in `U' p` for
  almost every finite place `p`.
- At every finite place, `U' p` is compact and open.
- At every finite place `p` outside `S₀`, `U' p` is the inverse image of
  `GL_n(O_p)` under the chosen splitting chart.

The last two clauses alone do not determine the adelic structure. Conjugating
the charts at infinitely many places by diagonal matrices with a uniformizer
entry keeps every inverse image compact and open, while the adelic point with
components `1 + E₁₂` then fails eventual membership. The first two clauses
exclude this.

The tests are indexed by a finite set `S ⊇ S₀`. Outside `S` both restricted
products use the indicator functions of the corresponding compact open
subgroups: `GL_n(O_p)` on the split group and `U' p` on the unit group of the
algebra. This is the content of `IsAdelicInfiniteFactorization`.

The two functions have `IsAdelicInfiniteFactorization` for `S`. They use the same
smooth compactly supported archimedean factor in the split chart and the same
finite factor through the chart at each split place. At the first division
place the split factor has `HasVanishingConstantTerms` and the two factors have
`AreMatching`. At the second they also have regular support, measured by
`IsEllipticSupported` and `IsDivisionRegularSupported`. Local matching is
relative to the given ambient Haar measures on the two local groups.

Both functions are adelic tests. Both canonical integrated actions on the full
quotients are trace class, and the trace on the division group equals the
positive scale times the trace on the split group. The range of the split
operator lies in `canonicalFullAEL2CuspidalSubmodule`.

## Sources

This file states the comparison and does not prove it. The statement is the
restricted-product specialization of the simple trace comparison with a
cuspidal factor, derived from the following sources.

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, 1984, §B.1.a and §B.2.a (printed pp. 78 and 83). §B.1.a compares
  the global traces of locally corresponding tests, with compatible measures
  on the ambient groups and on the identified centralizers. §B.2.a fixes the
  local correspondence as equality of orbital integrals for associated
  centralizer measures; this is the normalization of `AreMatching`.
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, 1989, Chapter 1, §4 (printed pp. 42–44). Equations (4.4) and
  (4.5) write the global orbital integrals of product tests as products of the
  corresponding local orbital integrals for product measures, and (4.6) deduces
  the global trace identity from the identification of the centralizers and
  the ratio of their covolumes. The book does this for twisted cyclic base
  change. The present untwisted comparison uses the same product-measure
  argument: associated Haar measures on the matching centralizers give equal
  orbital terms, and the ratio of the fixed ambient Haar measures on the two
  adelic groups is the single positive scale `c`.
- Getz–Hahn, *An Introduction to Automorphic Representations*, 2024,
  Lemma 17.8.3 (printed pp. 463–464), for the factorization of a global
  orbital integral of a restricted product into local orbital integrals, with
  the indicator functions of the integral subgroups at almost all places.
  Lemma 16.4.2 of the same book (printed p. 430) gives the cuspidal image of
  the operator from the vanishing of the unipotent radical integrals of one
  local factor.
