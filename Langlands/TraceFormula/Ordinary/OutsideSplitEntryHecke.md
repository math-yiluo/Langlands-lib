# Torus Hecke tests from individual kernel entries

For the upper Borel of split $\mathrm{SL}_2$ over a number field, let $f$
be an ordinary adelic Hecke test and $k,l$ two points of the compact group
of `testChart`. The compactly supported continuous function
`SplitDual.Upper.torusEntry` on the diagonal torus is

$$
  m\longmapsto \mathrm{density}(m)\int_U f(k^{-1}i(m)u l)\,du .
$$

It is the specialization of `InducingKernel.entryTest` that occurs in the
induced kernel before integration against the inducing character.
`ordinary_torusEntry` proves membership in the ordinary Hecke space for
any torus `TestCompacts` datum. The ambient archimedean compact must be
maximal. There is no compatibility hypothesis on the torus compact.

## Proof

For a general Iwasawa chart, `entryTest_profiles` uses the finite-dimensional
space of functions of the first compact variable provided by `LeftFinite`.
For fixed $m,l$, integrate the continuous profiles in this space. They have a
common compact bound on their unipotent support by `support_box`, and the
preimage of the space in the continuous functions is finite-dimensional and
closed. Evaluation commutes with the integral.

Every element $t$ of `compactLevi` has a lift $b=i(t)v$ in the compact,
with $v$ unipotent. When the density is invariant under $t$,
`entryTest_translate` changes the variable of integration by left translation
by $i(m)^{-1}v i(m)$. This replaces $tm$ by $m$ and $k$ by $b^{-1}k$.
Pulling back the finite-dimensional profile space through a choice of lifts
gives `entryTest_finite`. The lifts need no regularity.

For the split torus, `le_archLevi` supplies the compact inclusion. Character
logarithms vanish on compact subgroups, so the density is invariant. Use
the compact inclusion for both the element and its inverse and take the sum
of the two resulting profile spaces. Commutativity gives the right translates
and turns the finite-place invariance from `smooth_torusEntry` into two-sided
invariance. Intersect the open subgroup there with the prescribed finite
level. The compact support and trivial central datum give the remaining
ordinary test conditions.
