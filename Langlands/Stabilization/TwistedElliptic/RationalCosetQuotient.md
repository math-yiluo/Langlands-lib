# Comparing the two quotient schemes

This module develops the geometric part of the correspondence in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), §V.3, pp. 525–526.
It works with the local representatives of `AdelicCoset` so that the
comparison also applies when a coset has no global adelic representative.

Let \(B=\overline F\otimes_F\mathbb A_F\). Write \(r:G\to Q\) for a
presentation of the left cosets of the stable centralizer of \(p\), and
\(s:H\to Y\) for one of the left cosets of the enlarged stable group
\(i:I_1^*\hookrightarrow H\). The lemma `presentation` obtains the needed
fibre criterion and local sections from `smoothSubgroupQuotientExistence`,
precomposing the quotient map with inversion to use left cosets.

## Transport of fibres

Given the translating point \(w\), `image` sends a local section \(y\)
over a test scheme \(v:U\to\operatorname{Spec} B\) to
\(W_v j(\psi_v(y))\), with \(W\) the constant point attached to \(w\).
By `SpecialPrenormInner.range_transport_eq` and the geometric identification
of the stable model, \(\operatorname{Int}(w)\psi\) takes the geometric
stable subgroup of \(p\) onto that model. `stable_forget` expresses this
fact on tests over \(\overline F\), and `stable_chart` transports it back
to the given test over \(F\). Applying it to \(xy^{-1}\) and using the
restriction property of the enlargement gives `fiber_iff`,
\[
 r(x)=r(y)\quad\Longleftrightarrow\quad
 s(W_v j(\psi_v(x)))=s(W_v j(\psi_v(y))).
\]

## Gluing and descent

`Match` says that \(d\in Q(B)\) and \(x\in H(B)\) have corresponding
fibres on all such tests. Equivalently, \(r(y)=d_v\) holds precisely when
\(W_v j(\psi_v(y))x_v^{-1}\) lies in the enlarged stable group.
`match_of_section` checks this using one local representative on a
faithfully flat cover locally of finite presentation, by pulling that
cover back to each test. The two constructions use `glue`, an application
of `over_desc` to quotient values that agree on overlaps.

* In `match_of_value`, lift \(d\) locally and apply the translated chart.
  The resulting values in \(Y\) agree by `fiber_iff`. A lift of the glued
  value in \(Y(B)\) gives \(x\). This direction takes the lifting property
  as a hypothesis.
* In `match_of_point`, write \(x\) locally as a central factor times the
  image of a section \(y\). The factor belongs to \(i(I_1^*)\). The same
  fibre criterion makes \(r(y)\) glue to \(d\).

For a scalar extension of an adelic quotient value, `match_iff` identifies
matching with `Corresponds`. Comparing on a common local section gives
`corresponds_iff_mk`, which describes all corresponding points as a single
left coset. Cancelling the cover and scalar extension gives uniqueness of
the adelic coset in `coset_unique`.

Finally, `fixed_of_match` assumes that for each \(\sigma\) the discrepancy
of \(W\) inverted times that of \(x\) lies in \(i(I_1^*(B))\). On the
cover used for `match_of_point`, the Galois chart formula and centrality
of the extra factor show that the same \(y\) represents both \(d\) and
its \(\sigma\)-translate locally. Cancelling the cover gives Galois
invariance of \(d\).
