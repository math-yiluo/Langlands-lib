# Weighted traces and collected coefficients

Arthur's *The invariant trace formula II. Global theory*, JAMS 1 (1988),
§4, pp. 516–517, passes from a finite weighted sum of traces in (4.3)
to coefficients of characters in (4.4). `TraceFamily` isolates the
collection step for finitely many strongly continuous unitary actions
with commuting operators and complex weights. No particular Levi data
or formula for the weights is assumed here.

For a class $\pi$ define $b(\pi)=\sum_i w_i b_i(\pi)$ using the
multiplicity traces in `TraceTerm.coefficient`. For a selection $s$ the
support consists of $\pi\in s$ with $b(\pi)\ne 0$. The lemma `occurs`
shows that such a class occurs in a term of nonzero weight. Distinct
terms can cancel, so the support test uses the collected coefficient.

The estimate `Estimated` is the scalar approximation and dimension
condition `SelectedTrace.HasTranslateEstimate` on each selected span.
With left invariant measure this implies trace class of all the
compressions by `SelectedTrace.traceClass`. For a continuous compactly
supported test $f$, `expansion` and `expansion_support` give

$$
 \sum_i w_i\,\operatorname{tr}(P_{i,s}\rho_i(f)U_i|_{P_{i,s} E_i})
 = \sum_{\pi\in s} b(\pi)\operatorname{tr}\pi(f)
 = \sum_{\pi\in s,\ b(\pi)\ne 0} b(\pi)\operatorname{tr}\pi(f).
$$

The two series converge absolutely. The proof uses finite addition of
unconditionally convergent sums and reindexing along the support
inclusion. Each contributing character is traceable by the single term
expansion at one index with nonzero coefficient.

For a central element $z$, left translation by $z$ preserves all linear
relations between left translates, by commuting $z$ past each translating
element and using the bijection $y\mapsto zy$. The approximation spaces
are therefore unchanged when the approximants are also translated.
Left invariance preserves the integral errors. This proves
`estimated_translate` without any new estimates for translated tests.
