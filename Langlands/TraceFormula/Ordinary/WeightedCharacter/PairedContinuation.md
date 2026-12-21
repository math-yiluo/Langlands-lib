# A common displacement on two copies

`PairedContinuationStatement` treats the scalar chamber calculation behind
the comparison following (6.4) in J. Arthur, *A stable trace formula III*
(2003), §6, pp. 74–76. The conventions for opposite twists come from
*On elliptic tempered characters* (1993), §4, (4.3) and (4.7), pp. 99 and
102. For the half shifts and continuation see *Canonical normalization
of weighted characters and a transfer conjecture* (1998), §2, pp. 5–8.

Use the same real root set, Levi space, inner product and finite set \(A\)
of roots with nonzero restriction on the two copies. Both copies have
opposite meromorphic pairs as in `AxisRatio` and normalized analytic
chamber germs as in `AxisContinuation`. Evaluate at \(x\) on the first
copy and \(-x\) on the second. For chamber functions \(C,D\),
`Paired.diagonal` is the family
\[
 (C\cdot D)_S(x,\Lambda)=C_S(x,\Lambda)D_S(-x,\Lambda).
\]
There is just one displacement \(\Lambda\) and one chamber denominator.
Order the copies by twist, with the positive twist first. The assignment
of the two test functions to these copies belongs to the trace realization.

`Paired.regular` requires regularity of both sets of factors at their
respective base points. It is dense. On this set, `Paired.raw` recovers
unnormalized chambers by full shifts of the first factor in each pair.
`Paired.muLine` is the inverse product of the two factors on a shifted
root line. The hypothesis `Paired.CommonMu` identifies these inverse
products as germs by
\[
 \mu'_{\alpha,-x}(t)=\mu_{\alpha,x}(-t).
\]
No relation between arbitrarily assigned values of meromorphic factors
at poles is required.

Let \(F,G\) be the two canonical families formed with regularized
quotients. The weighted limit \(W(x)\) of their diagonal product exists
and is real analytic. On the regular set, both the raw product and
the product after multiplying each copy by its own relative half shifts
of µ have weighted limit \(W(x)\). This characterizes \(W\) as the unique
continuous extension of the raw value. In particular any independent
continuous realization of that value agrees at singular points as well.

For every base point, alternate splitting expresses \(W\) as a sum
over ordered Levi pairs of the two relative values of \(F(x)\) and
\(G(-x)\), multiplied by the determinant `dCoeff`. The chambers are
the two outputs of `splittingSection` for a regular displacement, with
the conventions of Arthur, *An introduction to the trace formula* (2005),
§17, Lemma 17.6. The result assumes the common µ-germs and normalized
analytic families. Its use for characters also requires their construction
from the inducing data and identification of the noninvariant spectral
weight with the continued raw value.
