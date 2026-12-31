# Regularity of generically unitary rational matrices

This is an analytic lemma for finite blocks of normalized intertwining
families in the spectral expansion of Arthur, *A stable trace formula I.
General expansions*, §3, pp. 47–49. It applies when a block is given by
a rational function of one twist coordinate. Identification of such
blocks is a separate representation-theoretic question.

Let \(A\) be a square matrix of complex rational functions. Evaluate
each entry as \(P(z)/Q(z)\) using the coprime numerator and denominator
of `RatFunc`. The condition `RationalUnitary A s` says that every
point of \(s\) is in the closure of the locus where **all** denominators
are nonzero and the evaluated matrix is unitary.

Each entry of a unitary matrix has norm at most one. On the indicated
locus this gives \(\lvert P(z)\rvert\leq\lvert Q(z)\rvert\).
The inequality is closed, so it holds on \(s\). A root of \(Q\) there
would be a common root of \(P\) and \(Q\), contradicting coprimality.
Thus `regular` excludes all poles on \(s\). The matrix is continuous at
every point of \(s\), and closedness of the unitary group gives
`unitary` throughout \(s\).

For a closed \(s\), `onRay` applies the estimate of `RationalRay` to
each entry along any controlled ray with centers in \(s\). The
`additive` and `multiplicative` versions only require that \(s\)
contain the real axis or the unit circle, respectively. These versions
use closedness of the axis or circle itself.
