# Weighted traces for one split inducing class

In the split diagonal torus example for $\mathrm{SL}_2$, fix a discrete
class, a test $f$ on the norm-one group, and an ambient Haar measure.
For $x$ in a real parameter subspace $L$, `weightedTrace` takes the trace
of $W(x)\mathcal I(x,f)$ on the inducing section space at $x$.
Each $W(x)$ is a bounded linear endomorphism. The test fixes a finite set
of basis indices by `OutsideSplitCompression`. `ControlledWeight` asks
for the entries of $W$ on those indices in `twistedBasis` to be measurable
and polynomially bounded. The bounds can depend on the entry.

`integrable_weightedTrace` proves absolute integrability of this trace
multiplied by any coefficient with `OutsideEstimate.AnalyticEstimate`,
for any additive Haar measure on $L$. The finite trace expansion pairs
the $(j,i)$ test entry with the $(i,j)$ weight entry. By
`twistedBasis_entry_rapid` the first is measurable and has every order
of decay on the real line. If the second grows at most as
$C(1+|x|)^d$, `integrable_rapid_controlled` uses decay of order $d+n$
to obtain decay of order $n$ on the subspace. Thus
`AnalyticEstimate.integrable_mul` applies to each summand.

The application `integrable_weightedTrace_of_support` uses
`estimate_of_support` for the selected outside parameter of a class
in discrete support, on the subspace $\mathrm{axis}\cap L^\perp$ for a
Levi space $L$. This is a derived pairing estimate for the coefficients
in Arthur, *A stable trace formula I. General expansions*, §3,
(3.7)–(3.10) and Lemma 3.2. The result assumes the entry bounds on the
weight. It does not construct an intertwining operator or sum over classes.
