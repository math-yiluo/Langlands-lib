# Summing weighted induced traces for the rational split torus

Let $D$ be the discrete component for the split diagonal torus of
$\mathrm{SL}_2$ over $\mathbb Q$. Take a norm-one test $f$ for ambient
test compacts maximal at infinity and a Haar measure on the norm-one
group. For a Levi space $L$, use the parameter space
$X=\mathrm{axis}\cap L^\perp$ with any additive Haar measure $\nu$.
`SectionWeights` specifies a bounded linear endomorphism $W(p,x)$ of
the inducing sections for every pair $p=(t,\pi)$ with $\pi$ in the
support at radius $t$, and every $x\in X$. For a scalar family $r$,
`weightedSectionTerm` is

$$
z_r(p,x)=a_{\mathrm{disc}}(\pi) r(t,\pi,x)
  \operatorname{tr}\bigl(W(p,x)\mathcal I(\pi,x,f)\bigr).
$$

`weightedSectionPairing` sums the integrals over the pairs. The
`_finite` and `_hasSum` lemmas reduce it to the finite set
`sectionVisible` and group it by radius. Indeed outside this set the
integrated test operator vanishes for every twist.

For each visible pair assume `ControlledWeight`, which asks for
measurability and polynomial growth of the weight entries on the
finite test block. `weightedSection_absolute` applies
`integrable_weightedTrace` for each such pair when $r$ has
`AnalyticEstimate` for every pair. It proves integrability of each
term, summability of $\int_X |z_r(p,x)|\,d\nu(x)$ over $p$, and
integrability of the sum with integral equal to the pairing. The
interchange uses the same finite set for all $x$.

`weightedRadius_absolute` and `weightedChange_absolute` use
`outsideAt_estimate` and `changeTerm_estimate` respectively. For an
enlargement $V\subseteq T$, `weightedSectionPairing_split` applies
`outsideAt_split` pointwise and integrates its double sum over Levi
spaces in the subsystem. Each summand is integrable by the second
application. Commuting the finite sums gives the place change with
the same $W$ in every term.

This is a derived application of the outside coefficient estimates
and splitting in Arthur, *A stable trace formula I. General expansions*,
§3, (3.7)–(3.10) and Lemma 3.2, in the rational split example. It
leaves the choice and entry bounds of any intertwining weight separate.
