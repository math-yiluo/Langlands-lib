# The outside coefficient indexed by distinct weights

This is a consequence of the chamber formula and analytic continuation used
for Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2. Assume
the weights are indexed by the **image** of the scaled restrictions
$w_\beta=k_\beta\operatorname{pr}_a\beta$ for $\beta\in P$ with $k_\beta>0$.
Supply one `Satake.Weight` per image vector and finite order of its partial
product. The input test determines the full multiplicity of that weight.

`Satake.pullWeights` keeps the test at $w_\beta$ and multiplies its scale by
$k_\beta$. `Products.pull` and `FiniteOrder.pull` use `hasL_iff` to keep the
same Euler polynomials and meromorphic functions on any subset of $P$.
`distinctWeights` keeps these tests at one representative per vector, using
the zero space of `Weight.onLevi` elsewhere. `Satake.distinct` applies `r`
to the result.

`r_representatives` compares two subsets on which the scaled restriction is
injective with equal images. For a common choice of partial products, the two
chamber sums agree term by term by `Chamber.halfShift_image`. On the dense
regular set of the pulled back products, `supported_limit` and uniqueness of
the limit give equality of coefficients. The analytic estimates imply
continuity, extending equality to all parameters. `distinct_eq` and
`distinct_limit` thus permit any full set of representatives.

`distinct_estimate` gives the real analytic and weighted integrability estimate.
`distinct_change` is the splitting formula for $V\subseteq W$ with finite
correction over $W\setminus V$ formed using `distinctWeights`. These conclusions
require the root set and Levi hypotheses of `Satake.r`. This construction does
not identify the weight vectors of an arbitrary reductive group, or prove the
finite order input for them.
