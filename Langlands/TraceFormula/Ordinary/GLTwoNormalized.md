# The ordinary normalized GL₂ distribution in two terms

For $G=\mathrm{GL}_2$ over a number field $F$, `GLTwo.reductive` and
`GLTwo.dimension` use the general linear group scheme theorems to supply
connected reductivity and relative dimension four. `SpectralLabel` is the
`NormalizedDiscrete.Label` on this group, and `Level` specifies an open
subgroup at each finite place. `radiusSet` takes the prescribed labels of the given
radius, using exactly the predicate in `NormalizedDiscrete.atRadius`.
`datum` is definitionally `ordinaryDatum` in the given height coordinates,
with the identity twist and trivial auxiliary data exposed for inference.

## The pointwise and integrated formulas

Take a realization `P` of `ProperTerms` for `GLTwo.family`, and an integrable
adelic test $f$. For a label $s$, the main operator $D_s(p)$ is `mainOp` on
the selected part of the canonical quotient. The proper operator $E_s(p)$ is
`exchangeOp`. It uses `NormalizedDiscrete.selected` to replace the initial
selection of `P` by the one computed from $s$, the local levels and the set
of finite places. It then applies `GLTwo.exchangeCompression` to the test
at frequency $p$. In particular, the order of operations on the proper
space is transfer, intertwining, integrated test, and compression.

`trace_piDisc_eq` gives $\operatorname{Tr}(D_s(p)) +
\frac14\operatorname{Tr}(E_s(p))$ by the rational regular-class calculation
in `GLTwoTerms`. `traceable_iff` reduces traceability of the virtual operator
to trace class of just these two compressions. `coefficient_zero_eq`
integrates the two traces separately when both are integrable.

For $J$ the set of labels at radius $t$, `atRadius_eq` gives

$$
\sum_{s\in J}\int_A \operatorname{Tr}(D_s(p))\,dp +
\frac14\sum_{s\in J}\int_A \operatorname{Tr}(E_s(p))\,dp
$$

as the value of `NormalizedDiscrete.atRadius`. It assumes `AbsoluteTraces`
for both families, meaning integrability at each label and summability of
the integrals of the absolute values of the traces $\int |\operatorname{Tr}(T)|$.
The norm bound on the integral gives summability of each series, so the sum
of coefficients separates into the two displayed series.

## The slice formula

`coefficient_zero_slice` uses `NormalizedDiscrete.coefficient_zero_eq_slice`
for a height slice with Fourier regular test, trivial action of the lifted
heights on the source space, a `FrequencyEstimate` for each of the two
families at the given label, and trace class of the two slice operators.
The unique proper index supplies the estimates for every proper component.
The result is the unweighted main slice trace plus one quarter of the
exchange slice trace.

These are specializations of `NormalizedDiscrete` using `GLTwoTerms` and
`Ordinary.Normalized`. The formulas quantify over the input label set and
radius function. They do not construct a standard intertwiner, select the
admissible labels, or establish the analytic estimates on automorphic spaces.
