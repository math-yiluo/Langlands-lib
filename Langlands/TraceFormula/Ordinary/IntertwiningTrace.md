# Splitting the trace on an induced space

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 47–49, starts (3.14) with the trace of a global
intertwining weight composed with an induced action. After factoring
the family on the vectors fixed outside $V$, the weight splits into a
sum over intermediate Levis on p. 48. The results here explain how this
operator identity implies the corresponding integral identity.

For $M\le N$, `IntertwiningData` takes a weighted operator model for
each class in the central discrete support of $M$ at radius $t$ and
each relative twist $\eta$. The action takes tests on the level of $N$.
For a spherical class $\sigma$ it also takes operators $A_K(\eta)$ on
the same induced space for $M\le K\le N$. They represent the local
normalized weights. `piece` multiplies $A_K$ by the outside ratio
$r_M^K$ at the restricted twist $q\eta$ and is zero off this interval.

`WeightedOperators.pairing` is the linear map
$A\mapsto\operatorname{tr}(A\circ I(f))$ for fixed $f$. Its linearity
uses the trace ideal property and linearity of trace on trace-class
operators. `trace_split` applies this map to the finite operator identity
and multiplies by $a_{\mathrm{disc}}^M(\sigma)$. This gives exactly
`pieceTerm` for each $K$, with `localTrace` the pairing with $A_K$.

Suppose the full products are integrable and the fibre integrals of
`localTrace` agree almost everywhere with the local weighted characters
on the chosen branches. Under `HeightPairing` and `NormalizedAxes`,
`integral_piece` then gives `OutsideData.splitTerm` by the Fubini result
of `RelativeIntegral`. `integral_globalTerm` integrates the finite
operator identity, which only has to hold almost everywhere.
`integral_sum` removes ramified classes using almost everywhere
vanishing of their induced action. The resulting equality is between
unconditional sums in the same order. It does not by itself prove
summability. Construction and splitting of the intertwining operators,
the local character comparison, and the ramified vanishing hypothesis
are separate inputs.
