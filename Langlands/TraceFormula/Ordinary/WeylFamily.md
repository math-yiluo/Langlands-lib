# Assembly of the ordinary regular terms

In the notation of Arthur, *The invariant trace formula II. Global
theory*, JAMS 1 (1988), §4, pp. 516–517, (4.3)–(4.4), the ordinary
weighted trace combines the discrete contribution of $G$ with proper
Levi contributions from regular Weyl elements. `AtZero.family` uses
the given finite rational Levi indices and their finite regular classes
in the geometric presentations. It assumes the realization `AtZero`.
It does not prove completeness of these geometric indices or existence
of the realization.

The extra `none` index represents $G$ with weight one. Each `some`
index $(M,u)$ carries the corresponding `properTerm` with weight

$$
 w(M)^{-1}\,|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1},
$$

as implemented by `LeviDatum.coefficient`. Here $w(M)$ is the rational
normalizer index `weylOrder`. `AtZero.trace` splits the resulting finite
sum into its ambient and proper parts for any common selection of
unitary classes. `AtZero.coefficient` gives the same splitting for the
collected multiplicity traces. Both statements follow by summing over
an option type. `AtZero.occurs` shows that a class with nonzero collected
coefficient occurs in the ambient term or a proper term with nonzero
weight.

For a central subgroup of the norm-one group whose elements are central
in the full adelic group, `AtZero.trivialOn` reduces the rational
triviality required by `TraceFamily.projected_expansion` to membership
in the rational norm-one subgroup and the rational Levi subgroups. It
uses the quotient calculation for the ambient term and the dense
realization of forms for the proper terms.
