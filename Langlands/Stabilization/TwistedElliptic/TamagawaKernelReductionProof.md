# From matching scalar diagonals to traces throughout a corner

`goodPlaceKernelReduction` proves `GoodPlaceKernelReductionStatement`
in arbitrary universe. It assumes `GoodPlaceKernelMatchingStatement`,
including its local identifications, matching of nonidentity integrals
and trace class condition at subgroup indicators. The argument constructs
the operator families required by `GoodPlaceTraceComparisonStatement`.

## One group

`GaugeLevel.hasCornerTrace_of_awayFactor` works with a semisimple group
and a given fundamental domain \(D\). The pushed-forward measure is Haar
by the level's covolume condition. The adelic modular character is trivial
by connected reductivity, giving right invariance. By
`GaugeLevel.strip_eq_of_semisimple`, the real mass of the restriction
\(m\) to \(D\) is \(a.t\). Positivity of this number rules out infinite
mass. Second countability gives separability of \(L^2(m;\mathbb C)\).

Apply `exists_domain_action` and `exists_corner_convolution` with the
projection \(p\), insertion \(j\) and away factor \(w\). Each corner
element \(b\) underlies a Schwartz–Bruhat test, so
\(g_b(x)=w(x)b(p(x))\) is continuous with compact support. The integrated
action gives \(R,T\) with the adjoint, norm and product laws and realizes
\(T(b)\) on each vector by the periodization of \(g_b\) over the rational
image subgroup. In particular \(g_b(1)=b(1)\).

For \(\nu(K)=1\) the unit of the corner is precisely the unscaled
indicator \(1_K\). Hence the away factor's trace class hypothesis applies
to \(T(1_K)\). Since \(T(b)=T(1_K)R(b)\), the trace ideal property
gives trace class for every \(T(b)\).

`real_diagonal_of_kernel` supplies an integrable real diagonal \(v_b\)
with pointwise sum
\(\sum_q \operatorname{Re} g_b(x^{-1}qx)\) and integral
\(\operatorname{Re}\operatorname{tr}T(b)\). The integrand defining
`awayRemainder` is therefore \(v_b(x)-\operatorname{Re} b(1)\).
Integrating the constant gives
\[
 \operatorname{Re}\operatorname{tr}T(b)
   = a.t\,\operatorname{Re} b(1)+a.\mathrm{awayRemainder}(D,p,w,b).
\]

## Both groups

Use the cofinite set of places from the matching premise. At each such
place the local modular character equals the adelic character under
insertion, so every local Haar measure is right invariant and hence
inversion invariant. On the first group the projection splits the
insertion by `atPlace_ofPlace_same`. On the quasi-split model the
projection also applies the inverse local isomorphism and the insertion
first applies the forward one, which again gives a splitting. Simple
connectedness of the model gives the required semisimplicity.

Apply the one-group lemma on the two given domains. For every element
of the chosen corner, the matching premise identifies the two scalar
remainders on its underlying test function. Function extensionality
allows the first remainder to serve for both groups. The subgroup and
normalized Haar measure were arbitrary at that place.
