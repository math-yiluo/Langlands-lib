# Rank-one estimates for normalizing coefficients

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, (3.7)–(3.10) and Lemma 3.2 on pp. 42–45, compares the outside
coefficient with a fixed-parabolic global term and local coefficients.
This module derives a sufficient condition for the estimates on those
inputs by applying splitting to the individual root directions.

## Scalar data and conclusion

Use the positive root coordinates for both signs. Write
$H(f,t,v)=f(t)^{-1}f(t+v)$. For the included factors $s$ and the
complete product $u=rs$ define the two slopes

$$
 b_\beta(t)=\left.\frac{d}{dv}\right|_0
   \big(H(s^-_\beta,t,v/2)-H(s^+_\beta,t,v/2)\big),\qquad
 c_\beta(t)=\left.\frac{d}{dv}\right|_0 H(u^+_\beta,t,v)^{-1}.
$$

`localSlope` computes the difference of the derivatives individually,
which equals the first expression at regular points. `fixedSlope`
computes the second. `SlopeEstimate` asks for an extension from each
regular domain to a real analytic function on $\mathbb R$ whose norm is
integrable against $(1+|t|)^{-N}\,dt$ for some natural number $N$.
The exponent may depend on the root and on the slope.

`estimate_rank_one` assumes both scalar estimates, open dense regular
domains, regularity of $r,s$ there, and reciprocity of $rs$. It gives
analytic extensions with weighted integrable norm for the coefficients of
$r$ on every Levi and agreement with the regular formula. It does not
assert the scalar estimates or the functional equation for particular
automorphic factors.

## Proof

The derivative formula of `OutsideRootFactors` writes a coefficient
as a finite polynomial in the slope differences, with coefficients given by
the limits of the chamber polynomials `wallProduct`. The definition
`polynomial` substitutes the proposed scalar extensions in that formula.
Doubling the direction of approach multiplies a numerator of degree $j$
by $2^j$ and its denominator by $2^n$ in relative rank $n$. Uniqueness
of the limit forces the geometric coefficient to vanish for $j\ne n$
(`wall_degree`).

For a singleton root set there are just the constant and linear terms.
A nonzero linear term requires rank one. The active root coordinate then
gives a continuous linear equivalence with $\mathbb R$. Its pushforward
of Haar measure is Haar, and its operator norm compares the two weights.
This proves `estimate_single` by `AnalyticEstimate.comp_equiv`.

To pass to a disjoint union, `affine` supplies an auxiliary factor
$1+v b_\beta(t)$ with the desired derivative. Taking this factor on
the negative side and $1$ on the positive side realizes the polynomial
as a family limit. Projecting to a face preserves each active coordinate,
so the product splitting gives exactly `polynomial_union`. Induction using
`estimate_combine` proves `estimate_polynomial`. This avoids any assumption
of pointwise polynomial growth of the slopes. Finally `extends_raw` and
`extends_fixed` identify the respective polynomials on regular parameters,
and `estimate_of_extensions` performs the outside induction.
