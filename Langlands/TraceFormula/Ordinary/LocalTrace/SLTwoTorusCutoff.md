# Cartan truncation along a translated split torus

`SLTwoCartan` gives an entrywise test for membership in the truncation
set. Here it yields the comparison between the actual cutoff and the
function $\sigma$ in `SLTwoGeometric` for fixed $x,y\in\mathrm{SL}_2(F)$.
The field has an ultrametric norm. No assumption on the residue characteristic
is needed.

Let $t=\operatorname{diag}(a,a^{-1})$, $s=\log\|a\|$, and write $L,U$
for `pointLower F x y T` and `pointUpper F x y T`. In each entry of
$x^{-1}ty$ there are two terms, `torusSummand` with indices zero and one.
The logarithms of the respective maxima of their absolute values are

$$
  A=s-H_B(x)+H_{\bar B}(y),\qquad
  B=-s+H_{\bar B}(x)-H_B(y).
$$

Indeed, the adjugate formula identifies the column maxima of $x^{-1}$
with the reversed row maxima of $x$. The maximum of the absolute values
of an outer product is the product of the maxima. All row maxima are
positive because the determinant is one. These facts give `bounds`.

If $x^{-1}ty$ is in the truncation set, each sum has norm at most
$\exp(|T|)$. Subtracting either term by the ultrametric inequality shows
that $A\le r$ and $B\le r$ are equivalent for every $r\ge |T|$.

* For $L\le U$, at least one bound holds at $r=|T|$, so both hold.
  Conversely the two bounds imply membership by addition. Thus
  `torus_mem_iff` identifies the condition with $L\le s\le U$, including
  both endpoints. `truncation_eq_sigma` converts this to the value of the
  complex cutoff. `eventually_points_ordered` verifies the hypothesis
  for all sufficiently large positive $T$ at fixed $x,y$.
* For $U<L$, membership forces $A,B\ge |T|$. Applying the equivalence
  at $r=A$ and $r=B$ gives $A=B$, hence $2s=L+U$. This is the necessary
  condition `height_eq_midpoint_of_mem`. It does not assert that every
  torus point at that height passes the cutoff.

The calculation is pointwise. The assertion about large $T$ gives no
exchange of limits and orbital integrals.
