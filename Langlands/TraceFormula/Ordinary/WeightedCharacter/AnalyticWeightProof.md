# The weighted limit as a Taylor coefficient

`analyticWeight` proves
[`AnalyticWeightStatement`](AnalyticWeight.md). This is the analytic
step for parameter-dependent chamber sums in Arthur, *Canonical
normalization of weighted characters and a transfer conjecture* (1998),
Proposition 2.3. The proof uses the assumed existence of the weighted
limits on a neighborhood of the parameter.

Write \(k=\dim_{\mathbb R}\mathfrak a_M^G\) for the dimension of
`relativeSpace R a`. The chamber basis in `GMFamilyChamberCoordinates`
has one vector for each simple root. In `theta_ray` the product of the
corresponding linear factors gives
\(\theta_S(t\xi)=t^k\theta_S(\xi)\), with the volume unchanged. Thus
the punctured ray through a regular \(\xi\) lies in the common domain of
the chamber quotients. Restricting the weighted limit to this ray in
`HasWeight.ray_tendsto` gives

\[
 \lim_{t\to0,\ t\ne0}t^{-k} A(y,t)=z(y),\qquad
 A(y,t)=\sum_S c(y,S,t\xi)\theta_S(\xi)^{-1}.
\]

`coefficient_of_tendsto` identifies this limit by strong induction on
\(k\). For every \(i<k\), multiplication by \(t^{k-i}\) gives zero
as the limit of \(t^{-i} A(y,t)\). The induction hypothesis then kills
the coefficient of degree \(i\). After Taylor expansion through degree
\(k\) and division by \(t^k\), the only terms are the degree \(k\)
coefficient and \(t\) times an analytic remainder. Uniqueness of the
limit gives \(z(y)=\partial_t^k A(y,0)/k!\), including when \(k=0\).

The continuous linear substitution \((y,t)\mapsto(y,t\xi)\) and
finite summation give joint real analyticity of \(A\) at \((x,0)\).
This holds at \((y,0)\) for all nearby \(y\), so the coefficient
identity is an equality of germs at \(x\). In `analyticAt_ray_deriv`
the chain rule identifies differentiation in \(t\) locally with
evaluation of the Fréchet derivative on \((0,1)\). These operations
preserve analyticity. Induction and restriction to \(t=0\) now give
analyticity of the coefficient in \(y\), hence of \(z\) at \(x\).
