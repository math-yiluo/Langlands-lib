# Controlling weighted entries on a single regular ray

For a root set \(R\) and Levi space \(U\), `ChamberRay` chooses a vector
of \(U\) whose inner product functional \(\xi\) misses the restricted
root walls. Existence follows from nontriviality of the off-wall approach
filter. All nonzero multiples of that vector remain off the walls.
Hence any limit of the weighted sum along the filter is also the limit
along the punctured ray.

Write \(n\) for the dimension of the relative space of \(U\).
`WeightedCharacter.theta_ray` gives homogeneity of degree \(n\) for each
chamber denominator. Thus along the ray the sum takes the form
\[
  t^{-n}\sum_{Q\in\mathcal P(U)}
       c_Q(t\xi)\,\theta_Q(\xi)^{-1}.
\]
Suppose the families vary with a measurable parameter \(x\), their
weighted limits exist at each \(x\), and the separate chamber functions
on this ray have `RayControl` with respect to \(p(x)\). Finite addition
and multiplication by constants give the same estimates for the numerator
sum. `RayControl.controlled_limit` proves measurability and polynomial
growth of the limit in \(1+\|p(x)\|\).

For \(U\) among the Levi spaces of \(a\), `controlled_induced` applies
this calculation to the induced family. Its limit exists by `induced_limit`
for each \((G,M)\)-family on \(a\). Each induced chamber uses an extending
chamber with the parameter pulled back by orthogonal projection, with
zero as the fallback in the definition of `inducedFamily`. It suffices
to have the estimates on this pullback for all chambers on \(a\).
`controlled_operator` applies the scalar result to one matrix entry in
varying complex Hilbert spaces. Here all matrix coefficients must form
families at every parameter to identify the bounded operator by
`Operators.inner_induced`.

This gives an internal criterion for the local weighted entries arising
in J. Arthur, *A stable trace formula I. General expansions*, §3,
pp. 47–49, (3.14)–(3.15). The chamber estimates are hypotheses.
