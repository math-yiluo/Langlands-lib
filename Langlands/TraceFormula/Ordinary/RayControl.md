# Measurability and growth of limits along a ray

`RayControl` equips functions \(f_x(t)\) of a real ray parameter with
`RayDisks` and a representative \(v(t,x)\) measurable in \(x\) at each
fixed \(t\). For each \(x\) the representative must agree with \(f_x\)
on some neighborhood of zero. No uniform neighborhood or measurable
choice of holomorphic extension is required.

Constants, sums and products have this property. For a pair of disks take
the smaller radius. Its reciprocal is bounded by the sum of the two
reciprocals. The triangle inequality and multiplicativity of the norm
give the required bounds on the smaller disk. Products and sums of the
representatives preserve the germ identity. Induction gives the result
for finite sums.

If \(t^{-n} f_x(t)\) tends to \(z(x)\) through nonzero real \(t\) at zero
for every \(x\), `controlled_limit` proves measurability and polynomial
growth of \(z\) in the prescribed parameter. The measurable functions
\(t^{-n} v(t,\cdot)\) converge pointwise along the countably generated
punctured neighborhood filter. For growth,
`WeightedCharacter.coefficient_of_tendsto` identifies the limit with
the \(n\)-th derivative at zero divided by \(n!\). The derivative has
polynomial growth by `RayDisks.derivative_bound`.

The motivation is the finite sum of normalized chambers over homogeneous
denominators in the split weighted traces of J. Arthur,
*A stable trace formula I. General expansions*, §3, pp. 47–49,
(3.14)–(3.15). This internal estimate presupposes existence of the limit.
