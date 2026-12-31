# Product charts and fibre slices

Let $c$ and $a$ be source and quotient charts with nonsingular trace Gram
matrices. Write $L$ for the source change of coordinates from the product of
the kernel and quotient parameters. The new source parametrization is
$$
(t,v)\longmapsto f(t)c(L(0,v)),
$$
where $f$ embeds the kernel parametrization $z$ into the source. The new
quotient parametrization projects $c(L(0,v))$.

The hypotheses on matrix derivatives identify the derivative of $f$ with
the restriction of the source derivative along $L(t,0)$ and that of the
projected lift with the quotient derivative. Both factors in the product
start at the identity, so the strict product rule gives the original source
derivative composed with $L$ and the coordinate splitting. Applying
`Chart.reparametrize` twice gives genuine charts and preserves nonsingularity.

The sup norm ball splits as the product of the two balls of the same radius.
For small enough radii the quotient chart is injective on this ball. Applying
`hasSlice_param` with the displayed lifts then identifies the fibre slice
with the image under $z$ of the kernel ball.
