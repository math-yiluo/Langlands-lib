# Open tests at a single place

`Fibres i π U V W` requires that $π$ take $V$ into $W$ and that each
$z\in W$ have a lift $y$ with $i(t)y\in V$ exactly when $t\in U$.
For a closed inclusion and the fppf quotient by its range, `exact_points`
and `inj_points` give the kernel and injectivity conditions on every
coefficient algebra.

Use the [adapted local parameters](GaugeParameters.md). At radius $r>0$ take
$U,V,W$ to be the images of the three parameter balls. In `local_fibres`
projection forgets the kernel coordinate and maps the transverse parameter
to the quotient chart. If $z=π(s(y))$, take the lift $s(y)$. Injectivity
of the quotient parameters on the ball forces the transverse parameter
of every element over $z$ to be $y$. Cancelling $s(y)$ and using
injectivity of $i$ gives exactly the kernel test. Conversely, the two
parameters belong to the middle ball by `split_ball`.

`frame_limit` gives openness and injectivity for small radii. It evaluates
the mass of the image in the one-place subgroup using
`LocalGaugeMeasure.toTrace`. If $X$ is the prescribed family of tangent
matrices and $Y$ the family used by the chart, the limit of this mass
divided by `gaugeBall` is the quotient of the two `gramFactor` values for
$\det\operatorname{Gram}(Y)$ and $\det\operatorname{Gram}(X)$, in that
order. The trace normalization scales the measure by the second value,
while the density in the new chart is the first.

`completion_tests` uses the given bases on the kernel and quotient, giving
limit one for each. For the middle group the new frame uses the extended
basis, giving `factor` with the determinant of its trace Gram matrix as
numerator argument. `tests` specializes this result to both types of
place with the normalized local absolute value.
