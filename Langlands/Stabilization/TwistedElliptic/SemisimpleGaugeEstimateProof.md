# The second-order local mass estimate

For a semisimple group over a number field and a rational gauge level $a$ of dimension $d$, the local factor $a_v$ is the gauge mass of the one-place slice divided by the additive mass of the closed unit ball. The same additive Haar measure normalizes the gauge in rational tangent coordinates via shrinking open balls, so its scale cancels in this quotient.

In `semisimpleGaugeEstimate`, we first take the positive constant $C$ supplied by the [uniform order estimate](../../GroupScheme/Rational/SemisimpleOrderEstimateProof.md) for dimension $d$. The [good reduction formula](SemisimpleGaugeGoodReductionProof.md) then writes $a_v$ at almost every finite place as $\#H(k)/q^d$, where $k$ is a finite field of size $q=Nv$ and $H$ is semisimple over $k$ with Lie dimension $d$. Both $H$ and $k$ may vary with $v$ because $C$ depends only on $d$. Applying the estimate at each such place gives

$$
|a_v-1|=\left|\frac{\#H(k)}{q^d}-1\right|\leq \frac C{q^2}=C(Nv)^{-2}.
$$

The last equality converts the natural square in the denominator to the real exponent in the gauge estimate. No additional places are excluded.
