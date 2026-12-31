# A necessary support condition for simultaneous elliptic stabilization

`EllipticStabilizationSupportStatement` is an implication derived from the formulation of simultaneous matching in `EllipticStabilizationStatement`. Fix a number field, a connected reductive group with twisted inner form data, a quasi-semisimple origin and a split regular twisting automorphism $\theta$.

If simultaneous elliptic stabilization holds in this universe, then every rational elliptic point belongs adelically to the closure of the set

$$
\{z\delta \mid z\in A_G^{\theta,+},\ \delta\text{ admits a special prenorm locally everywhere}\}.
$$

Here $A_G^{\theta,+}$ denotes `positiveTwistedCentre θ`. The condition on $\delta$ uses `Enlargement.LocallyEverywhere` and allows any special geometric point with any stable model, resolution and compatible enlargement. The conclusion quantifies over neighbourhoods and allows the data to vary with the neighbourhood.

The motivation comes from the zero family of endoscopic functions. A test supported away from all these translates would match that family, so the asserted trace identity would force its elliptic trace to vanish. A nonnegative test positive at a rational elliptic point probes this consequence. This is an internal consistency condition on the formal identity and makes no assertion of transfer existence.
