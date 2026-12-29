# A common truncation ray at fixed finite level

`HasHighMaximalIntegrals` requires a single real threshold $c$ for a family of smooth rational representatives. For every truncation parameter $T$ with $\alpha(T)>c$ at each simple relative root, the one-sided cutoff products must be integrable on all maximal parabolic quotients for every ordered pair of rows. The cutoff is applied to the second row.

## Choosing the ray

`exists_high_positive_ray` takes $v=1\otimes\nu$ for the chosen cocharacter $\nu$. On every simple relative root its value is a positive integer, hence at least one. The base $(\max(c,0)+1)v$ lies above $c$. The argument also applies when there are no simple roots.

`HasHighMaximalIntegrals.exists_ray` uses the larger of the integrability threshold and the threshold from `exists_arthurProjectionRay`. At each nonnegative displacement $a$, the value of every simple root at $T_0+av$ is at least its value at the base. Thus a single family of Arthur projections has the required integrability along the full forward ray.

## Counting consequence

`HasHighMaximalIntegrals.eigenrowBound` applies `IsArthurProjectionRay.eigenrowBound_of_maximal` from `MaximalFaceCount`. The level is compact open and its finite adelic image lies in the chosen maximal compact. An orthonormal family of represented discrete eigenrows for an adapted frame must cover the sector in question by its closed span. Restriction of each representative gives the required almost-everywhere identity on the norm-one quotient. Vanishing of the lower constant terms and polynomial mode bounds on each face for every starting coordinate remain hypotheses. The resulting polynomial bound counts the fixed discrete spectrum in that sector.

## Applying the maximal cutoff integrability statement

`IsMaximalFaceCompact.high_integrals` specializes `MaximalCutoffIntegrabilityStatement` to a family of represented eigenrows at a common level and frame, assuming their lower constant terms vanish. The conclusion is `HasHighMaximalIntegrals` from `MaximalFaceLevel`.

The compact data supply the Iwasawa and positive-torus hypotheses. The threshold in the integrability statement is chosen before the pair of representatives and the maximal face. For a face $S$ the defining filter gives the simple-root inclusion and the cardinality of the complement. `VanishingLowerConstantTerms.strict` supplies the vanishing on every strict subset of $S$ for the second row, to which the cutoff is applied. This leaves the same threshold for all ordered pairs and faces.
