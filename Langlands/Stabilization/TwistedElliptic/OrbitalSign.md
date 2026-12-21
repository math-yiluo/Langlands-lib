# Kottwitz signs of adelic endpoints

Labesse (2004), §V.2, p. 524, weights an adelic transporter \(x\) by
\(e(I_x)\). The component used to compute the local sign is the neutral
component. Indeed the stable centralizer is the product of this component
and the fixed centre in Lemma II.1.4. Conjugation by \(x_v\) identifies its
neutral component with that of the full twisted centralizer of the endpoint
\(\delta^x_v\). The latter description only needs the endpoint over the
completion, even when the coset has no representative over that field.

`OrbitalSign.finite` and `OrbitalSign.real` project the adelic point to
the completion and express it as a rational point of the base change.
`neutral` takes the identity component of the schematic equalizer there.
`HasFiniteSign` and `HasRealSign` require quasi-semisimplicity, connected
reductivity of the ambient and neutral groups, and a quasi-split inner form
of the latter. They use the conventions of
`Langlands.GroupScheme.KottwitzSignProductFormulaStatement` for the
sign of Labesse (1999), Definition 1.7.1, pp. 36–37. At a finite place the
exponent of \(-1\) is the split rank of the quasi-split form minus that of
the neutral group. At a real place it is half the corresponding difference
of positive indices of the Killing forms. Complex places contribute one.

`HasSign` requires the finite-place signs to be one off a finite set and
multiplies all the factors. `value` selects a sign when one exists and
defaults to one otherwise. `value_spec` unfolds this choice under existence.
`value_eq` uses uniqueness to identify it with any specified sign.

`OrbitalSignStatement` asks for existence and uniqueness at every adelic
endpoint of a stable coset attached to a quasi-semisimple rational point,
and invariance under right translation. For the rational point itself
it asks for existence, uniqueness and value one. This last assertion is
the reciprocity law in Labesse (1999), Lemma 1.7.2, used in Labesse
(2004), §V.2, p. 525. The statement concerns the sign in the integrand,
independently of the normalization of the measure.
