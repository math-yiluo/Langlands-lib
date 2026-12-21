# Haar normalization for the ordinary height slice

Work with `ordinaryDatum hG e`. Write $H=G(\mathbb A)$, $N=G(\mathbb A)^1$,
$A$ for the Euclidean height coordinates and $z(x)$ for `Datum.lift x` in
the positive split centre. Let $dg$ and $dn$ denote the respective
`Measure.haar` choices on $H$ and $N$, and $dx$ the volume on $A$.

## The scale

`productHaar` is the image of $dn\,dx$ by $(n,x)\mapsto n z(x)$.
`ker_split` identifies the kernel of the height map with $N$. Thus the
coordinate map is `TwistedDiscrete.HeightSplit.coordinates`, after treating
$A$ as a multiplicative group. That continuous group isomorphism carries the
product Haar measure to a Haar measure. The positive number
`haarFactor hG e` is the Haar scalar factor $r$ determined by

$$
 dg = r\,( (n,x)\mapsto n z(x) )_* (dn\,dx).
$$

`haar_eq` follows from uniqueness of Haar measure up to scaling. Moving $r$
inside the first factor gives `measurePreserving_mul_lift` with
`fibreHaar` equal to $r\,dn$. In particular, the convention for $dx$ is
fixed by the inner product in the coordinates $e$.

## The slice and quotient

`normOneSlice` includes $r\,dn$ into $H$. The height vanishes on its support
in the almost-everywhere sense of `NormalizedDiscrete.Slice.zero`.
The product formula follows by composing the inclusion with multiplication
by the positive central lift. For an almost everywhere strongly measurable
integrand, `integral_normOneSlice` writes the slice integral as $r$ times
the integral over $N$ with respect to $dn$, using the Bochner integral
convention of Mathlib.

`fibreHaar_compatible` compares the rational quotient in the convention of
`QuotientIntegration.IsCompatible`. The norm-one Haar is right invariant
by `AdelicGroupPoints.normOneHaarRightInvariant`. Start with
`normOneRationalQuotientHaarMeasure_isCompatible` and apply
`IsCompatible.smul_ambient`, keeping counting measure on the rational
subgroup fixed. The quotient measure acquires the same multiplier $r$.
By `map_quotient`, its pushforward to the quotient by the rational points
and positive split centre is $r$ times `canonicalMeasure F G`. This last
identity uses `RestrictionSplitCentre.quotientHaarMeasure` and linearity
of measure pushforward. All these identities retain $r$ explicitly.
