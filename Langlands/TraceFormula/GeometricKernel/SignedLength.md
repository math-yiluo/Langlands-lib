# Signed length for opposite cuts

Let the linear parts of a system of affine cuts admit an `OppositePair`.
In its coordinate write $y$ for the right level and $x$ for the left
level divided by the negative slope of the left form. Assume the facet
weight vanishes off a compact set.

`facetWeight_eq_intervalWeight` gives the exact pointwise identity

$$
  w(t) = \mathbf{1}_{[x,y]}(t) - \mathbf{1}_{(y,x)}(t).
$$

A constant cut cannot be violated by `level_nonneg_of_linear_zero`.
The remaining two violations are $y<t$ and $t<x$. Counting them in
each of the four cases proves the identity. In particular, at coincident
endpoints the weight is one on the singleton and zero elsewhere.

`OppositePair.scale` is the strictly positive Haar factor relating the
pushforward under this coordinate to Lebesgue measure. By uniqueness of
Haar measure and integration of the two interval indicators,
`integral_eq_signedLength` gives the integral of the facet weight as
this factor times $y-x$, including reversed endpoints.

This is an internal integration lemma for regular rank-one geometric
weights. The strict endpoints come from the parabolic cutoff convention.
