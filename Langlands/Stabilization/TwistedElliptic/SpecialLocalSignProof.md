# The local signs of a special endpoint

`specialLocalSign` proves `SpecialLocalSignStatement` from
[SpecialOrbitalReduction](SpecialOrbitalReduction.md). It justifies the
individual finite and real signs in the special orbital integral of
J.-P. Labesse, *Stable twisted trace formula: elliptic terms* (2004),
§V.3, pp. 525–526. The argument derives local quasi-semisimplicity from
the special point and the transporter in the central enlargement of §IV.2,
pp. 513–514.

## The endpoint over an algebraically closed field

Take a representative $x$ of the special coset. Descent makes $x$ a
transporter for the given endpoint $\delta$. Write $q$ for the special
point and choose $p$ over $\bar F$ with $\phi(p)=q$ by inverting the
chart. At a geometric point of the geometric adele spectrum,
`SpecialEndpoint.geometric` lifts to the cover on which $x$ is a product
of a central factor and the image of a quasi-split group point. The
central factor is fixed by the extended twist and cancels from the
transporter equation. The original group embeds as a closed subgroup
in the enlarged chart, so the comparison can be read in the quasi-split
group. Write the resulting conjugator as $\psi(y)$ using surjectivity of
the chart on the test scheme. The equation becomes
\[
 \psi(y)\phi(\delta)=q\,\theta^*(\psi(y)).
\]
The twist compatibility and injectivity of the group chart give
$y\delta=p\theta(y)$ on that test scheme.

For a projection $\varphi:\mathbb A_F\to K$, the chosen embedding of
$\bar F$ into $\bar K$ and $\varphi$ followed by $K\to\bar K$ define
one map on $\bar F\otimes_F\mathbb A_F$. Its restrictions take the
diagonal $p$ and the extended $\delta$ to the two points needed for
[SpecialEndpointPair](SpecialEndpointPair.md). The preserved pair at the
special point thus proves `projected_quasiSemisimple` at the projected
endpoint. This also works when the point is singular.

## Sign witnesses

Apply the projection result to each finite and real completion. The
neutral twisted centralizer is reductive by `neutralReductive`, so the
existence results in [OrbitalSignReduction](OrbitalSignReduction.md)
apply. For uniqueness use the identity isomorphism of the neutral group
in `HasFiniteSign.eq_of_iso` or `HasRealSign.eq_of_iso`. These comparisons
use uniqueness of the quasi-split inner model. The conclusion concerns
each place separately. Finiteness of the exceptional set of places is a
separate assertion.
