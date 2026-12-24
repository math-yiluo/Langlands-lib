# The measured diagonal Levi

`MeasuredGLTwo.torusIso` identifies the Levi group scheme of the
ordinary measured family over \(\mathbb Q\) with a product of two copies
of \(\mathbb G_m\). The hypothesis is `GLTwoFamilyStatement`, and the
choice of Euclidean coordinates is the one used to define `parabolics`.

The family specifies the rational Levi image inside the adelic group.
For any two inducing parabolics over a number field, `levi_range_eq`
uses injectivity of the principal point map to recover equality of the
rational point subgroups from equality of these images. The Levis are
smooth connected closed subgroups. Thus `range_eq_of_carrier_eq` in
`EisensteinConstantTerm.UnfoldingIdentification` gives equality on all
test schemes by rational density. The representing isomorphism `leviIso`
respects the inclusions into the ambient group.

For the two singleton blocks, equality of weights gives equality of
block indices and then of the original indices. The diagonal torus
isomorphism for an injective weight therefore applies to the standard
Levi. Composing with `leviIso` for the equality `MeasuredGLTwo.diagonal`
gives the stated coordinates and `MeasuredGLTwo.isSplitTorus`.
