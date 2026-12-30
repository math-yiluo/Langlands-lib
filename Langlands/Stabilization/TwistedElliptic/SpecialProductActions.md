# The product for a special comparison

This part of the geometric comparison proves `Translation.specialProduct`
for a translation relative to the test maps of the identity inner form.
It assumes the comparison identifies the two diagonal subgroups on each
cover and induces the given map on adelic classes.

The test maps carry the source cochain to an element centralizing the
target stable subgroup by `TestIso.Matches.centralizes`. Thus the two
centralizing terms can be discarded when lifting the stable Galois
comparison. `stable_galois` and `Translation.stable_twist` then supply
the stable conjugation identity.

For the ambient identity, discard the central terms in the two residual
actions. The remaining source element is matched to the product of the
transported cochain and the matched torus element. The test maps transfer
its local conjugation witnesses by `TestIso.Matches.lifted`. Composing
with `ambient_galois` gives the action of the product calculated in
`Translation.ambient_element`. Its first factor acts by inner conjugation,
leaving exactly the target residual action. The other assertions are the
formulas for the translated factorization, including `toral_twist` and
`quotient`.
