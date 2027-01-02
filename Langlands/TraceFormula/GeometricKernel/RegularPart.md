# The strongly regular part of the class expansion

`regularClasses` is the image of the rational strongly regular elements in
the set of coarse classes. A coarse class is counted once even when many
elements represent it. The complement is defined by failure to have such a
representative.

`regularPart_expansion` combines the finite support theorem of `ClassSubsum`
with the unfolding in `RegularUnfolding`. Fix a compact set in the adelic
group. Intersect the common finite set of potentially contributing classes
with `regularClasses`, and choose one representative of each remaining
class. For every test supported in the compact set, every admissible
character and every truncation parameter, the regular subsum equals the
finite sum of the corresponding rational flag integrals. The same list
works for the sum of their absolute values.

`classVariation_regular_bound` applies the individual estimates of
`RegularFlagMass` to this finite list and adds the constants. Positivity
of the summands bounds the variation for any subset of the regular
classes by that of the whole list. The constant depends on support and
parameter and is independent of the subset, test and character. This
estimate uses the rational orbit and requires no splitting hypothesis
on the regular centralizers.
