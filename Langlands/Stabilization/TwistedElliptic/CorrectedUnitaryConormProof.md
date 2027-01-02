# Comparing geometric conorms with the identity class

`correctedUnitaryConorm` proves `CorrectedUnitaryConormStatement`. The calculation is geometric up to the last step on the source. It uses the torus adjustments in `AdmissibleTripleReduction` and `EndoscopicIndexReduction` with arbitrary representatives in place of the points of admissible triples.

## Two directions of the torus comparison

Suppose a transporter carries two ambient tori and sends the mark of the first point to the mark of the second. By `ambientTori`, multiplication on the left by a target torus element gives a twist-fixed transporter with the same action on conorms. It carries the first point to a torus element with the same conorm as the second. The criterion `conorm_eq_iff` gives the last torus correction, and hence a twisted conjugator inducing the prescribed action on marks.

Conversely, given a twisted conjugator between toral points, multiply it by an element of the stable centralizer of its endpoint to align the tori. Replacing the inverse of this new conjugator by a twist-fixed representative changes the endpoint by twisted conjugation by a torus element. This preserves the conorm. For two translates of the unitary identity represented in the same torus, the resulting map belongs to the ambient Weyl group, so the nonempty set of such marks lies in a single finite orbit. The empty set is handled separately.

## Following links

A link supplies a compatible isomorphism, so the linked point is geometrically conjugate to the image of the mark under the induced torus map. If that point lies over the identity, the two toral representatives are conjugate in the endoscopic group. `adjust_mark` modifies this conjugator by an element of the stable centralizer so it normalizes the torus. Its endoscopic Weyl action also belongs to the ambient Weyl group. Composing the two torus maps and applying the first direction above recovers a geometric translate of the identity on the source. Conversely, a geometric translate gives a mark on the target by the same torus comparison.

The chart excludes every special point from these translates, which proves the assertion for old triples. For a corrected lift, cancel its chosen translation and use `PrenormTransport.phi_endpoint` to move between the chart and the rational group. The full centralizer at the identity is stable, so the geometric transporter gives stable conjugacy. The reverse implication uses just the transporter from stable conjugacy.
