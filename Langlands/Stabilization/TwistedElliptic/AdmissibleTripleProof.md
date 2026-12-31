# Pair equivalence and stable conorms of elliptic admissible triples

The theorem `admissibleTriple` proves `AdmissibleTripleStatement` by applying
`admissibleTriple_of_inputs` from `AdmissibleTripleReduction`. The same Weyl
group comparison enters all three assertions. For a twisted stabilizer acting
on the torus, `AdmissibleTriple.centralWeylCriterion` detects membership in the
stable group by the induced Weyl action at the mark.
`AdmissibleTriple.weylComparison_of_central` turns this criterion into a test
on the Galois discrepancies of the torus map.

## Lifting a pair equivalence

Starting with a conjugator of pairs, `ambientTori` supplies a correction in
the target stabilizer that aligns the tori. By `specialIndex` and `specialPairs`
the corrected element still carries the pairs. Its inverse carries the tori
because the two conjugation conventions are opposite. The Weyl comparison
gives matching roots and discrepancies in the Weyl group of the stable
centralizer. By `endoscopicWeyl` these discrepancies belong to the endoscopic
Weyl group, so `endoscopicTransport` gives the required comparison.

To check the descended characters, the reduction uses `endoscopicRestriction`
to lift the alignments and `preCharacter` with `adelicCoefficient` to represent
every pre-endoscopic class by a torus class. On these representatives,
`transportNaturality` and `EllipticEndoscopy.factor_character` reduce the
claim to the character equality for the pairs.

## Comparing the markings

Write $w$ for the torus map carrying the triples $U$ and $V$. The adjustment
to a twist-fixed transporter in `ambientTori` changes the representative by
a factor of the form $b^{-1}\operatorname{twist}(b)$, whose conorm is trivial.
Uniqueness of the represented conorm gives $w(c_U)=c_V$. For any compatible
isomorphism, choose a conjugator $y$ witnessing compatibility. The action of
$y^{-1}\sigma(y)$ on the target torus is the discrepancy of $w$ at $\sigma$.
The Weyl comparison puts this action in the centralizer Weyl group, and
`AdmissibleTriple.markedTorus` places the displacement itself in the stable
centralizer of the target mark.

## Recovering pair equivalence

Given stable correspondence, combine its conjugator with one witnessing
compatibility. By `AdmissibleTriple.markedTorus` a correction in the stable
centralizer makes the product normalize the marked torus. Its Weyl action
$r$ sends $w(c_U)$ to $c_V$. The corrected map $r\circ w$ still carries the
endoscopic data by `endoscopicWeyl` and `endoscopicTransport`, and stability
puts its discrepancies in the centralizer Weyl group.

Using `ambientTori` and the description of the fibers of the conorm in
`conorm_eq_iff`, the reduction realizes this map by a torus transporter whose
inverse conjugates the special points. The reverse Weyl comparison gives
`Identifies`, so `specialPairs` supplies a comparison of the special data.
Applying naturality and character factorization to the corrected endoscopic
equivalence shows that this comparison carries the pair characters as well.
