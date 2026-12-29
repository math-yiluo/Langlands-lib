# Evaluating the classes of related special cosets

`specialRelatedReduction` proves `SpecialRelatedReductionStatement` from
`SpecialFactorTransfer`. Its two inputs are special space descent (obtained from
`SpecialSpaceStatement`) and the existence of matching defect data for related
cosets (`SpecialFactorTransferStatement`).

For a fixed representative, `Enlargement.Factorization.classOf_defects` uses
`Descent` twice. The representative transports the special point to the endpoint,
and some factorization represents the class assigned to the coset. At this
endpoint `transporterClassStatement` gives a common class for all factorizations.
It also gives local constancy and the cycle condition for any solutions of the
stable and ambient equations. Hence the triple from the specified solutions
represents the assigned class.

For the given canonical comparison, choose an alignment, a correction and an
induced transport. Apply the transfer hypothesis to the two cosets using descent
on both sides. The preceding lemma identifies the two assigned classes with the
classes of the resulting triples. The equality now follows from `Matches.onH0`
in `ToralFactorTransfer`, since the map on cohomology of the chosen transport
agrees with the canonical comparison.
