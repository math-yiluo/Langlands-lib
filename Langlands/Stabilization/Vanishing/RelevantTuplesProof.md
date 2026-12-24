# Proof with possibly irrelevant ambient data

The theorem `relevantTuples` proves `RelevantTuplesStatement` of the module
`Langlands.Stabilization.Vanishing.RelevantTuples`. It reuses
`PlacedTuple.reduce` of the module `TupleVanishingProof` and
`orbitCancellation` of the module `OrbitCancellationProof`.

`Restrictions.relevant` uses the image of each matching source class
in the ambient group over the indicated point. This gives the witnesses
for `IsRelevantAt` inside $V$. The input `outside` gives relevance at
each remaining place. `of_missing` treats an irrelevant datum by the
definition of the term and a relevant one by `LeviFibre.evaluate_zero`.

`Restrictions.sum_zero` splits on the existence of a matching tuple
for the projected data. Without such a tuple every coefficient of the
restricted transfer of any relevant point is zero by
`Restriction.support`. The proof of `no_match` sums these zeros and
uses linearity on the stable subspace. Irrelevant points already have
zero term.

With a matching tuple, `relevant` places the full orbit in the relevant
subtype. `term_eq` then gives the evaluation of a single stable form
on those points. `orbitCancellation` applies with the simply connected
real coordinates of the tuple. In both cases `PlacedTuple.reduce`
passes to the sum on the finite set with the same shift and the same
orbit multiplicities as in the calculation with all data relevant.
