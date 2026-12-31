# First-order scalar corrections and the induced limit

Arthur, *Canonical normalization of weighted characters*, §2, pp. 6–7,
compares normalizations in the proof of Lemma 2.1 by introducing root
factors with value one and derivative zero. Such comparisons enter the
operator splitting after (3.14) in *A stable trace formula I. General
expansions*, pp. 47–48. This module proves a version suited to estimates
on rays at intermediate Levi spaces.

`RootJet R` selects a subset of the roots and a function of one real
variable for each root in it, with value one and derivative zero at the
origin. `act` multiplies a chamber entry by the factors for the roots in
that chamber. `half` uses the normalized square of a half shift divided
by the normalized full shift, whose first derivative vanishes by
`WeightedCharacter.correction_jets`.

For \(U\le a\), `induced_act` commutes this operation with induction on
the chambers of \(U\). Nested projection identifies the root arguments.
A root present only in the fine chamber restricts to zero on \(U\),
since otherwise its negative would belong to both the coarse and fine
chambers. The extra factor therefore equals one.

`limit` applies `HasWeight.correct_of_deriv_zero` to the induced family.
Approaching off the walls gives nonvanishing of all theta denominators,
so uniqueness of limits identifies the result with the original
`inducedValue`. The corrected family need only have the resulting limit.
`ChamberRay.controlled_corrected` then uses the controlled ray argument
on the corrected entries. Uniform estimates on the correcting factors
themselves are unnecessary.
