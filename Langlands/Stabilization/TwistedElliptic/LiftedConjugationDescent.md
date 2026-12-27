# Descent of conjugation through a semisimple group

`LiftedConjugation.Descent` packages three hypotheses on $\rho:C\to H$ and
a subgroup functor $Z$ of $H$. The group $C$ is semisimple, the kernel of
$\rho$ is central on all test schemes, and points of $Z$ commute with images
of $C$. These hypotheses come from asking when conjugating by a local lift
in the definition of `LiftedConjugation` gives an unambiguous answer.

`Descent.independent` compares lifts $k,l$ of the same point $b$ modulo $Z$.
After applying $\rho$, conjugation by either lift equals conjugation by $b$
on the image. Hence the two conjugation homomorphisms on points of $C$
differ by central elements. This holds after any base change of the test
scheme. By `SL2CentralExtension.eq_on_commutator_of_centralDifference`
the homomorphisms agree on the commutator subgroup. By
`relativeSemisimpleFppfPerfect` every point belongs to that subgroup fppf
locally, so the two answers agree everywhere.

`Descent.isAction` assumes in addition that every $h$ in a subgroup $K$
of the geometric adelic points of $H$ is fppf locally of the form $z\rho(k)$
with $z$ in $Z$. On such a cover, the conjugate by $k$ agrees on overlaps by
independence. `CocycleTorsor.exists_desc` descends it to a geometric adelic
point. Conversely, `Descent.test` pulls the defining cover back to any test
scheme with a lift, proving that the lift computes the descended answer.
This gives uniqueness and allows the same lift to be used for two inputs,
proving multiplicativity.

For composition, refine the two covers and multiply their lifts. The
commutation hypothesis allows the second discrepancy to move past the first
lift's image. The identity cover computes conjugation by an actual image
point. Pullback along the spectrum map of the Galois automorphism carries
both the lift and the conjugation equation to the transformed points.
