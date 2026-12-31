# Specialization of lifted conjugation

The relation `LiftedConjugation` in [ObstructionClass](ObstructionClass.md)
uses a lift on an fppf cover. To compare two such conjugations at an infinite
place, the lifts can live on different covers, and their inputs need agree
only after specialization.

`TransporterConcrete.lifted_congr` takes the common refinement of the two
covers and pulls that refinement back along the test morphism. The two
witnesses now lift the same point modulo the prescribed subgroup functor.
The kernel centrality hypothesis allows `lift_conj` from
[TransporterClassConcrete](TransporterClassConcrete.md) to identify their
conjugations of the common input. The second projection of the pullback is
flat and surjective, so agreement there implies agreement on the test scheme.

In `lifted_atInfinity` the test morphism comes from the projection to
$\overline F\otimes_F F_v$. The projection acts on the adelic factor and
Galois translation acts on the first factor. These algebra maps commute in
the corresponding square, which proves `Adelic.atInfinity_action_congr`.
