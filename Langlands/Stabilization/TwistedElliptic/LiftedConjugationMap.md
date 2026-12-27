# Compatibility of conjugation along the map of covers

For a torus resolution `R`, `R.conjugatedLift a` is the homomorphism on
points of a test scheme obtained by applying `R.lift` and then conjugating
by an ambient cover point `a`. This construction compares the local lifts in
`LiftedConjugation` for the two maps `P.stableCover` and `P.ambientCover`
of an adelic pair `P`. By definition the former is `R.lift` followed by the
latter.

## Rigidity on test schemes

`AdelicPair.conjugatedLift_eq` says that two such homomorphisms agree if
their projections to `P.H` agree on every refinement of the test scheme.
Indeed, the kernel of `P.ambientCover` is central. The map factors through
the central isogeny from the ambient simply connected cover, followed by
two closed embeddings. Thus on each test the two homomorphisms have
pointwise quotient in the center. They agree on the abstract commutator
subgroup by `SL2CentralExtension.eq_on_commutator_of_centralDifference`,
a lemma for arbitrary groups. It uses the fact that this quotient is itself
a homomorphism into a commutative group.

The stable simply connected cover is semisimple. Its connected reductive
structure and finite center persist on geometric fibers by
`IsConnectedReductive.baseChange_fieldPoint` and `HasFiniteCenter.baseChange`.
Consequently `relativeSemisimpleFppfPerfect` supplies, for each stable cover
point, an fppf covering family on which the point belongs to the abstract
commutator subgroup. The preceding comparison applies there, and
`RelativeDerived.fppfCover_hom_ext` descends the equality.

## The two local lifts

Suppose `k` and `l` lift the same `b` for stable and ambient conjugation,
respectively. Projecting conjugation by `R.lift(k)` and by `l` gives the
same answer on the stable cover image. In the first case the discrepancy
between `b` and the projected conjugator centralizes the enlarged stabilizer,
which contains the projected conjugates. In the second case the discrepancy
is central in the enlarged ambient group. Both projected maps therefore
act by conjugation by `b` on that image. This argument holds on every
refinement. Rigidity gives `conjugatedLift_compare`.

Over a number field, `AdelicPair.liftedConjugation_map` assumes
`LiftedConjugationStatement`. Given stable lifted conjugation by an element
of the enlarged stabilizer, use existence for the ambient action to obtain
an ambient local lift. Pass to a common fppf refinement of the two witnesses
by `SubgroupFunctor.exists_fppf_refinement`. The comparison just proved
makes the ambient conjugator on this refinement a witness for the images of
the prescribed stable input and output under `wideMap R.lift`.
