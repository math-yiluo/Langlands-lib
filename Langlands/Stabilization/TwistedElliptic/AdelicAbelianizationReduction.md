# The adelic coset class and a reduction of abelianization

`AdelicPair.cosetAb` chooses the unique class computed in a fixed connected
enlargement `P` of a torus resolution `R`. It uses `P.Comparison`,
`LiftedConjugationStatement` and `WideCentralProductCoverTorusStatement`.
The defining uniqueness result is `existsUnique_cosetClass` from
`ChangeRepresentative`. Its remaining hypotheses are supplied by the
centralizer calculations of `AdelicPairTori` and the compatibility theorem
of `LiftedConjugationMap`.

Under `GeomAdelicTorsorStatement`, `hasAb_iff_cosetAb` identifies the
unrestricted relation `R.HasAb c z` with `P.cosetAb hc ha hd c = z`.
Indeed `hasAb_iff_cosetClass` from `ChangeEnlargement` allows the computation
in this particular `P`. The graph characterization gives both existence and
uniqueness. In particular it identifies the outputs of the construction for
any choices of enlargement and comparison for the same resolution.

## The five clauses

`AdelicPair.abelianization` derives `R.Abelianization` from the preceding
inputs and `AdelicCoverTorusProductNhdsStatement`.

1. In every enlargement `Q`, `nonempty_factors` applies because the stable
   torus is maximal. For each factorization, `exists_represents` gives a
   class and `triple_mem_cycles` verifies the cycle condition for every
   defect pair. The cover torus preimage, the two fixed point relations and
   compatibility under the lift apply to this same `Q`.
2. The graph of `cosetAb` gives the class of each coset as above.
3. `exists_continuousAmbientHom` supplies a continuous homomorphism whose
   graph is precisely `HasAmbientAb`. Its geometric decomposition input
   follows from the central product version by taking the subgroup, the
   noncentral factor and the open subgroup all equal to the original group.
   On each test the central factor may then be `1`. The neighborhood input
   concerns actual adeles and enters the continuity argument of
   `AmbientContinuity`.
4. `AdelicCoset.existsUnique_isTranslate` gives the right translate of the
   left coset.
5. `TorusResolution.hasAb_translate` computes the translated class by
   multiplying the original class on the right by the image of the ambient
   class under `R.fromAmbient.onH0`. Its torus fixed point hypothesis holds
   for every enlargement by `ambient_fixes_torus`.

Finally `adelicAbelianization_of_geometric_inputs` specializes to a stable
rational pair. It uses `AdelicCosetStatement` for the existence of an adelic
pair and its comparison. Together with the four geometric and topological
statements above this implies `AdelicAbelianizationStatement`. This is a
conditional reduction derived from the graph definitions in
`AdelicAbelianization`.
