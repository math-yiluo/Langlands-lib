# Failure of the elliptic pair identity by adelic isolation

`pairExpansionObstruction` proves `PairExpansionObstructionStatement`.
Its second conjunct is also available as `not_pairExpansionStatement`.
The conclusion applies to the precise formulation `PairExpansionStatement.{0}`
in `PairExpansion`. The argument tests that formula directly.

## Existence of the measures

The formula quantifies over stable measures $N$. To obtain an instance of
the asserted equality we must have such an $N$ for the very group used in
the example. `StableMeasures.exists_of_transport` proves existence in general.

At each rational elliptic point choose one torus resolution and one
connected enlargement using `torusResolution` and `adelicCoset`. Choose a
connected Tamagawa measure on the subgroup of that enlargement. It is a
Haar measure, so `adelicTransportExists` supplies the stabilizer measures
and `AdelicPair.isTransport_iff` gives their normalization. On the ambient
group of the enlargement choose another connected Tamagawa measure. The
comparison of cosets converts the countable orbit cover of
`orbitCountability` into a countable family of presentations. Closedness
of the stabilizers now allows `AdelicPair.exists_measures` to construct
the required homogeneous measure. Its normalization is witnessed by the
resolution and enlargement just chosen. Choosing these measures at all
elliptic points gives $N$. No independence of enlargement is needed here.

## A test with positive trace

Use `pairExpansionUnitaryGeometric` over $\mathbb Q$. The identity is
elliptic, the twist satisfies split regularity, the positive twisted centre
is trivial and no geometric translate of the identity is special.
`SpecialSupport.isolation_one` gives a neighbourhood $U$ of the adelic
identity containing no point with a special prenorm locally everywhere.

`PairExpansion.trace_pos_terms_zero` chooses rational representatives
$\Gamma$ including the identity using `gamma_mem`. The lemma `test_near`
gives a test $f$ vanishing outside $U$ whose real part is nonnegative
everywhere and strictly positive at the identity. Use `rationalExpansion`
for existence of the elliptic measures $M$ and summability of the rational
series with trivial character. Then `trace_pos` applied to the identity
representative gives
$$
  0 < \operatorname{Re}\bigl(M.\mathrm{ellipticTrace}(\Gamma,1,f)\bigr).
$$

## Vanishing term by term

Every endpoint in a special space admits the corresponding special
prenorm locally everywhere by `locallyEverywhere_iff` and
`specialSpaceStatement`. It is outside $U$. Since the positive twisted
centre is trivial, every central translate of this endpoint is still
outside $U$. The test therefore vanishes at every such translate. Its
fixed average vanishes on every endpoint for any averaging measure.
`Enlargement.Volume.orbital_eq_zero` makes each orbital zero, and division
by the pair index leaves it zero. This proves vanishing even for pairs
outside the chosen representative system.

Finally `PairExpansion.exists_system` with `specialPairs` gives a system
for the trivial character. On any system the individual series is the
zero series, hence summable. Multiplication by the prescribed twisted
Tamagawa coefficient gives zero for every $N$, in contradiction with the
strict inequality above. Instantiating the equality in
`PairExpansionStatement` with these witnesses proves its negation.
