# A common compact subgroup for opposite pairs

Waldspurger, *La formule de Plancherel pour les groupes p-adiques
d’après Harish-Chandra* (2003), I.1, p. 240, fixes a special maximal
compact subgroup \(K\) at the chosen maximal split torus, normalizes
subgroup measures using \(K\), and uses \(G=PK\) for semistandard
parabolics. To use the compact pairing for the two integrals of
`SquareLine`, one also needs the projections to the common Levi to
preserve membership in \(K\) on both parabolics.

`AdaptedAtTorus i K` means that for each cocharacter \(\xi\) of the
torus embedded by \(i\), there is an `OppositeCompact` with underlying
subgroup exactly \(K\). It supplies Iwasawa factorization and the
projection property for the parabolics of \(\xi\) and \(-\xi\).
Only the positive system used to specify the special compact properties
requires a generic cocharacter. The variable \(\xi\) can lie on walls.

`AdaptedCompactStatement` concerns connected reductive groups over
nonarchimedean local fields. It gives an `OppositeCompact` for each
cocharacter of the group. At a prescribed maximal split torus with a
generic cocharacter, it gives a single special vertex compact with the
parabolic product family and `AdaptedAtTorus`. It also gives the latter
property for any open subgroup satisfying `SpecialCompactProperties`
and the dynamic parabolic product equalities.

This is a consequence of the common special compact construction in
`RationalSpecialPacketCompact`, the semistandard projection lemma in
`RationalSemistandardWavePacketWeakRoundTripScalar` and factorization
of a cocharacter through a maximal split torus.
