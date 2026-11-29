# Concordant finite test assembly and insertion

Let `L/K` be a finite extension of number fields in one universe with a `K`-automorphism
`σ`, a length `l`, a rank `r + 1` and local Haar data
`H : CyclicLocalHaarData K L (r + 1)`. The families of finite tests
`CyclicMatchedFiniteTests K L r σ l H s` at a finite set `s` of finite places of `K` are
those of the module `UniformMatchedSmoothingAcrossLevels`.

## Local pairs

A `CyclicFiniteTestPair K L r σ l H p` at a finite place `p` of `K` consists of

- a Schwartz–Bruhat function `lower` on `GL_{r+1}(K_p)`;
- Schwartz–Bruhat functions `upper q` on `GL_{r+1}(L_q)` for the finite places `q` of `L`
  above `p`;
- concordance (`AreConcordant`, for the local Galois action of `σ`, the length `l` and
  the measures `H.base p`, `H.upper p`) of `lower` with `finiteWeilProductTest`, the
  product of the `upper q` read on `GL_{r+1}(K_p ⊗_K L)`.

For a family `P` at the level `s` and a place `p` of `s`, `P.localPair p` is the pair of
`P.lower p` and the functions `P.upper q` at the places `q` above `p`, with the
concordance recorded in `P`.

## Assembly

`exists_matchedFiniteTests_of_localPairs` takes a local pair `B p` at every place `p` of
`s`, two places `v` and `aux` of `s` and a place `q` of `L` above `aux`, and assumes

- `(B v).lower` has regular elliptic support (`IsEllipticSupported`) and the product of
  `(B v).upper` has `σ`-elliptic support (`IsSigmaEllipticSupported`);
- `(B aux).lower` and `(B aux).upper q` have vanishing constant terms
  (`HasVanishingConstantTerms`).

It gives a family `Q` at the level `s` whose elliptic place is `v`, whose lower cuspidal
place is `aux`, whose upper cuspidal place is `q`, and with `Q.localPair p = B p` for
every `p` in `s`.

## Insertion

`MatchedFiniteTestInsertionStatement P`, for a family `P` at the level `s` and a finite
set `t` of finite places, says: if `s ⊆ t`, then for every choice of local pairs `U p`
at the places `p` of `t` outside `s` there is a family `Q` at the level `t` such that

- the elliptic place, the lower cuspidal place and the upper cuspidal place of `Q` are
  those of `P`;
- `Q.localPair p = P.localPair p` for every `p` in `s`;
- `Q.localPair p = U p` for every `p` in `t` outside `s`.

No condition other than concordance is imposed on the inserted pairs. The theorem
`matchedFiniteTestInsertion` proves the statement.

## Proof

`upperFiniteTestFamily` reindexes groups of upper tests, given place by place of the
level, into one family indexed by the finite places of `L` above the level.
`upperFiniteTestFamily_apply` recovers each upper test, and
`finiteWeilLocalTensorTest_upperFiniteTestFamily` identifies the grouped upper factor of
the reindexed family at `p` with `finiteWeilProductTest` of the group at `p`. The
concordance, ellipticity and constant-term conditions of `CyclicMatchedFiniteTests` are
therefore those of the local pairs, which gives the assembly.

For the insertion, define the pair at a place `p` of `t` to be `P.localPair p` when `p`
lies in `s` and `U p` otherwise, and reindex as above. The three designated places of
`P` lie in `s`, respectively above `s`, so the pairs at these places are the original
ones and the ellipticity and constant-term conditions of `P` hold for the new family.

In the trace comparison this is used to vary the tests at finitely many new places
while the tests at the original level, including the elliptic and the two auxiliary
cuspidal factors, stay fixed.
