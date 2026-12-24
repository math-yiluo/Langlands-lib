# Proof of cancellation on a fibre

The theorem `orbitCancellation` proves `OrbitCancellationStatement` of the
module `Langlands.Stabilization.Vanishing.OrbitCancellation`, the cancellation
on a full orbit in one projection fibre for (9.4) of Arthur, *A stable trace
formula I. General expansions*, §9. It uses the theorems `leviObstruction`
(module `LeviObstructionProof`), `leviTranslation` (module
`LeviTranslationProof`) and `leviRestriction` (module `LeviRestrictionProof`,
imported through `LeviTranslationProof`).

`LeviFibre.transfer_zero` applies the contrapositive of the support
argument `Restriction.corresponds` separately to every test.
`evaluate_zero` takes the resulting zero through the subspace and the
linear functional. This disposes of all orbits in a noncorresponding
fibre, without ever choosing component characters there.

In the other case `orbitCancellation` uses the local characters supplied
by compatibility in `leviObstruction`. That theorem gives a nontrivial
character $\psi$ on (9.3), its value on every representative, and the
cancellation criterion. For any $a$ choose a representative $z$ in the
intersection of fixed centres. Apply compatibility with $z^{-1}$ and
the second implication of `leviTranslation` with $z$. This identifies
the scalar on the inverse translate with $\psi(a)$ on every pair and
on the transferred test. `evaluate_mul` applies `leviRestriction` to
pass the scalar through the stable functional on its actual domain.

Finally `Equiv.inv` reindexes the finite orbit sum. For the reindexed
summands the scalar just computed is exactly the one in the cancellation
criterion, with the summand at the identity as reference.
