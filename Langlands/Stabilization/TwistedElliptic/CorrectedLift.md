# Realizing the character of a marked rational point

`CorrectedLiftStatement` isolates the character-dependent part of
`Corrected.Indexing.realize` in `CorrectedEllipticStabilization`. It applies
to **any** marking of an elliptic rational point on a resolution, including
at singular points. It requires a system of endoscopic representatives for
the prescribed bracket and the automorphism statement defining the stable
class quotients.

For each matching character $\kappa$ of that resolution, the assertion gives
an elliptic endoscopic datum $A$ with a marking $b$ on the same resolution.
The stored ordinary prenorm pair of $b$ must equal the initial one. Pulling
$\kappa$ back by `b.toRational` gives the character of $A$, and the inner
bracket of $A$ is the prescribed character of the adelic group. The point
of this lift is linked to the chosen representative of a stable class on a
member of the system.

This is an internal strengthening of the realization clause to keep the
ordinary prenorm fixed. It makes no assertion about which parameters are
covered by admissible triples.
