# Stabilization of the orders on finite Galois covers

Write \(B_E\) for the [Hasse level](HasseLevel.md) of a group scheme
\(G/F\) on the cover by \(E\) inside a fixed algebraic closure of the
number field \(F\). For \(E\subseteq L\), `HasseLevel.transition`
embeds \(B_E\) in \(B_L\). Indeed, refining a cocycle first to \(L\) and
then to the algebraic closure gives the same class as direct refinement.
Injectivity of each level's inclusion into the global kernel gives both
injectivity and transitivity of these transition maps.

Suppose \(G\) is smooth and affine. By `HasseLevel.exists_level`, each
global class occurs on a finite Galois subextension. For a finite family
of classes, `common_level` takes the compositum of these subextensions.
In particular, if the global kernel is finite, one level maps onto it
and so does every larger level.

Conversely, let \(E/F\) be finite Galois. If \(|B_L|=n>0\) on every
finite Galois extension \(L/F\) containing \(E\), `surjective_of_stable_card`
shows that \(B_E\) maps onto the global kernel. Take a representative
of any global class at level \(M\) and pass to \(EM\). The transition
from \(E\) to \(EM\) is a bijection by equality of the finite orders.
Here positivity excludes infinite sets, whose `Nat.card` is zero.

For connected reductive \(G\), `shaOrder_iff_stable_card` therefore
identifies `HasShaOrder` with the eventual equality
\[
 |B_L|=|\mathrm{DualCentreSha}(G)|
\]
on finite Galois subextensions ordered by inclusion. The proof uses
[the Hasse order comparison and finiteness of the dual kernel](HasseOrder.md).
The right side is positive because the dual kernel contains zero.
