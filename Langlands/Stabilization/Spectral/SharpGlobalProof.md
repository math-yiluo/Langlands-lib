# Finiteness by restriction of characters

`sharpGlobal` proves `SharpGlobalStatement`, the remark in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
X.6.3, p. 1223 and the uniqueness assertion on p. 1225.

If the local extension set is empty, it is finite. Otherwise fix one
extension and divide each extension by it.
The quotient character kills the image of the rational map to the
sharp group. This image is the kernel of `quotientMap`, so
`liftOfSurjective` gives a character of the finite quotient. Division by
the fixed character is injective, and a finite group has only finitely
many characters into the complex units.

Single-place insertion commutes with the adelic map from the original
group, as is seen on every coordinate. It follows that each global
component extends the prescribed local character. Inserting a compact
element at an outside place gives an element of the outside compact,
so the component is unramified there.

The factorization condition persists under enlargement. To compare two
automorphic characters in \(\mathcal C(V)\) agreeing on the places of a sufficiently large
set \(U\), first multiply the argument on the left by a rational point
to make it integral off \(U\). Remove the coordinates in \(U\) one at
a time by multiplying by inverses of single-place insertions. The two
characters agree on each such factor. What remains belongs to the
outside compact for \(U\), hence also for \(V\subseteq U\). Both
characters are trivial on it. This proves injectivity into the finite
product of the local extension sets.
