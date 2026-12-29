# Cocenter duality with trivial ambient kernel

Let \(G\) be connected reductive over a number field \(F\) in `Type`,
with simply connected derived subgroup \(d:D\to G\). Write \(C(G)\)
for `Singular.DualCentreSha hG` and \(K(G)\) for the torsor Hasse
kernel. Suppose that \(C(G)\) vanishes. For any homomorphism \(i:I\to G\)
from a connected reductive group, `cocenterHasseDuality_iff` proves
\[
   \texttt{CocenterHasseDuality}(G,I,i,d)
   \quad\Longleftrightarrow\quad
   \#K(I)=\#C(I),
\]
where the right side is expressed as `HasShaOrder hI` using
`shaOrder_iff_hasseOrder`.

For any cocenter torus quotient \(q:G\to T\),
`Endoscopy.LocalDuality.cocenterClasses` identifies the fundamental
groups by the map induced by \(q\). The equivariance from
`algebraicFundamentalGroupMap` lets `Singular.centreTransport` pull
back along this identification. This gives `cocenterDualCentreEquiv`,
an additive equivalence \(C(T)\simeq C(G)\), so \(C(T)\) also vanishes.

The forward implication follows from `shaOrders_of_cocenter`.
Conversely, `shaOrder_of_subsingleton_dualCentre` supplies the order
condition for \(G\). `HasShaOrder.pointed` turns the order conditions
for \(G\) and \(I\) into pointed bijections with the corresponding
character groups, swapping the image of the trivial torsor with the
trivial character if necessary. Use `torusHasseCharacters` for \(T\).
Both compatibility identities in `TorusTargetHasseDuality` test
characters on elements of \(C(T)\). Since each test element is zero,
both sides evaluate to one. This argument requires no functorial
choice of the arbitrary pointed bijections.

`cocenterHasseDuality_iff_of_cyclic` applies this comparison when
Galois acts through a cyclic group on the fundamental group of \(G\),
by `Coefficient.kerOneFacts`. For a torus source,
`cocenterHasseDuality_torus` concludes by `shaOrder_torus`.
