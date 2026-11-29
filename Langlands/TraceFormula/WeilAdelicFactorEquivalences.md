# The infinite and finite factors of the adelic Weil equivalence

## Setting

Let \(L/K\) be a finite extension of number fields, both in one universe, and let \(r\ge 0\), so the rank \(n=r+1\) is positive. Let \(W\) be the Weil restriction of \(\mathrm{GL}_n\) from \(L\) to \(K\) in the affine model `cyclicWeilGroup K L n`; the module assumes that its underlying scheme is affine. The adelic comparison `cyclicWeilAdelicHomeomorph` is an isomorphism of topological groups \(E\colon W(\mathbb A_K)\simeq\mathrm{GL}_n(\mathbb A_L)\), whose underlying map is the point map `cyclicWeilAdelicMap`.

## Definitions and statement

`cyclicWeilInfiniteHomeomorph` and `cyclicWeilFiniteHomeomorph` are isomorphisms of topological groups

\[
E_\infty\colon W(K_\infty)\simeq\mathrm{GL}_n(L_\infty),\qquad
E_f\colon W(\mathbb A_{K,f})\simeq\mathrm{GL}_n(\mathbb A_{L,f}),
\]

from the infinite and finite adelic points of \(W\) over \(K\) to the infinite and finite adelic matrix groups of \(L\). The forward map \(E_\infty\) includes an infinite point into the adeles, applies \(E\) and projects to the infinite factor; \(E_f\) is defined in the same way with the finite inclusion and projection.

`WeilAdelicFactorEquivalencesStatement` says that for every \(g\in W(\mathbb A_K)\) the infinite and finite components of \(E(g)\) are \(E_\infty(g_\infty)\) and \(E_f(g_f)\). The theorem `weilAdelicFactorEquivalences` proves it. The lemmas `cyclicWeilAdelicHomeomorph_ofInfinite` and `cyclicWeilAdelicHomeomorph_ofFinite` say that \(E\) carries the adele with infinite part \(a\) and trivial finite part to the adele with infinite part \(E_\infty(a)\) and trivial finite part, and likewise for finite points.

## Proof

The local-coordinate formulas for the point map show that the image under \(E\) of an included infinite point has identity component at every finite completion of \(L\): the finite place of \(L\) lies over a finite place of \(K\), where the included point is trivial. In the same way the image of an included finite point has identity component at every infinite completion of \(L\). Every adelic point is the product of its included infinite and finite parts, and \(E\) is multiplicative. Hence each projection of \(E(g)\) depends only on the corresponding factor of \(g\), which is the product formula.

The inverse of each factor map is the inclusion on the upper side, followed by \(E^{-1}\) and the corresponding projection. The two inclusion identities show that these are two-sided inverses. Continuity of the inverses follows from continuity of the inclusions, of \(E^{-1}\) and of the projections.

The inclusion identities let representations of the infinite and finite factors, Haar measures and test functions be written in the same coordinates as the adelic action.
