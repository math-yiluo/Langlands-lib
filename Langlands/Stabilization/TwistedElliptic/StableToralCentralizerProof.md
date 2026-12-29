# Centralizing the cover torus in the stable centralizer

Let \(G\) be connected reductive over a field \(F\) of characteristic zero,
let \(p\theta\) be a rational quasi-semisimple point and write
\(\alpha=\operatorname{Int}(p)\circ\theta\). Write \(I\) for its stable
centralizer, \(H=I^\circ\), and \(C\to D\hookrightarrow H\) for the supplied
simply connected derived cover. For a maximal torus \(S_{\rm sc}\) of \(C\),
write \(S\) for the centralizer in \(I\) of its image. This is the subgroup
in Labesse, *Stable twisted trace formula, elliptic terms* (2004), IV.1,
p. 509. We prove that \(S\) is closed representable and that \(C_G(S)\)
is an \(\alpha\)-stable maximal torus containing \(S\).

## The neutral torus and its centralizer

The image of \(S_{\rm sc}\) in \(H\) factors through a closed torus by
`torusImageClosedTorusStatement`. Extend this torus to a maximal torus
\(A\) in \(H\) using `exists_maximalTorus_extension_of_finiteType`.
The inclusion of \(A\) in \(I\) centralizes the original image by
commutativity, so \(A\le S\) as subgroup functors in \(G\).

`Centralizer.exists_stableIdentityIso` identifies \(H\) over \(G\) with
the identity component of the full fixed group. After base change to
\(\overline F\), the full group still represents the fixed subgroup by
`OrbitalSign.full_represents_baseChange`. The identity component comparison
under base change respects its inclusion. Thus \(A_{\overline F}\) gives a
maximal torus of the neutral fixed group over \(\overline F\).
`quasiSemisimpleFixed` applies to the Borel pair in the hypothesis and
gives a maximal torus representing its centralizer in \(G_{\overline F}\).
This is the geometric input of Kottwitz and Shelstad, *Foundations of
twisted endoscopy* (1999), Theorem 1.1.A (4), p. 13.

For descent, `fieldCentralizerRepresentability` gives a closed representative
\(M\) of \(C_G(A)\) over \(F\). The all-test centralizer commutes with base
change. Uniqueness of representatives therefore makes \(M_{\overline F}\)
isomorphic to the geometric maximal torus, so `IsTorus.of_baseChange` shows
that \(M\) is a torus. Extend \(A\) to a maximal torus \(T\) of \(G\) over
\(F\). Commutativity puts \(T\) inside \(M\), and maximality identifies the
two by `IsMaximalTorus.isRepresentedBy_torusCentralizer_of_isTorus`.

## Containment of the disconnected subgroup

The functor \(S\) is the intersection of \(I\) with the centralizer in
\(G\) of the map from \(S_{\rm sc}\). Both are closed representable.
Cartier smoothness applies to their closed intersection in characteristic
zero. Consequently `range_le_of_algebraicClosurePoints` reduces \(S\le T\)
to a test on geometric points.

Take such a point \(x\) of \(S\). By `Centralizer.stable_center_neutral`
write \(x=zy\) with \(z\) central in \(I\) and \(y\) in \(H\). The point
\(y\) centralizes the image of \(S_{\rm sc}\) in \(H\), since \(x\) does
and \(z\) is central. Here `torusCentralizer_comp_comap_of_mono` permits
testing commutation after either inclusion \(H\hookrightarrow I\) or
\(I\hookrightarrow G\). On every further test scheme the points of \(A\)
also centralize that image. By `commute_of_mem_coverTorusCentralizer` in
the connected reductive group \(H\), these points commute with the
pullback of \(y\). They therefore commute with the pullback of \(x\),
which gives \(x\in C_G(A)=T\).

Now \(A\le S\le T\). Commutativity gives \(T\le C_G(S)\), and the other
inclusion follows from \(C_G(S)\le C_G(A)=T\). Finally \(\alpha\) fixes
the inclusion of \(I\) pointwise by `Centralizer.stable_le_full`, hence
fixes the inclusion of \(A\). Transporting its centralizer by \(\alpha\)
preserves the range of \(T\) on all tests.
