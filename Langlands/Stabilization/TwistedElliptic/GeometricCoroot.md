# A coroot quotient bounding the geometric fundamental group

Let \(G\) be connected reductive over a field \(F\) of characteristic
zero. Choose a connected reductive model \(H\) of \(G_{\overline F}\)
over the algebraic closure, a split maximal torus \(T\) of \(H\) and a
root datum \(P\) for this inclusion. Then `exists_geometricCorootMap`
gives a surjection of integral modules

\[
  X_*(T)/\langle P^\vee\rangle \longrightarrow \pi_1(G),
\]

where the denominator is the span of the coroots. The fundamental group
uses the image of the torus of the simply connected cover of the derived
group, as in `AlgebraicFundamentalGroup`. The surjection suffices to
bound its size. No assertion about the kernel or Galois equivariance of
this surjection is needed.

The proof adjusts the geometric isomorphism by an inner automorphism to
match the torus with the base change of the one chosen for \(G\). This
uses `smoothMaximalSplitTorusConjugacy`. The resulting isomorphism is a
central isogeny, so `centralIsogenyRootDatumHom` takes each coroot to a
coroot on the chosen torus. By `Choice.corootSpan_le_corootImage` each
such cocharacter lies in the image used to define \(\pi_1(G)\).
Consequently postcomposition with the torus isomorphism followed by
projection descends to the quotient. This is `geometricCorootMap`.
Postcomposition with the inverse lifts each representative and proves
surjectivity.

When the coroot quotient is isomorphic to \(\mathbb Z/2\mathbb Z\),
`trivial_of_geometricCoroot` proves that the Galois action on
\(\pi_1(G)\) is trivial. Indeed, the surjection leaves at most one
nonzero element, which every automorphism must fix. For number fields,
`shaOrder_iff_hasse_of_trivial` specializes the cyclic action criterion
by observing that the acting quotient is then a singleton. The
localization order identity `HasShaOrder` is therefore equivalent to
the Hasse kernel being a singleton in this case.
