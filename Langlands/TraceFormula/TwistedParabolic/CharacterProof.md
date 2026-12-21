# Fixed character spaces of rational twisted parabolics

`Langlands.TraceFormula.TwistedParabolic.characterStatement` proves
[`CharacterStatement`](CharacterStatement.md). For a standard parabolic \(P=P_J\)
with Levi \(M=M_J\), all rational representatives normalizing \(P\) induce the
same linear map on \(\mathfrak a_P=\operatorname{Hom}_{\mathbb Z}(X_F(P),\mathbb R)\).
The theorem identifies its fixed vectors both with the fixed vectors on the Levi
dual for any simultaneous normalizer and with `BasedAction.fixedA J` for any
based action.

Labesse–Waldspurger define the twisted space of parameters using a representative
in the Levi subset. See `labesse-waldspurger-2012-friday-morning-seminar`,
`1204.2888.tex` (SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`),
ch. 2, lines 4406–4420 and 4495–4533. The argument below proves independence
on the entire rational parabolic subset before passing to fixed vectors.

## Restriction and independence

Suppose \(p\) represents a subgroup functor \(U\) preserved by an automorphism
\(s\). The inverse also preserves \(U\), so \(s\circ p\) and \(p\) represent
the same functor. In `unique_restriction` the isomorphism of these representatives
gives the required restriction. Cancellation against \(p\) proves uniqueness.
This works for both the parabolic and the Levi on all test schemes.

Write a rational representative as \(g\delta_0\) in the chart at the base point,
and write \(\theta\) for the base automorphism. If \(\operatorname{Int}(g)\circ\theta\)
preserves \(P\), then \(\theta(P)=g^{-1}Pg\). Both \(P\) and \(\theta(P)\)
contain the minimal parabolic because \(\theta\) preserves it. In
`chart_mem_and_preserves`, `relativeTitsSystem` and
`SubgroupFunctor.mem_of_eq_comap_innerIso_of_tits` therefore give \(g\in P(F)\).
It follows that \(\theta\) preserves \(P\).

Let \(a\) be the restriction of \(\theta\) to \(P\). Lifting \(g\) to a section
\(q\) of the representing scheme identifies the restriction at \(g\delta_0\)
with \(\operatorname{Int}(q)\circ a\) by `innerIso_hom_comp` and cancellation.
Every rational character kills the inner factor by
`rationalCharacters.comp_innerIso_hom`. Hence `dual_eq_of_inner` identifies
the dual action with that of \(a\) for every such representative.

## Levi and torus comparisons

`standardCocharacter` realizes \(P\) and \(M\) as the dynamic parabolic and
centralizer of the same cocharacter. Their canonical inclusion agrees with
`Standard.leviToParabolic` after composing into the ambient group, hence also
before composition. `Dynamic.parabolicCharacterEquiv` gives bijectivity of
restriction of characters. Precomposition with its inverse inverts the dual
map \(j\colon\mathfrak a_M\to\mathfrak a_P\). For a simultaneous normalizer,
`levi_square` uses the two restriction identities to commute the inclusion
with the two actions. Passing to duals and applying independence allows any
parabolic representative on the target side.

For a based action with torus automorphism \(t\), `image_eq_of_preserves`
transports a standard cocharacter for \(J\) by \(t\). Preservation of the lattice
pairing and the simple system makes it standard for \(t(J)\), where roots
transform by inverse pullback. Functoriality of the dynamic parabolic and
stability under \(\theta\) give \(P_{t(J)}=P_J\). Injectivity in
`standardParabolicOrder` gives \(t(J)=J\). The real pairing then shows that
\(t_*\) preserves the common kernel \(W\) of the roots in \(J\).

For the map \(r\colon T\to P\), `torusToParabolic_comp` and the based square
give \(a\circ r=r\circ t\) by cancellation. `torus_square` restricts a character
\(\chi\) along both composites and pairs the resulting tensor with a real
cocharacter. By `pair_cocharacterMapReal` this gives equivariance of
`toCharacterDual` on the entire real cocharacter space. The theorem
`parabolicSpacesComparison` makes its restriction to \(W\) bijective.

Finally, `bijOn_fixed` applies to each comparison. If a vector in the target
is fixed, its unique lift in the invariant subspace is fixed because its
translate is a second lift. For \(j\) the subspace is the whole Levi dual. For
`toCharacterDual` it is \(W\), whose intersection with the torus fixed space
is exactly `fixedA J`.
