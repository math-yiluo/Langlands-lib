# Reductivity of the neutral twisted centralizer

`Langlands.Stabilization.TwistedElliptic.neutralReductive` proves
`NeutralReductiveStatement`. This is the connected reductivity assertion of
Kottwitz and Shelstad, *Foundations of twisted endoscopy*, §1.1, Theorem
1.1.A(1), applied to $\operatorname{Int}(y)\circ a$. The statement page gives
the attribution to Steinberg.

Let $C$ be the full fixed group of this automorphism of $H$ over the field
$k$ of characteristic zero. It is affine and smooth, as in `StableCentralizer`.
The neutral twisted centralizer in the statement is $C^\circ$.

Pass to an algebraic closure of $k$. Quasi-semisimplicity supplies a Borel pair
whose maximal torus is preserved by the extended automorphism.
`OrbitalSign.full_represents_baseChange` identifies the extension of $C$ as a
representative of its fixed subgroup. Smoothness and affineness persist.
`GroupScheme.fixedNeutralReductive` therefore gives connected reductivity of
$(C_{\bar k})^\circ$. Its proof uses orthogonality for the Killing form and
the root lines of the preserved torus, as explained in `FixedNeutralReductive`
and `FixedLieKilling`.

Finally `IdentityComponent.baseChangeIso` identifies the extension of
$C^\circ$ with $(C_{\bar k})^\circ$. Transport along this isomorphism and
`IsConnectedReductive.of_fieldExtension` give the conclusion over $k$.
