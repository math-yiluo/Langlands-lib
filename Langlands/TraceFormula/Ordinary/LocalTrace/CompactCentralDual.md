# Characters with fixed restriction and compact quotient

In the torus specialization of Arthur, *A stable trace formula III*, §6,
pp. 74–76, the unitary character parameters have a prescribed restriction
to \(Z\). The spectral integral in (6.2) pairs such a parameter with its
contragredient. `CompactTorus.Param Z ζ` is the set of continuous unitary
characters of \(G\) whose restriction to \(Z\) is \(\zeta\). The two results
here describe that set by elementary compact abelian harmonic analysis.
They concern characters and make no claim about the classification of
tempered representations.

Suppose \(G\) is a locally compact abelian topological group, \(Z\) a
closed subgroup with compact \(G/Z\) and \(\zeta:Z\to\mathbb T\) a
continuous homomorphism. `exists_extension` gives a character
\(\omega\in\widehat G\) extending \(\zeta\). To see this, form

\[
  P=(G\times\mathbb T)/\{(z,\zeta(z)):z\in Z\}.
\]

The graph subgroup is closed by the closed graph property for a continuous
function into a Hausdorff space and the closed embedding of \(Z\) into
\(G\). Choose a compact set \(C\subset G\) mapping onto \(G/Z\) by
`CentralCharacterTestSupport.exists_isCompact_image_superset`. The image of
\(C\times\mathbb T\) covers \(P\), since \((cz,t)\) and
\((c,t/\zeta(z))\) have the same image. Thus \(P\) is compact Hausdorff.

Write \(j(g)=[(g,1)]\) and \(i(t)=[(1,t)]\). The map \(i\) is injective.
`CompactExtension.separates` shows that the restrictions to the circle of
characters of \(P\) separate points. This subgroup of the circle dual is
therefore the whole dual by `CompactCharacterCompleteness.eq_top_of_separates`.
Choose \(\psi\in\widehat P\) restricting to the identity on the circle.
Then \(j(z)i(\zeta(z))=1\), so \(\omega(g)=\psi(j(g))^{-1}\) works.

For any such \(\omega\), `parameters Z ζ ω` is the bijection
\(\chi\mapsto[g\mapsto\omega(g)\chi(gZ)]\) from \(\widehat{G/Z}\)
onto `Param Z ζ`. The inverse descends \(\omega^{-1}\tau\) through \(Z\).
This bijection only needs an abelian topological group and a chosen
extension. In particular it is independent of any normalization of Haar
measure.
