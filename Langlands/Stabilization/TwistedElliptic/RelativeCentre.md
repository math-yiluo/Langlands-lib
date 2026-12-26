# The character module of the relative centre

Let \(Z\) be the ambient dual centre, \(Z_1=Z\cap D^\vee\) its
intersection with the endoscopic dual group, and \(M\) the integral
character module of `A.G` for a `GlobalData` model. All evaluations
are made using the specified coordinates `A.G.eval`. In the notation
of Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §6.4,
pp. 99–100, the relative centre is \(Z/Z_1\).

`RelativeCentre.characters` is the submodule
\[
 N=\{m\in M\mid z(m)=1\text{ for every }z\in Z_1\}.
\]
`relative` makes this a subrepresentation of the absolute Galois group.
`difference` is the intertwiner
\[
 M\longrightarrow N,\qquad m\longmapsto \operatorname{pull}(m)-m .
\]
The sign here agrees with `CentralDifference.onQuotient`, which sends
the class of \(z\) to \(s z s^{-1}z^{-1}\). Reversing the order in
the difference would invert the result.

## Proof

The element \(s\) differs from the chosen twist by a member of the
ambient dual group. Their conjugations on the centre agree, giving
`twist_eval`. In particular the difference vanishes on \(Z_1\), since
every element of the endoscopic dual group commutes with \(s\).

The Galois action on \(M\) has open kernel. Density of the projection
and the section of the endoscopic group therefore realize each of its
operators on a lift `b`. Conjugation by `b` preserves \(Z_1\), proving
Galois stability of \(N\). Conjugating `b` by \(s\) introduces only
the prescribed central cocycle. Thus the conjugations by \(s\) and
`b` commute on \(Z\).

To pass this commutation to \(M\), the proof separates any two
distinct elements by complex characters. A finite quotient modulo
multiples distinguishes the two elements by
`GroupScheme.FiniteCharacterSeparation.exists_not_mem_multiples`,
and the complex characters of that finite abelian quotient separate
points. This argument retains the torsion in \(M\).
