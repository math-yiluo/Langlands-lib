# The conorm Haar ratio from a character pullback

`Langlands.Stabilization.TwistedElliptic.ConormCharacters` describes an
integral comparison for a map \(\varphi:A_I\to A_H\) between positive
split centres. Its field `pull` is an injection
\[
 f:X_F^*(H)\longrightarrow X_F^*(I).
\]
The source is given free coordinates, the target free coordinates of the
same rank together with its character torsion \(T\). The torsion summand
maps by the original inclusion. The `evaluation` field requires the
actual equality
\[
 \langle\chi,H_H(\varphi(z))\rangle=\langle f\chi,H_I(z)\rangle
\]
for every positive point and every rational character of \(H\), with
`characterLog` for both heights. Torsion is retained in the injection
even though it is invisible in this evaluation.

This is a comparison of the normalization `IsSplitHaar` of `SplitMeasure`
with `EllipticEndoscopy.Measures.ratio` of `EndoscopicMeasure`. The former
uses Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*
(2001), §1.2, pp. 409–411. The latter uses Labesse, *Stable twisted trace
formula: elliptic terms* (2004), V.4, pp. 528–529.

## Computing the ratio

Assume `SplitCentreStatement`, that \(H\) is connected reductive and
that the measures \(\mu,\nu\) on \(A_H,A_I\) both satisfy `IsSplitHaar`.
`ConormCharacters.ratio_eq_index` proves, for measurable \(\varphi\),
\[
 \mu=c\,\varphi_*\nu\quad\Longrightarrow\quad
 c=[X_F^*(I):fX_F^*(H)].
\]
The scalar is nonnegative and the equality is in the reals.

The coordinate decompositions give `IsCharacterBasis` on both groups.
The character torsion on \(H\) is trivial because its characters form a
free group. Thus the half-open unit boxes have masses \(1\) and
\(1/|T|\), respectively. The logarithm map on \(A_H\) in the chosen basis
is surjective by `SplitCentreStatement` applied to the additive functional
with prescribed values on that basis. Its pushforward of \(\mu\) is
translation invariant, positive on nonempty opens and finite on compact
sets, the last assertion following from finiteness on the unit box with
nonempty interior. This works in rank zero as well.

Write \(Q=[0,1)^n\) and \(B\) for `CharacterCoordinates.onLogs`. Its
determinant is nonzero by injectivity of \(f\) and finiteness of \(T\).
By the evaluation condition and `onLogs_eval`, the inverse image under
\(\varphi\) of the region with logarithms in \(BQ\) is precisely the
unit box of \(I\). Its measure after scaling is \(c/|T|\). On the other
hand `Measure.addHaar_image_linearMap` gives the same region mass
\(|\det B|\) on \(A_H\). Multiplication by \(|T|\) and
`CharacterCoordinates.index_eq` give the asserted index.

## Elliptic specialization

`EllipticEndoscopy.Measures.ratio_eq_character_index` uses an elliptic
point, its stable centralizer \(I\), a split Haar measure on \(A_I\),
a lift \(i:A_I\to A_L\) of the centralizer inclusion and character data
as above for \(\varphi=m.n\circ i\). The inclusion is measurable by
continuity of the adelic map. Since the inclusion of \(A_L\) into the
ambient adelic group is a measurable embedding by `closed_twistedCentre`,
`IsTwistedHaar` identifies the measure on \(A_L\) with \(i_*\nu\).
Now `ratio_spec` supplies the premise with \(c=m.\mathrm{ratio}(M)\).
Thus the character index multiplies the pushforward measure in this
direction. The theorem requires the stated character and centralizer data.
It does not construct those identifications from the endoscopic datum.
