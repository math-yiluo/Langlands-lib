# Duality for the image on components

Let \(M\) be the character module of the ambient dual centre and \(N\)
the annihilator in \(M\) of the intersection with the endoscopic dual
group. Write \(T(P)=(P_\Gamma)_{\mathrm{tors}}\). The intertwiner
`RelativeCentre.difference` induces the homomorphism
\[
 d:T(M)\longrightarrow T(N),\qquad
 [m]\longmapsto [\operatorname{pull}(m)-m].
\]
This is `onTorsion A` in multiplicative notation.

Under the reductive model and diagonal Cartan hypotheses of
`automorphismIndices`, `projectionDual` gives a bijection
\[
 \operatorname{im}(\texttt{CentralDifference.projection}\ D)
 \simeq \operatorname{Hom}(\operatorname{im}d,\mathbb C^\times).
\]
This computes the image on components in the central sequence
following (6.4.13) of Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §6.4, pp. 99–100, in integral coordinates. It does not
assume any comparison with adelic cohomology.

## Proof

The topological equivalence from `fixedCoordinates` transports
the ambient identity component onto the identity component of the
fixed complex characters of \(M\). Together with `componentDuality`
this identifies the ambient component group with the dual of \(T(M)\).

On a central lift \(z\), evaluation of \(s z s^{-1}z^{-1}\) at \(m\)
is the evaluation of \(z\) at \(\operatorname{pull}(m)-m\).
The lemma `torsionRestriction_fixedDualPullback` passes this equality
to \(T(M)\). Consequently the image in ambient coordinates consists
of pullbacks along \(d\). In the reverse direction any character of
\(T(N)\) is the restriction of a fixed complex character of \(N\),
and `onLifts_surjective` realizes that fixed character by a central
lift. This argument needs only surjectivity on the relative side.

`CharacterImage.dual` now identifies the pullback subgroup with the
dual of \(\operatorname{im}d\). Finally, `projectionImage` uses
finiteness of \(T(M)\) and a choice of finite abelian self-duality
to obtain a bijection with \(\operatorname{im}d\) itself.
