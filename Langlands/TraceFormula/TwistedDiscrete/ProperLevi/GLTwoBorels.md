# Two exchanges of the Borels of $\mathrm{GL}_2/\mathbb Q$

`GLTwoBorelsStatement` asserts the existence of measured presentations
`X` and `Y` of the upper and lower Borels for one diagonal Levi. The
ambient group is the rational general linear group scheme of degree two.
The compact subgroup is `standardCompactPoints ℚ 2`. The ordered block
sizes $(1,1)$ fix the upper Borel and its diagonal Levi by their actual
inclusions, up to the indicated parabolic isomorphism. The lower Borel is
specified by transport under the exchange of the two coordinate lines.
The projections to the Levi and the radical inclusions are part of the
transport diagrams.

Two automorphisms carry `X` to `Y`. Write $w$ for the permutation matrix
interchanging the two basis vectors, and $\theta$ for the pinned inverse
transpose given by `Endoscopy.Truncation.pinnedIso`. The automorphisms are
$\operatorname{Ad}(w)$ and $\operatorname{Ad}(w)\circ\theta$. In degree
two, $\theta(g)=J\,{}^tg^{-1}J^{-1}$ for
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
The signed reversal preserves the upper Borel, so both exchanges have
the same source and target. Their restrictions to the diagonal are the
swap and simultaneous inversion, respectively.

## Two chart comparisons

* For transport from `X` to `Y`, `GLTwo.Exchange.charts` uses the inverse
  of the induced Levi isomorphism in the pullback of a parameter. It asks
  for preservation of Lebesgue measure in the chosen coordinates.
* For the standard operator back from `Y` to `X`, `compatible` requires
  equality of the embedded Levi and the same volume comparison for the
  **identity** on this Levi. Each parabolic has its own compatible Iwasawa
  measure and normalized cutoff as in [InducingParabolic](InducingParabolic.md).

These are geometric data for the two applications. The statement does
not assert regularity of a normalizer class, or any analytic conclusion
about an operator.

## Origin

This is a concrete specialization of the $P,u.P$ configuration in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1205 (PDF pp. 643–644),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
It uses the ordered block subgroup and compact of
`AdelicBlockEisensteinGeometry`, the permutation point `permPoint` and
the signed formula `isPinned_pinnedIso` of `PinnedBlocksProof`.
The two chart conditions express the parameter measure normalization of
[StandardAtZero](StandardAtZero.md) for the two kinds of maps above.
