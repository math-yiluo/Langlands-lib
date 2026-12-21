# Proper Levi transfer for the ordinary and pinned exchanges of GL₂

`GLTwoTransferStatement` concerns \(G=\mathrm{GL}_2/\mathbb Q\) with its
diagonal Levi. It requires existence of `GLTwoBorels` and gives two
transfers for **every** such presentation. The source `X` is the upper
Borel. The target `Y` is obtained from `X` by the exchanging permutation
matrix. The pinned involution preserves the upper Borel, so composing it
with the same exchange gives the same lower Borel. Both pairs of scheme
maps are part of `GLTwoBorels`.

Write \(d\) for `GLTwoTransfer.exchange`, the principal adelic image of
`GLTwo.w`, and \(\theta\) for either the identity or `GLTwoTransfer.pinned`,
the map on adelic points of `GLTwo.θ`. With \(u=d\theta\),
`RegularTransfer` identifies the map on adelic points of the rational
automorphism with \(g\mapsto d\theta(g)d^{-1}\). It also requires the
cocharacter calculation of `HasDiagonalDet`. The ordinary exchange
swaps the coordinates and the pinned exchange negates both. In either
case subtracting the identity gives determinant \(-2\) modulo the scalar
line. The comparison with the fixed scalar space is explained in
[GLTwoRegularity](GLTwoRegularity.md).

## The completed operators

Here the two characters \(\xi\) and \(\omega\) are trivial. Write
\(\Gamma=M(\mathbb Q)U_X(\mathbb A)\) in the ambient group and
\(\Gamma'=\operatorname{Ad}(u)(\Gamma)\). `HasTransfer` requires the
existence of `RealizedAction` models for both `X` and `Y`, indexed by
\(\Gamma\) and \(\Gamma'\) respectively. Their section models identify the
indexing subgroups with the corresponding parabolic quotient subgroups.
The models give the continuous section graph, the central transformation
law, the right action and measurability of orbits on the completed discrete
induced spaces. No cuspidal hypothesis is imposed. The source model can
be chosen once and used for both exchanges.

For every pair of these models \(B,C\), the conclusion requires a family
of surjective complex linear isometries \(T_a:X.\mathrm{Space}\to Y.\mathrm{Space}\),
indexed by \(a\in G(\mathbb A)\). Each \(T_a\) is the unique isometry
satisfying `RealizesTransfer` for \(\gamma=a\theta\). More explicitly, if
\(v\) is a continuous section representing \(h\), the section representing
\(T_a h\) is
\[
  g\longmapsto v\bigl(\theta^{-1}(d^{-1}ga)\bigr).
\]
With the right actions of the two models, the statement includes
\[
  T_a=\rho_C(ad^{-1})T_d,\qquad
  \rho_C(a\theta(y)a^{-1})T_a=T_a\rho_B(y).
\]
The second identity is `IsTwistedTransfer` with trivial character.

## Origin

The pointwise operator is the specialization of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.1,
pp. 1204–1205. The two rational maps come from permutation conjugation
and the signed inverse transpose. The section formula is the evaluation
identity for `RealizesTransfer` expressed through `IsSectionModel.graph`.
Right translation of the argument by \(ad^{-1}\) gives the first operator
identity. Covariance on a dense domain extends by continuity, and the
injective evaluation on the target gives uniqueness.
