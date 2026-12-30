# Choosing a resolution adapted to an elliptic point

`ellipticResolution` proves `EllipticResolutionStatement`. This is the
geometric choice used in comparing resolutions in the setting of Labesse,
Lemma IV.1.3. Write \(I\) for the stable centralizer, \(\alpha\) for
\(\operatorname{Int}(p)\circ\theta\), and \(C\) for the full fixed group
of \(\alpha\).

`exists_anisotropicResolution` gives a resolution with anisotropic
\(S_{\mathrm{sc}}\) and an ambient maximal torus \(T\) preserved by
\(\alpha\). The proof establishes the other properties for this same
resolution.

## A preserved Borel containing the chosen torus

Extend the image of \(S_{\mathrm{sc}}\) in \(I^\circ\) to a maximal torus
\(A\) of \(I^\circ\). Commutativity of \(A\) puts it in the toral subgroup
\(S\), hence in \(T\). Via \(I^\circ \simeq C^\circ\) and base change,
\(T\) therefore contains a maximal torus of the geometric neutral fixed
group.

Over the algebraic closure, start with the Borel pair supplied by
quasi-semisimplicity. `QuasiSemisimpleFixed.exists_fixed_cocharacter`
gives a fixed cocharacter whose centralizer is the torus of this pair.
It factors through \(C^\circ\). Conjugate it into \(A\) by a point of
\(C^\circ\). The conjugating element is fixed, so the conjugated Borel
is preserved. Since \(T\) centralizes the new cocharacter, it lies in
its centralizer, hence in the conjugated Borel.

## All fixed points on the torus

The inclusion \(S\subseteq T\cap C\) follows from the containment
condition of the resolution and \(I\subseteq C\). For the reverse
inclusion, first prove \(T\cap C\subseteq I\). The intersection is a
closed affine group of finite type and is smooth in characteristic zero.
`range_le_of_algebraicClosurePoints` therefore reduces the inclusion
to geometric points.

Over the algebraic closure, write the automorphism as a pinned
automorphism followed by inner conjugation. Carry the pinned Borel
pair to the preserved one. The two actions on the resulting torus
agree since the discrepancy preserves both members of the pinned
pair and thus centralizes its torus.

Apply `PinnedFixedCocharacters.correct` with the subgroup of torus
points mapping into the base change of \(I\). This subgroup contains
the values of all invariant cocharacters. Indeed, such a cocharacter
factors through the geometric neutral fixed group, which lies in the
base change of \(I\) by compatibility of identity components with
field extension. The correction lemma then expresses a fixed torus
point as a point of that subgroup times a central point. This central
point is also fixed, hence belongs to the twisted centre and so to the
base change of \(I\).

Finally the resolution square factors the image of \(S_{\mathrm{sc}}\)
in \(G\) through \(T\). Every point of \(T\cap C\) thus centralizes this
image, proving \(T\cap C\subseteq S\).

## Anisotropy above the fixed subgroup

Let \(K\) be a subtorus of \(T_{\mathrm{sc}}\) mapping into \(S\).
Every rational cocharacter of \(K\) has central image in \(G\) by
`TorusResolution.central_of_anisotropic`. Its projection into the
derived group is central there, so the finite centre of the semisimple
derived group forces that projection to vanish. The closed embedding
of \(T\), `TorusResolution.cancel_r_of_torus` for the covering map,
and the closed embedding of \(K\) then give vanishing of the original
cocharacter. This proves anisotropy of \(K\).
