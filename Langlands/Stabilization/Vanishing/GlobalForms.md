# Global forms with transfer from the inner form

Arthur, *A stable trace formula I. General expansions*, §9, (9.1) on p. 114
and (9.15) on p. 128, fixes an elliptic datum of a Levi $R$ of $G^*$ and
uses transfer from $G$. For a marked family `P`, the two definitions are
$$
 I_R^{\mathcal E}(a,f) = \sum_{x\in P.\mathrm{support}}
 \iota_{R'}(G^*,G'_x)\,
 \widehat S^{\widetilde G'_x}_{\widetilde R'}(a,f'_x).
$$
`geometricForm` takes $a=\sigma'$ in the stable geometric basis of the
fixed auxiliary extension. `spectralForm` takes $a=\psi'$ in the stable
spectral basis there. Their induction inputs are separate. Both are linear
forms on the space of tests on the central height domain.

`StableInduction` supplies the stable weighted forms for the inclusions
`P.aux x`, as in Arthur's induction hypothesis. Their arguments are the
basis index and the stable class on the auxiliary group. The identification
of the supplied linear maps with these inductively defined forms is external.
`StableInduction.summand` composes them with `Transfer.toStable` at the
canonical normalization, multiplying by `Marking.weight` once. It uses zero
for irrelevant data. This is the zero transfer convention when local images
are absent, as in the discussion of (9.4) on pp. 117–119. No transfer for
$R$ from a Levi in $G$ enters this construction.

Off the finite elliptic support the summand is extended by zero, consistently
with `Coefficient.iLevi` and the convention on p. 115. `total` sums these
forms on the full product of tests. `form` evaluates at the extension
chosen by `GlobalTests.extend`. Vanishing of `total` on every test implies
independence of this choice for a missing Levi. No independence assertion
for a corresponding Levi is needed here.
