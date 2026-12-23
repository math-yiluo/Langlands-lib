# The exceptional comparison on compatible families

`ExceptionalFamiliesStatement` gives the vanishing and pair construction
in the rank-one step of Arthur, *The Endoscopic Classification of
Representations*, Proposition 4.5.1, pp. 208–211, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
Proposition 5.7.4, pp. 135–137. Arthur's cases are (4.5.11) and (4.5.12).
The comparison uses (4.5.13)–(4.5.15) and Mok (5.7.14)–(5.7.22).

Write $g$ for the selected simple datum and $C$ for its actual
`ComponentForms.terms`. Put
$$
 b = [\operatorname{Out}(g):\operatorname{Out}(g)_\psi]/|\mathcal S_\psi|,
 \qquad c=\iota(g)b/4.
$$
Here $\iota(g)$ is `arthurCoefficient D`. In the family `Q` of weighted
discrete traces, the finite set of pieces retains $g$. A further piece
`correction Q c` assigns to a family $Y$ the value
$$
 c\sum_{x\in\mathcal S_\psi}\varepsilon^G_\psi(x)
 \bigl(f'_G(\psi,s_\psi x)-f_G(\psi,x)\bigr),\qquad f=Y_g.
$$
Thus the extra piece includes the weight of its datum in the compatible
family sum. The rank-one coefficient in the individual expansion with
operator term first is $-1/4$.

The hypotheses distinguish three inputs.

* `ClassicalComparison` identifies the terms, distributions and coefficient,
  `CriticalBalance.Identities` supplies the comparison on the same family,
  and `Away` identifies the residual distributions at the other simple data.
* `RankOneStatement` is applied to a `RankOneBlock` of the barred group.
  It gives the full elliptic set and the common Weyl coefficient.
* The augmented family has a `FamilySystem.Expansion` by nonnegative
  multiples of irreducible characters, with the identity on families.
  It presents the pieces and has finite evaluated support on each family.
  Every index occurs in an orbit block of the positive character argument
  of `HeckePositiveStatement`, whose `PositiveCharacters.BlockVanishing`
  is used here. Constructing this presentation by Levi multiplicities
  and the negative eigenspace of the normalized intertwiner, and providing
  the probes in those blocks, are separate inputs.

The result gives the zero total of the augmented family, vanishing of
every coefficient of its expansion, and vanishing of both the actual
operator trace and the stable remainder of `TwistedBalance.distributions`.
`Arthur` identifies these distributions, $C$, $b$ and $-1/4$ in an
`ArthurSummed.ExceptionalPair`. For a trivial outer group and generic
terms, `Mok` gives a `MokSummed.ExceptionalPair` with the same distributions
and any specified component labelling. Equality of dependent pairs
retains that precise labelling. The appropriate parity functions for
Mok's two cases can be used separately.
