# The measure on the positive split centre

Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*
(2001), §1.2, pp. 409–411, fixes a Haar measure on the real space dual
to the group of rational algebraic characters. Write $X=X_F^*(I)$ and
$n_I=\# X_{\rm tors}$. The form on that real space is a generator of the
integral determinant lattice scaled by $1/n_I$.

`characterTorsion` uses the torsion subgroup of `rationalCharacters`.
A family $\chi_1,\ldots,\chi_r$ satisfies `IsCharacterBasis` if every
character has a unique expression as an integral combination of this family
plus a torsion character. The set `logBox` on the positive split centre
$A_I$ is defined by
$$
0\leq \log |\chi_j(a)|_{\mathbb A_F} < 1 \qquad (1\leq j\leq r).
$$
`IsSplitHaar` requires Haar measure, finite torsion, existence of such a basis
and mass $1/n_I$ for the box of every such basis. This is the determinant
normalization in character logarithm coordinates. For the empty basis the
box is the whole group, giving the total mass formula proved in
`IsSplitHaar.mass_of_empty_basis`.

For a twisted space with automorphism $\theta$ at a rational origin,
`IsTwistedHaar` requires a Haar measure on $A_L$ satisfying $c(I_p,L)=1$
for every elliptic rational point $p\theta$. In `CompatibleSplitHaar` the
equality is tested by pushing the measures on $A_{I_p}$ and $A_L$ into
the same adelic group $G(\mathbb A_F)$.

`SplitMeasureStatement` states the existence and uniqueness of the
character-normalized measures for the connected ambient group and for
all stable centralizers of quasi-semisimple rational points. It asserts
existence of a common measure on $A_L$ and uniqueness of that measure
when an elliptic rational point exists. This expresses the independence
in Labesse (2004), Lemma V.1.1 and the normalization of Proposition V.1.2,
p. 523. With empty elliptic locus there is no comparison to fix the scale.
