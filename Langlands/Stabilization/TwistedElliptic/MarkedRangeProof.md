# Integral comparison of the marked character ranges

`markedRangeStatement` proves `MarkedRangeStatement`. On the marked geometric
torus the image of the rational characters of the endoscopic group equals the
image of the twist-invariant rational characters of the original group. The
equality holds in the integral character lattice.

This comparison is derived from the marked tori and ellipticity in J.-P.
Labesse, *Stable twisted trace formula: elliptic terms* (2004), II.4,
pp. 493–495 and IV.3, pp. 516–518. It supplies the character comparison for
the split conorm of V.4, pp. 528–529.

## Extending a character of a maximal torus

Let $i:S\to G$ be a maximal torus in a connected reductive group. Suppose
that a rational character $\chi$ of $S$ pairs to zero with each absolute
coroot. We show that it extends to $G$ in characteristic zero.

First work over an algebraically closed field. In `geometric_extension` the
central derived product provides the derived subgroup $d:D\to G$, and
`cocenterQuotientExistence` provides a torus quotient $q:G\to Q$ by $D$.
Both $S$ and $Q$ are split. Choose a root datum for $i$. The comparison
`characterLattice.cocenter_coweight_comparison_of_structuralInputs` applies
with the ambient group and Levi both equal to $G$, the identity inclusion,
the same root datum on each side, and the zero cocharacter. Every root
vanishes on this cocharacter. The comparison therefore identifies the image of

$$
  (q\circ i)^*:X^*(Q)\longrightarrow X^*(S)
$$

with the annihilator of all the coroots. Its structural inputs are root
datum existence, semisimplicity of $D$, surjectivity of the product of $D$
and $S$, and the theorem on their intersection. This is an equality of
integral lattices, so the character itself is the restriction of $q^*\xi$
for some $\xi\in X^*(Q)$.

For `extends_of_maximalTorus` we pass to an algebraic closure. The maximal
torus remains maximal, and the definition of `GeometricRoot.pairs` includes
every pair from the chosen datum. Apply the preceding argument to the base
change of $\chi$. To descend the resulting character, `descend_extension`
identifies the target multiplicative group with the base change of the one
over the ground field. Each Galois conjugate restricts to the same character
of the torus. Restriction is injective by `injective_of_center`, since the
maximal torus is its own centralizer and contains the centre. Thus all
conjugates coincide. `descends_iff` gives a ground-field character, whose
restriction is $\chi$ by faithfulness of base change.

## Application to the two markings

`MarkedCharacters.ranges_of_annihilators` uses ellipticity to kill coroot
orbit sums on the simply connected side. Twist invariance makes the values
on each orbit equal, and the integer pairing has no torsion. This gives
vanishing on each coroot. The projected coroots give the corresponding
vanishing for the endoscopic torus. Apply the extension theorem to each
maximal torus. The comparison through invariant torus characters, including
descent along the inner twist, now gives the asserted equality of ranges.
