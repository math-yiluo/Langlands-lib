# Arthur's constants and the two expansions

`Langlands.Stabilization.StandardModel.sigma` proves `SigmaStatement`.
For complex reductive matrix groups it supplies finite Weyl and elliptic
enumerations, matrix realizations of central quotients, and a unique
supported family of real constants satisfying the quotient law and both
comparison formulas. The comparisons hold for every allowed choice of
representatives, charts and positive roots.

The numerical laws are those of Arthur, *The Endoscopic Classification of
Representations*, Prop. 4.1.1, pp. 167–168, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
Prop. 5.1.1, p. 101. For a union we use Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8, (8.1), p. 54, and Theorem 8.1,
p. 55. The paired page of `SigmaStatement` explains the denominators.
The proof follows the recurrence and the commuting-pair argument of §8.
The modules below also establish the geometric facts used in that argument.

## Constructing the constants

`MaximalTorus` and `TorusRank` give full Weyl enumerations.
`ComponentTransversal` constructs the finite elliptic transversals. If a
component contains an elliptic element $s$, it has finite order $k$ and
every elliptic class meets $sT$ for a maximal torus $T$ of the connected
centralizer. On this translate one partitions the points $st$ according
to the coincidences among the weights of $t^k$. Within any pattern
containing an elliptic point, the powers lie in a finite centre. The
power map on $T$ has finite fibres. Taking orbit representatives and
combining components proves `ComponentTransversal.enumerations`.

For a connected reductive $H$ with finite centre, `SigmaRecursion.value`
solves the elliptic expansion for the term with full centralizer. With
$H_s=C_H(s)$ and one elliptic representative per class it sets

$$
 \sigma(H)=\frac{1}{|Z(H)|}\left(i(H)-
 \sum_{s\, :\, H_s\ne H}\frac{\sigma(H_s^\circ)}{|\pi_0(H_s)|}\right).
$$

Each central element contributes once with denominator one. In a proper
centralizer the dimension of the complex span of the matrices strictly
decreases, since all matrices in that span commute with $s$. This gives
the recursion. The value is zero off the stated domain.
`ConnectedTransversal` supplies the choices for the recursion, and
`ComponentTransversal` transfers the connected comparison to arbitrary
choices.

`QuotientComponents.realizations` constructs a quotient by representing
the group on the span of translates of invariant equations for the given
central subgroup. It proves the kernel, reductivity of the image and the
image formula for the identity component. The numerical quotient law
is proved for every allowed map. In the finite-centre case the Weyl
numbers agree by transport across a torus isogeny. The induction in
`CentralQuotientReduction` matches the proper terms using the induced
maps of connected centralizers and the weighted class count of
`CentralFibres`. Subtraction leaves the ratio of the centre orders.
`SigmaReductions` also treats infinite centres and the zero factor for an
infinite kernel.

## From commuting pairs to the component formula

Write $H=G^\circ$ and $S=Hg$. `WeylExchange.law` inducts on the dimension
of the matrix span of $H$. The toral case uses `torusComparison`. Other
preliminary cases include an infinite fixed centre and a component with a
representative centralizing $H$.

For the remaining case, sum over commuting pairs in $S\times H$ in both
orders. On the elliptic side `CommutingPair.Enumeration.interchange`
equates the sums, retaining the component orders of centralizers. The
corresponding Weyl identity is `WeylExchange.Exchange`. Induction identifies
the contributions from proper centralizers. The remaining difference is a
positive multiple of $i(S)-e_\sigma(S)$ by `PairDiagonal.transfer`, with
the identity ensuring positivity. The Weyl identity therefore suffices.

`RegularComparison.exchange` proves this identity from equality of two
signed regular averages. `WeylDisplacement` evaluates the sum indexed by
classes in $H$, and `SliceTrace` evaluates the sum indexed by classes in
$S$ using the normalizer of a translate $sT$. Each evaluation has a
vanishing test on two-torsion. If $S$ contains no torsion element, both
sums vanish, since a regular Weyl representative would have finite order.

## Matching the regular averages

`SigmaReduction` proves `RegularComparison.comparison` by choosing the
two sets of torus data together. This is where the five inputs of
`sigmaReduction` enter.

1. `matrixScheme` realizes the connected matrix groups and their charted
   tori by group schemes. `matrixRootScheme` identifies the Lie roots with
   the matrix tangent roots. `matrixWeyl` gives the full reflection group
   on the chart lattice, the torus kernel and a base for the chosen chamber.
2. For a torsion representative $s$ and a maximal torus $T$ of its connected
   centralizer, `RegularSlice.ambient` finds an $s$-stable ambient maximal
   torus. `matrixSubtorusCentralizer` identifies the full centralizer of
   $T$ in $H$ with this ambient torus. One can choose the ambient chamber
   by restriction to $T$.
3. `Pinning.translate` adjusts $s$ by a torsion point of the ambient torus
   to permute chosen simple root vectors. Sums of vectors with a common
   restriction exhibit the restricted simple roots in the new centralizer.
   This allows `RegularSlice.lifts` to lift the Weyl elements commuting
   with the twist into the connected centralizer.
4. In `RegularSlice.compare`, the compatible chamber makes the slice
   parity character the restriction of the ambient character. Ambient
   parity therefore implies slice parity. The converse can fail. If only
   the slice passes its test, translation permutes the lifts and changes
   the signed sum by a nontrivial factor, forcing it to vanish
   (`twisted_zero` in [SliceTranslation](SliceTranslation.md)). Thus
   `twisted_formula` puts the slice average under the same ambient test
   as `ChartWeyl.connected_formula`.
5. When ambient parity holds, `fixed_rank` equates the rank of the fixed
   lattice with the rank of $T$, so both signs are $(-1)^{\dim T}$.
   `RegularSlice.fixed_count` gives the regular proportion on the
   translated torus in terms of the commuting Weyl subgroup.
   `Langlands.LinearAlgebra.foldingElliptic`, applied in `ChartFolding`,
   equates this proportion with that in the twisted Weyl coset. This
   also covers the case of a nonzero common fixed sublattice, when both
   regular sets are empty.

Finally `WeylExchange.reduce` applies `sigmaUnion_of_component` using
conjugacy of maximal tori. The Weyl sum over a union is divided by
$|W(H)|$, so it adds the component contributions, including zero for the
empty union. The elliptic classes are taken under $H$ and also add over
the components. `sigma_of_laws` uses `sigmaUniqueness` to conclude
uniqueness. The theorem `sigma` supplies all five proofs to `sigmaReduction`,
leaving no additional hypotheses.
