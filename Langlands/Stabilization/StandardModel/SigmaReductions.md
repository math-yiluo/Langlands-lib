# Reductions for Arthur's comparison

`SigmaReductions.reduce` is a conditional step towards `SigmaStatement`.
It combines the recurrence, uniqueness and passage to unions with the
torus calculation, using Arthur, *Unipotent Automorphic Representations:
Global Motivation*, §8, pp. 54–58, (8.1)–(8.3), Theorem 8.1 and
Lemma 8.2.

## Enumerations and the torus case

Assume `TorusConjugacy` and one Weyl enumeration of the full group.
For $g\in G$ there is $a\in G^0$ for which $ag$ normalizes the chosen
torus. Its representative in the enumeration belongs to the same
component. Applying this to all powers of $g$ gives a repetition in a
finite set, so a positive power lies in $G^0$. For a union $U$ of
components, restrict the Weyl enumeration to representatives in $U$.
For elliptic classes, take a union of transversals indexed by the
distinct components occurring in $U$. Conjugation by $G^0$ stays in
one component, which gives uniqueness in this union.

`EnumerationInput` only requires elliptic transversals for single
components with non-toral identity component. The other transversals
come from `TorusComparisonStatement` using the power just obtained.
`value_bot` computes the recursive value at the trivial group for any
choices. Every maximal torus there has rank zero, the Weyl determinant
is $1$, and every elliptic transversal consists of the identity. This
supplies the normalization $\sigma(1)=1$, so `component` obtains the
toral comparison for every Weyl enumeration and every elliptic
transversal.

## Central quotients

`diagonal_eq` identifies the coefficient of $\sigma(G)$ in the
recursion with $|Z(G)|$. For a connected group with finite centre,
each central element has finite order and is therefore semisimple.
It forms its own elliptic class. The centralizer is full exactly for
these elements.

Let $q:G\to H$ be surjective with central kernel. When the kernel is
finite and $G$ is connected, any lift $x$ of a central point of $H$
is central. Indeed $a\mapsto ax(xa)^{-1}$ is continuous, takes values
in the finite kernel, and sends the identity to the identity. The map on
centres is therefore surjective, with the same kernel as $q$.
`center_order` gives $|Z(G)|=|\ker q|\,|Z(H)|$ with `Nat.card`, including
the infinite-centre case. When both centres are finite, equality of
the two Weyl numbers and equality of the sums over proper centralizers
give equality of the diagonal terms by subtraction. Cancelling the
order of the target centre gives (8.3). With infinite centres both
constants vanish. For an infinite kernel the source centre is infinite,
and `Nat.card` of the kernel is zero, so both sides again vanish.

The remaining hypotheses are `TorusConjugacy`, `EnumerationInput`,
`TorusComparisonStatement`, `CentralQuotientRealizations`, the two
finite-centre equalities in `FiniteCenterInput` and the single-component
comparison `NonToral` for the recursively defined family. The choices
can be obtained by `SigmaRecursion.choices` from `enumerations`.
The proof of (8.3) here still requires the comparison of the proper
centralizer sums in Arthur's Lemma 8.2.
