# Constructing the endoscopic torus model

`endoscopicTorusModel` proves `EndoscopicTorusModelStatement` over a field
of characteristic zero. The construction uses the given admissible embedding
$t:T\to G^*$ itself as the maximal torus in the resolution. This is the
algebraic part of the construction in Labesse, *Stable twisted trace formula*
(2004), §§III.3 and IV.3.

## Restricting the twist

Over the algebraic closure, the twist preserves a Borel pair whose torus
has image $T$. Equality of the two subgroup functors for $T$ and its
translate descends by faithful flatness. Hence the twist restricts to an
automorphism $e$ of $T$. Take a simply connected cover of the derived
subgroup and the inverse image $T_{\rm sc}$ of $T$ on this cover.
`lift_twist` lifts both the twist and its inverse and checks that the
lifts compose to the identity by cancellation through the central isogeny.
The inverse image condition then gives the induced automorphism $u$ of
$T_{\rm sc}$.

## Why the fixed group on the cover is a torus

Work over the algebraic closure. For a preserved pinning, the sum of the
positive coroots defines an invariant regular cocharacter. Its parabolic
and centralizer give a preserved Borel pair. In `torus_alignment` choose
a conjugator $g$ from that pair to the pair witnessing admissibility.
The element $g^{-1}\theta^*(g)$ stabilizes both the initial Borel and
its torus, so its Weyl element is trivial. Thus conjugation by $g$
intertwines the twists on the tori.

Lift this conjugation to the simply connected cover. The pinned cover
torus and $T_{\rm sc}$ identify after transport because they represent
the same inverse image. In `permutes_coroots` compare the images of the
simple coroots downstairs using the pinned automorphism. Cancellation
through the central isogeny for maps from $\mathbb G_m$ gives the
corresponding permutation upstairs. The simple coroots span the entire
cocharacter lattice by simple connectedness, so the dual fundamental
weight basis of characters is permuted as well.

`split_fixed_of_basis` proves the needed general fact about a split
torus with a permuted character basis. Group the basis elements by their
restrictions to the fixed subgroup and choose one representative of
each class. Sending each basis element to its representative defines a
lattice endomorphism and hence a torus endomorphism. Its restriction to
the fixed subgroup is the identity. Its image lies in the fixed subgroup
because a character and its translate have equal restrictions. This makes
the fixed subgroup a retract of a split torus, hence a split torus.
`fixed_torus` checks the fixed condition on all test schemes after base
change and descends the torus property to the original field.

## Resolution and quotients

Let $I$ be the full kernel of $1-e$ on $T$. Cartier smoothness applies
in characteristic zero. The identity component is reductive since a
unipotent subgroup maps trivially to a torus. It is commutative, so its
derived cover is trivial. The toral subgroup of the resolution is all
of $I$. To check the centralizer condition, `centralizer_fixed` uses
`invariant_cocharacter` from `EndoscopicTorusDescentProof` over the
algebraic closure. The cocharacter factors through $I$ and its centralizer
is $T$. The resulting containment of centralizers descends faithfully
flatly.

Finally `quotients` factors $x\mapsto x e(x)^{-1}$ through its schematic
image $V$. The projection to $V$ is the fppf quotient by $I$.
The image is a torus and `torusClosedQuotient` gives the coinvariant
torus $T/V$. The proof `assemble` uses these two quotient maps, the
trivial derived cover of $I^\circ$, and the fixed torus on the cover
of $G^*$ to supply the resolution and all the model data.
