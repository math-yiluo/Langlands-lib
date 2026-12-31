# Archimedean tori and global torus choice for a quasi-split group

`archimedeanTorus` proves `ArchimedeanTorusStatement` of `CriterionQuasiSplitChoice`.
For a simply connected quasi-split group over the completion $K$ of a number field
at an infinite place, it gives a maximal torus $T$ satisfying `Adelic.ArchimedeanNorm`.
This requires a norm preimage for every invariant cocharacter over any finite
algebraically closed extension $M/K$ with a nonidentity $K$-automorphism $\tau$.

## The two kinds of infinite place

At a real place the algebraic closure $E$ of $K$ is finite by
`Global.finiteArchimedeanAlgebraicClosure`. Its Galois group has order two by
`GaloisCohomology.card_closureGalois`, so $[E:K]=2$. The group remains quasi-split
over $E$. Apply `GroupScheme.exists_quadraticOppositeBorelTorus` to get a maximal
torus defined over $K$ whose extension is the intersection of a Borel with its
Galois conjugate.

For the specified $M$ choose a $K$-isomorphism $e:E\to M$. Conjugating $\tau$ by
$e$ yields a nonidentity element $\sigma=e^{-1}\tau e$ over $K$. Since $T_E$ is
split, extension of cocharacters along $e$ is an additive equivalence $i$. Galois
compatibility gives $i(\sigma a)=\tau i(a)$. Thus a $\tau$-invariant cocharacter
is $i(a)$ with $\sigma a=a$. By `Adelic.quadraticOppositeNorm` we have
$a=b+\sigma b$, giving $i(a)=i(b)+\tau i(b)$ as required.

At a complex place choose any maximal torus. The identification of $K$ with the
complex numbers implies that $K$ is algebraically closed. The map $K\to M$ is
therefore surjective and every $K$-automorphism of $M$ is the identity.

## Application over the number field

`quasiSplitTorusChoice` applies `Adelic.quasiSplitTorusChoice_of_archimedean` to
this result. For a simply connected quasi-split group over $F$ and finite Galois
subfields $L,D$ of its algebraic closure, it gives an $F$-maximal torus split by
a finite Galois field $E$ containing both. Its cocharacter lattice has zero
decomposition invariants at a chosen finite place and those ramifying in $L$.
At each infinite place, invariants under a nonidentity stabilizer element $s$
lie in the image of $1+s$. The global step uses simultaneous approximation and
comparison of cocharacters as described in `CriterionQuasiSplitChoice`.
These are the local conditions used to solve central factor sets in
`CriterionTorusReduction`, an auxiliary step toward the lift in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), Theorem IV.2.2, p. 515.
