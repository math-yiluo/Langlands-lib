# Arithmetic levels for the absolute Weil group

`MatrixPairing.absoluteLevel` constructs the arithmetic input of
`MarkedArithmetic` for a pairing whose Weil projection is `S.toGalois`,
where `S` is a `WeilMapSystem` for the family `arithmeticClasses` over
the algebraic closure of the number field. The construction accepts a
prescribed finite Galois level $K$. By `le_absoluteLevel` the resulting
level contains $K$.

## Surjectivity at a level

`WeilTower.exists_lift` works with a countable join semilattice of
indices and a system of sets with surjective transition maps satisfying
the identity and composition laws. Start at a specified index $i$ with
a specified value $x$. Enumerate the indices by $f\colon\mathbb N\to I$,
put $t_0=i$ and $t_{n+1}=t_n\vee f(n)$, and lift $x$ successively.
The composition law makes these lifts compatible between any two
indices of the sequence. At an arbitrary $j$ project from some $t_n$
above $j$. Comparing any two choices in the increasing sequence proves
independence, and projecting from the same term proves compatibility
for all $j\le k$.

`WeilTower.countable_levels` applies the primitive element theorem
inside each finite Galois intermediate field. Its generator maps to
an algebraic element of the ambient field which generates the given
intermediate field. This gives an injection into the set of algebraic
elements, countable because the base number field is finite dimensional
over $\mathbb Q$. The ambient field itself need not be countable.

For the relative Weil groups, [`WeilAbelianization.level_surjective`](../Local/WeilAbelianizationProof.md)
constructs compatible lifts along a countable cofinal tower. The family
belongs to the defining subgroup of the absolute Weil group. Its
coordinate at the prescribed level is the specified element.

## The arithmetic extension

`TorusClass.split_both` enlarges $K$ so that both tori of the elliptic
resolution split. At this larger level use the normalized representative
of the arithmetic fundamental class chosen by `ClassExtension` and the
projection `S.toLevel`. The projection is onto by the preceding argument.
`restrictNormalHom_toGalois` verifies its compatibility with the
projection of the matrix pairing. Existence of the system `S` and the
matrix pairing are inputs to this construction.
