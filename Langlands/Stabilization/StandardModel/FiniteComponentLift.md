# Lifting connected centralizers

`FiniteComponentLift.image` proves the connected centralizer image
identity used in the central quotient argument of Arthur, *Unipotent
Automorphic Representations: Global Motivation*, §8, Lemma 8.2,
pp. 56–57. For a regular central quotient $q:A\to B$ between connected
reductive matrix groups with finite centres, it gives
$$q(C_A(s)^\circ)=C_B(q(s))^\circ$$
for every $s\in A$. All components here use the complex topology.

The entries of $q$ are continuous by regularity. Continuity of the
inverse entries follows by evaluating at the group inverse. Algebraic
subgroups are closed by continuity of polynomial evaluation. The
ambient matrix unit groups are locally compact and second countable
via the embedding that records a matrix and its inverse. Thus the open
mapping theorem for topological groups applies to $q$. It is also closed
since the saturation of a closed set is the finite union of its kernel
translates and $q$ gives the quotient topology.

The elementary topological lemma `lift` concerns any open and closed
map to a preconnected space with a finite fibre over $f(x)$. Each
nonempty clopen subset maps onto the target. Consequently a clopen set
is determined by its intersection with that fibre, as witnessed by
taking differences. Only finitely many clopen neighbourhoods of $x$
exist. Their intersection is itself clopen and preconnected by minimality,
so the component of $x$ maps onto the target.

Apply this to the map from $q^{-1}(K)$ onto $K=C_B(q(s))^\circ$.
On the component of the identity in this inverse image the continuous
commutator $u\mapsto us(su)^{-1}$ takes values in the finite kernel.
It is constant there and equals one. Hence the lifted component lies
in $C_A(s)^\circ$. Continuity and preservation of commutation give
the reverse inclusion of images.
