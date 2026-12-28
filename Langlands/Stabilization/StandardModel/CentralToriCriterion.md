# When a connected reductive group lies in a centralizing torus

`criterion` gives a sufficient condition for an inclusion $G\le T$.
Assume $G$ is connected and reductive, every torus in $G$ lies in a
fixed torus $T$, and $T$ centralizes $G$. This formulation allows $T$
to be specified in the ambient general linear group.

For a connected algebraic group, the countable polynomial tests from
`EigenvalueGroup` are simultaneously nonzero on a dense subset. Each
test is nonzero at the identity, so polynomial density gives open dense
sets and local compactness gives their dense intersection by Baire.
On that intersection `CyclicCoordinates.decompose` writes an element as
a torus point times a unipotent element. If the group has no nontrivial
tori it is therefore unipotent, since a uniform exponent for nilpotent
matrices expresses unipotence by a closed condition.

Apply this to the identity component of the common determinant kernel
in $G$. Its tori are central in $G$, so `no_torus` makes them trivial.
The resulting connected normal unipotent subgroup is trivial by
reductivity. Every unipotent element of $G$ belongs to the kernel and
lies in its identity component by matrix interpolation, as its
eigenvalues generate the trivial group. Hence the unipotent factor
in the dense subset of $G$ is always one. Closedness of $T$ gives the
claimed inclusion.
