# Imaginary twists in a pair of Levi groups

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, p. 45, parametrizes the inductions in (3.11) by
$i\mathfrak a_{M,Z}^*/i\mathfrak a_{N,Z}^*$ for $M\subseteq N$, with $N$
in the role of the ambient group. This module gives a character model for
the relative parameters using the height image at the chosen places.

`LeviInputs.between` is the unique factorization of the represented
inclusion of $M$ through the inclusion of $N$. Cancellation proves identity
and composition. On adelic points the maps carry the common centre to
itself by the specified identifications. They carry the central height
domain into the corresponding domain for $N$, since multiplying by a
suitable central element gives a norm-one point and maps preserve the
norm-one condition.

`Level.relativeDomain` is the inverse image of the adelic central height
domain of $N$ in $M_V$, that is $M_V\cap N_V^Z$. It contains $M_V^Z$.
`reducedHeight` maps $M_V$ to its height image modulo the heights of
$M_V^Z$, with kernel exactly $M_V^Z$. Restrict this map to the relative
domain and give its image the subgroup topology. `RelativeTwists` is the
Pontryagin dual of that image. With full real height images and the usual
vector space topologies, the character model corresponds to restricting
imaginary linear forms to the kernel of the height projection to $N$,
which kills the forms from $N$. No comparison theorem with a Euclidean
model or normalization of Haar measure is assumed in these definitions.

`relativeTwist` pulls back to a continuous circle character of the
inducing subgroup, trivial on $M_V^Z$. Surjectivity onto the height image
implies injectivity of this construction. For $M=N$ the entire inducing
subgroup is $M_V^Z$, so the parameter space has just one point.
