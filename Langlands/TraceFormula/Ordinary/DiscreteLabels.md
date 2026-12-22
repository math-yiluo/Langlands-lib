# Collecting the discrete coefficients at a fixed level

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 39–42, defines the global discrete coefficients and
uses a choice of representatives at the places in $V$ to label the
unramified part by pairs $(\rho,c)$. The same change of indices is used
on pp. 48–49 in passing to (3.15). Here the distribution is the ordinary
component `DiscreteComponent.discreteAt` with the central character and
radius already selected.

`Spherical` restricts the global support to classes with nonzero vectors
fixed by the chosen outside compact subgroup. `spherical_expansion` applies
`hasSum_unramified` to the expansion on an estimated norm-one lift. The
vanishing of ramified characters follows from invariance of the central
projection of the lift.

`LocalLabels` supplies an assignment of each such global class to a local
unitary class with the prescribed central character and a family of
Frobenius classes outside the chosen finite places. It requires that the
level agrees with the outside group of the Hecke spectrum and the two
labels together distinguish the global classes. These are inputs. In
particular the module does not construct Satake parameters or establish
the factorization of global characters.

The discrete local set `disc` is the range of the first label. On its
fibre the outside label is injective, so `coefficient` can read off the
actual `DiscreteData.aDisc` at a pair of labels and extend it by zero
elsewhere. Its support is precisely the range of the fibre. `weighted_eq`
reindexes the sum against a function of the outside label. The identity
for totalized sums alone gives no convergence estimate.

Under the character identity with a local trace on the chosen test,
`local_expansion` groups the convergent spherical series by fibres and
pulls that trace out of each inner sum. This recovers the discrete
expansion with the outside weight one. If the local trace is nonzero at
a class, `summable_coefficient` divides out the nonzero scalar in that
fibre and proves absolute summability of its discrete coefficients.
