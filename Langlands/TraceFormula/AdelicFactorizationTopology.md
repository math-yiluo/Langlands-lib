# Continuity and support of factored adelic tests

`continuous_of_isAdelicFactorization` writes a factored test as the
indicator of the subgroup defined by the unit conditions outside `S`,
times a finite product of projected local tests. Openness of this
subgroup implies that it is closed as well. The product of the local
continuous functions is thus continuous after restriction by the
indicator.

`hasCompactSupport_of_isAdelicFactorization` puts the support inside the
image under `finiteSetDecomposition` of the product of the local
topological supports with `awayUnitSubgroup`. The latter is compact
when the family is uniformly integral and its unit subgroups outside
`S` are compact. `IsAdelicFactorization.mul_left` translates the local
tests at `S` for a translating point whose other components are identity.
These are consequences of the restricted tensor product definition.
[Adelic tests](GeneralLinearBaseChangeLocal.md)
[Splitting the unit conditions](AdelicOrbitalSplit.md)
