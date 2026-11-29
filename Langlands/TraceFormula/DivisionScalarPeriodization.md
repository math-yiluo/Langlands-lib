# Periodization over rational division units modulo scalars

For a continuous adelic function supported in a compact set times the
scalar ideles, sum its translates over the left cosets of the rational
scalar subgroup. On a compact set of arguments \(N\), every contributing
representative lies in \(C N^{-1}\) times the scalars, where \(C\) is the
compact set for the support. Centrality of the scalars gives this
inclusion. `finite_rationalScalarCosets_of_compact_mul` then gives a
finite sum on \(N\), hence continuity of the periodization.

If the function has scalar character given by a Hecke character, its
rational scalar character is trivial. Right multiplication permutes
the rational cosets, giving left invariance under principal points.
With a finite-order character the periodization is also left invariant
under the positive split centre. `divisionQuotientPeriodization` uses
these invariances to descend to the canonical automorphic quotient.
Once the cutoff leaves only the rational scalar coset at the identity,
the descended value there is the original value at the identity.
