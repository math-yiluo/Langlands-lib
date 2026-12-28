# Local and global hypotheses for the orbital sign formula

`OrbitalSignReductionStatement` is a conditional form of
[`OrbitalSignStatement`](OrbitalSign.md). It separates the global product formula
from the local comparisons required to apply it to the neutral component of a
twisted centralizer. All five propositions use the same universe of fields.

The four hypotheses enter the argument in different ways.

1. [`KottwitzSignProductFormulaStatement`](../../GroupScheme/KottwitzSignProductFormulaStatement.md)
   gives finite support of the nontrivial rank signs and product one over the finite
   and real places for a connected reductive group over a number field.
2. [`NeutralReductiveStatement`](NeutralReductiveStatement.md) supplies such a group
   at the rational point. It also gives reductivity locally, where existence of
   quasi-split inner forms supplies the choices in the two local sign predicates.
3. [`QuasiSplitInnerFormModelUniqueStatement`](../../GroupScheme/Rational/QuasiSplitInnerFormModelUniqueStatement.md)
   makes these choices immaterial. Isomorphic neutral components have isomorphic
   quasi-split models, so the split ranks and positive Killing indices defining
   their signs agree.
4. [`AdelicEndpointLocalStatement`](AdelicEndpointLocalStatement.md) gives local
   quasi-semisimplicity and identifies the local neutral components at the rational
   point with base changes. The comparison with an adelic endpoint outside a finite
   set transfers finite support. The comparison between translated endpoints at
   every finite and real place gives invariance.

The conclusion includes uniqueness at the rational point and at every endpoint
of a stable adelic coset, together with the value one at the rational point.
The reduction is an internal implication between these Library statements.
