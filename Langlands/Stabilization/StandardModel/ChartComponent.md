# Enumerating a component

`ChartWeyl.rebase` puts a specified chamber and chart on any enumeration with the same torus, recomputing the action matrices in these coordinates. `ChartWeyl.enumeration` applies this construction to the finite normalizer enumeration of a reductive group. For a component represented by a normalizing element $s$, right translation by $s^{-1}$ and the chart action identify the indices on this component with the connected reflection group. The kernel assertion identifies equality of actions with congruence modulo the torus, and completeness of the normalizer enumeration then proves both directions of the bijection.

Specializing to the identity component gives the denominator in the connected average. For general $s$, the action of a representative is the product of the translated action and the lattice action of $s$. When the determinant test holds, `RegularComparison.torsion` and `RegularSlice.change_order` prove that this product has finite order.

The bijection restricts to regular elements by `ChartWeyl.regular_iff`. On each summand `ChartWeyl.Data.coset_sign` gives the same sign determined by the fixed rank. Summing the constant over the regular indices yields `connected_formula`, including the parity condition from the definition.
