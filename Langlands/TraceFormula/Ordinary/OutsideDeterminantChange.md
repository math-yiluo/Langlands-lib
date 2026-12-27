# Restricting the determinant data to fewer places

Let V be the finite set of omitted finite places and let T contain V.
The partial products of Arthur, *A stable trace formula I. General expansions*,
§3, (3.7)–(3.8), then lose the factors indexed by T minus V. This module
transfers the splitting law `Satake.distinct_change` to the coefficients
formed from the ordered determinants.

`restrictTwists` keeps the same central elements at each place outside T.
The twist equation follows from `block_restrict`. `restrictPair` keeps both
closed subgroups and their Lie decompositions. `pairPolynomial_restrict`
shows that the polynomial used for the ordered intersection at a retained
place is unchanged, for every twisting functional.

`LeviRadicals` supplies the subgroups at each Levi in the original geometry.
`determinants` uses `determinantCoefficient` there and zero elsewhere.
`restrictRadicals` restricts the subgroup data place by place. For unitary,
star-compatible data with injective signed vectors and finite-order partial
products on the distinct positively scaled weights of a reference chamber,
`determinants_eq` identifies the coefficients with `distinct` at every Levi.
In particular the coefficient for the initial Levi is one.

`determinants_change` rewrites the left side by this identification and
uses `distinct_change`. Each Levi in the subsystem splitting sum belongs
to the original Levi set by `subsystem_levi`, so the same identification
applies after restriction to the first coefficient of every summand. The
second coefficient is `finiteCoefficient` for T minus V, with one root
representing each weight and unit factors on redundant indices.
