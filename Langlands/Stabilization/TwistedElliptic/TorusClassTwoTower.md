# Inflation and the degree of a splitting field

Let \(E\subset L\) be finite Galois splitting fields over a number
field \(F\). The parameter attached to \(x\in X_*(T_E)^{\operatorname{Gal}(E/F)}\)
over \(L\) is \([L:E]x_L\). This is the transition formula needed to
compare two representatives over a common field.

* `character` evaluates rational characters modulo integers with
  denominator \([E:F]\). Its kernel is the norm lattice by
  `value_zero_iff` and the Galois degree formula. `character_extend`
  follows from multiplicativity of degrees.
* `ev_extend` identifies evaluation of the original tensor with
  evaluation after inclusion of idele classes and extension of
  cocharacters. The inflation law `toCocycle₂_inflation` expresses the
  included fundamental cocycle as \([L:E]\) times the new one plus a
  coboundary. Tensoring its primitive with \(x_L\) gives `correction`.
  Passing to classes gives `point_extend`.

For any positive integer \(d\), `larger` finds a finite Galois
overfield of degree divisible by \(d\) over \(F\). It prescribes
divisibility of the local degrees above one finite place using
`exists_le_localDegreesDvd`, then uses divisibility of the global
degree by a local degree. Thus a homomorphism represented by a
fraction \(x/d\) in `exists_value` can be represented with the
required field degree as denominator, as `character_surjective`
asserts.
