# The normalizing family of the split torus of SL₂

In James Arthur, *A stable trace formula I. General expansions*, §3,
p. 42, the factor indexed by \(Q\) in (3.7) uses \(\rho_{Q\mid\overline Q}\).
Take the upper triangle for the positive root in the split dual.
`pairRatio` divides the ordered pair's `pairL` at zero by its value at
one. `pair_product` in `OutsideSplitIntersection` identifies these functions
by the adjoint Euler products. For real torus coordinate \(x\),
`normalizingFamily` takes the inverse of the factor for \(Q\mid\overline Q\)
at \(x\), multiplied by the factor at the half shift. The root is \(2\), so
`halfIncrement` evaluates the dual increment on that root and divides by
four. `halfIncrement_inner` verifies that the increment represented by
\(u\) gives the shift \(u/2\).

`normalizingFamily_eq` uses `pairL_opp` and `coroot_coord` to identify the
family with `Chamber.halfShift` using `lowerL` for the upper chamber and
`upperL` for the lower chamber. For a unitary Hecke character with all
finite ramification in \(V\), `normalizing_limit` derives (3.8) on the joint
regular domain from `Satake.chamber_limit`. The approach to zero excludes
the root walls. Division in the family is totalized in Lean, with the
ordinary quotient interpretation on the regular domain.

`normalizingCoefficient` uses `Satake.r` for `lowerWeight` and hence has an
analytic value also at exceptional parameters. The finite-order result for
the inverse character gives `normalizing_estimate`, the polynomially
weighted absolute integrability of Lemma 3.2. `normalizing_self` gives the
identity for the torus itself. `normalizing_change` splits off the finite
Euler correction for an enlargement of \(V\), with the same lower weight.

For unitary characters, `normalizing_sign` compares this convention with
`SplitDual.coefficient`, which selects the upper weight in the upper
chamber. In the full SL₂ term the relative dimension is one, so
`normalizing_ambient` gives the negative of that coefficient. Finally
`normalizing_eq_of_ambient` transfers equality under pointwise conjugacy
of the twisted parameters in the ambient dual group via the sign identity.
