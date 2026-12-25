# Proof of the fibre comparison

The module proves `FibreComparisonStatement` as the theorem
`fibreComparison`. Its two conjuncts are proved separately.

## One fibre

`singleFibre` proves `Single`. For the regular sum, unfolding `spectral`,
`iWeight` and `weylWeight` writes the right side as the cast of the rational
Weyl average, while `spectral` casts each factor separately. The proof moves
the casts from `ℚ` to `ℝ` and then to `ℂ` through the product and the sum,
and distributes multiplication by the common value `A` across the sum. Membership in the filtered sum supplies the nonzero
determinant condition needed to replace each `a w` by `A`. The denominator
still counts the entire coset. For the elliptic sum, multiplication by the
common value `B` is distributed over the finite transversal in the same way.
When the two weights agree, subtracting the two identities gives
`iWeight D * (B - A)` by `mul_sub`.

## Component expansions

The second conjunct assumes `SigmaApplicationStatement` and applies
`singleFibre` pointwise to the two families of `Fibres`, with common values
`X.op hs x f` and `X.endo hs (ψ.s * x) f` supplied by `Descends`. The
coefficients come from `SigmaApplicationStatement` at the barred centralizer
`X.barred`:

- its first conjunct is the equality of the two canonical coefficients,
  which gives `Compared.weight`;
- its second conjunct identifies the weight of any chosen Weyl coset with the
  canonical elliptic coefficient, and with the first conjunct this weight
  equals the coefficient `i` of the spectral expansion;
- its third conjunct identifies the weight of any transversal with the
  canonical Weyl coefficient, and with the first conjunct this weight equals
  the coefficient `e` of the endoscopic expansion.

Substituting these into `Grouped` and moving the sign past the real
coefficient (`commuteWeight`) gives the two component expansions. The shift
`(X.terms hs ha).sPsi` of `ComponentForms.terms` is by definition `ψ.s`, so
the endoscopic values of `Descends` match the summands of the endoscopic
expansion.

## Difference and intertwining

By `sub_sub_sub_cancel_left`, the difference of the two remainders is the
spectral expansion minus the endoscopic expansion, so the invariant term
cancels. Distributing the subtraction through the finite sum and replacing
`e` by `i` gives `Compared.difference`. Under the global intertwining
hypothesis `X.op hs x = X.endo hs (ψ.s * x)` every summand vanishes, so the
difference of the remainders is zero at every test function and the two
remainders agree by function extensionality.
