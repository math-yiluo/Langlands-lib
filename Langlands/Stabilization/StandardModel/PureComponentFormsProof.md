# Constructing the component distributions on pure tests

The theorem `pureComponentForms` proves `PureComponentFormsStatement` of
the module `Langlands.Stabilization.StandardModel.PureComponentForms`.
At each component it applies `RestrictedProductFormsStatement` twice, once
to the operator forms and once to the endoscopic forms of `LocalForms`.
The common evaluation hypothesis of that statement is obtained as follows.

* `insert_tuple` takes a finite set of complementary indices and arbitrary
  local points. Transport them to the image of the indices in the places
  of the number field using injectivity of `loc`. The finite-set insertion
  `finiteSetInsertion` gives an adelic point, trivial at the distinguished
  place and off that image. It therefore lies in the kernel `Away`.
* `simultaneous` evaluates all complementary tests whose windows lie in
  the chosen set at this one point. Away from the set, each source test
  is basic by `offSource`. By `D.Inputs` it is the indicator of a subgroup,
  so it has value one at the identity. The product therefore reduces to
  the chosen finite set.
* `LocalForms.units` uses `unitOp` on the source and `unitStable` on the
  partner, which matches the basic function by `fundamental`. Outside the
  image of the index map it uses the separate normalization `omitted` in
  `LocalForms`.
* `complementary_extension` checks that the local forms equal one on the
  factors outside each window, applies `RestrictedProductFormsStatement`
  to the complementary functions, and restricts the resulting linear form
  to the complementary slice space.

These two extensions and the restrictions of the two distinguished forms to
the local slice space form `X`. Then `R.Products ht X` holds by
construction, and `ComponentFormsStatement` supplies `X.Identities`,
including the factorization at the distinguished place. For
`LocalForms.pure`, take $z'=z$ in `PureTerms`. Factor both global forms at
the test `prodAt`, and split each window product into the auxiliary,
infinite and extra places. Apply the operator realization on each source,
and apply the transfer realization to the actual targets using `matchAt`.
Associativity gives the indicated order of both products.

Independently, `evaluates` proves the first conjunct `Evaluates`. It
enlarges the window by the finite support of the factors differing from
one at the complementary point. Removing the distinguished coordinate
leaves all other projections unchanged, so these are the local evaluations
at the original adelic point.
