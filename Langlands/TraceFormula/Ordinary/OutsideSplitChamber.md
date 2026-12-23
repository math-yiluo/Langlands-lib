# The outside coefficient for the split torus of SL₂

This specializes the normalizing factors in Arthur, *A stable trace formula I*,
§3, (3.7)–(3.10) and Lemma 3.2, to a Hecke character of the split torus over
a number field. The set `V` of omitted finite places contains the finite
ramification of the character. Archimedean places are omitted throughout.

In the coordinate \(a\mapsto\operatorname{diag}(a,a^{-1})\), the roots are
\(\{2,-2\}\). The proof checks reflections and integrality on these two
elements. The regular point \(1\) gives the full line `axis` and the upper
chamber \(\{2\}\). Orthogonality to \(2\) forces the ambient central space
to be zero. The positive coroot has coordinate \(1\), so `coroot_coord`
converts the root pairing into the coroot pairing by the factor \(1/2\).

`upper_products` and `lower_products` use the two adjoint lines of
`OutsideSplitFrobenius`. They realize the partial Hecke functions of \(\chi\)
and \(\chi^{-1}\) with scales \(1/2\) and \(-1/2\). For a subset of the
reference chamber, `chamber_product` applies `Satake.Products.chamber` with
the Frobenius lifts given by uniformizer values of \(\chi\). Membership in
the selected chamber chooses the upper line, and nonmembership the lower.
The resulting Euler polynomial is that of the twisted adjoint action.

`coefficient` uses the upper line and the finite order theorem for Hecke
functions. The self coefficient is one. `estimate` gives real analyticity
and integrability after division by a power of one plus the norm. Enlarging
`V` gives the splitting formula `change` with the finite Euler correction
at exactly the newly omitted places.

For unitary \(\chi\), `opposite` identifies the conjugate Euler blocks,
so `Satake.chamber_limit` applies to the two actual partial Hecke functions.
At regular spectral parameters in their joint domain, the chamber sum
of half-shifted ratios tends off the walls to `coefficient`. Only this
limit in the module requires unitarity. These results concern the outside
factor and do not identify the global discrete spectral measure.
