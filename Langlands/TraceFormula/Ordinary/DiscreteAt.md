# The ordinary discrete distribution on a global K-group

Arthur, *A stable trace formula I*, §4, pp. 53 and 56–57, uses a global
K-group with a local product structure and a common central induced torus.
`DiscreteSystem` takes one `DiscreteComponent` for each global component.
The adelic embeddings identify the central images, characters, norm-one
conditions and rational points with those of the same torus. The character
is unitary. A single component gives the connected group convention.

`Level` fixes the place set \(V\) containing all infinite places, the test
spaces, the outside hyperspecial subgroups and the unramified central data
of §1, pp. 13–14. Its `outside` equality relates the unit extension to the
subgroup used for spectral labels. The bijection `indices` follows from the
local product structure since \(V\) contains the infinite places. This lets
`Tests` use global component coordinates for the finite direct sum.

`discreteAt D L t f` sums the central projections of the fixed-radius traces
on lifts of the unit extensions, using the Haar measures in the components
and probability measure on each principal central quotient. The parameter
\(t\) is real, with \(t\ge 0\) the intended range. `aDisc D` takes the
coefficient of `DiscreteData` at the indicated component and unitary class,
independently of \(V,t,f\). `mem_support` imposes the radius and central
character and excludes zero coefficients.

For the character formulas of §3, pp. 39–40, (3.5)–(3.6), `Level.value`
evaluates the character on the chosen lift in its component.
`discreteAt_expansion` sums over the tagged support and
`discreteAt_expansion_all` over the entire corresponding unitary fibre.
Both require `Level.Estimated` on the lifts. The proof sums the component
`HasSum` identities over a dependent disjoint union. Absolute summability
follows by summing norms on each fibre and then over finitely many
components. `discreteAt_lift` permits any other estimated lifts with the
same projections. `discreteAt_compare` compares equal adelic extensions
across levels by componentwise equality of the chosen lifts.
