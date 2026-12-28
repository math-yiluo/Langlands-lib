# Self-induction and evaluation at the identity

Arthur, *A stable trace formula I. General expansions and stabilisation*, §3, pp. 47–49, (3.14)–(3.16), uses the ordinary character for the term induced from the whole group. This module supplies an internal Hilbert space argument for that identification. It applies to a section model `R` over a group `H` when the inducing map acts as the identity and the completed section space is nonzero.

`InducingSections.NormalizedAtOne` requires that evaluation at the identity preserve the norm on the dense subspace of sections. This is the norm formula for the quotient consisting of one point with mass one. The formula is an explicit hypothesis on the model.

`equivalence` extends evaluation by density to a linear isometry. Right translation and covariance give the intertwining identity on sections, and continuity extends it to the completion. The range is closed by completeness, invariant by intertwining and nonzero by injectivity. Irreducibility of the inducing representation therefore gives surjectivity.

For a compactly supported continuous complex test and a Borel measure finite on compacts on a second countable group, `character` moves the isometry through the integral. If the integrated action on sections is trace class, unitary conjugation gives trace class on the inducing space and equality of the character with the operator trace on sections. Both integrals use the same measure.
