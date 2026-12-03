# Twisted trace geometry on a compact quotient

Let `Γ` be a discrete cocompact subgroup of a locally compact Hausdorff group `G`, and let
`θ` be a continuous endomorphism taking `Γ` into itself. `ContributingTwistedClasses` records
one representative in `Γ` of each rational `θ`-conjugacy class whose orbit meets the nonzero
set of the test function.

For a compactly supported test, any contributing representative can be twisted by `Γ` so
that the orbital test is nonzero at a point in a fixed compact set of quotient representatives.
Twisted conjugation then puts the new rational element in a compact set of `G`. Only finitely
many elements of `Γ` lie in that set, and choosing one per twisted class gives the family.

For each rational element `r`, let `C` be its twisted centralizer. To cover the quotient
`(Γ ∩ C) \ C`, apply the same compact representative set to elements of `C`. Their rational
translates give only finitely many rational twisted conjugates of `r` in the resulting
compact set. Choosing a twisted conjugator for each of those elements gives a compact set
in `C` surjecting to `(Γ ∩ C) \ C`.

`compactTwistedTraceExpansion` combines these two facts with the kernel diagonal identity and
geometric unfolding on a cocompact discrete quotient. It uses a continuous automorphism and
an invariant quotient measure from compatible Haar and counting measures. For a trace-class
twisted convolution on `L²(Γ \ G)`, the trace equals the finite sum of twisted orbital
integrals weighted by the centralizer quotient volumes. The formula holds for all compatible
centralizer measures. This is the compact case of the simple twisted trace formula in
Getz–Hahn, *An Introduction to Automorphic Representations* (2024), §18.5.1, used on the
compact twisted side of Clozel (1991), §4.3, equation (4.6).
