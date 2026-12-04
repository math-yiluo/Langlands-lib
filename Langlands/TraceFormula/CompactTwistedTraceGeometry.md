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
geometric unfolding on a cocompact discrete quotient. Its hypotheses are as follows:

- `G` is a locally compact, Hausdorff, second-countable topological group with Borel
  σ-algebra, and `μ` is a Haar measure on `G` that is also right invariant.
- `Γ` is discrete with compact quotient `Γ \ G`. The quotient measure `ν` is compatible with
  `μ` and counting measure on `Γ`.
- `θ` is a continuous group automorphism of `G` with `θ x ∈ Γ` exactly when `x ∈ Γ`.
- The inverse of the induced quotient automorphism `Γ x ↦ Γ θ(x)` preserves `ν`.
- `f` is continuous with compact support.

The twisted operator on `L²(Γ \ G, ν)` is pullback by the inverse quotient automorphism
followed by integrated right translation against `f`. If this operator is trace class, its
trace equals the finite sum of twisted orbital integrals over the representatives of
`contributingTwistedClasses`, weighted by the centralizer quotient volumes. The formula holds
for every family of centralizer and quotient measures compatible with `μ` and counting
measure.

This is the compact-quotient case of the simple twisted trace formula in Getz and Hahn,
*An Introduction to Automorphic Representations* (2024), Corollary 18.5.1, formula (18.36),
printed p. 488 (PDF p. 495), registered as `getz-hahn-2024-automorphic-representations`. The
twisted action, twisted centralizer and inverse pullback `I_θ` follow (18.30), (18.31) and
(18.33), printed pp. 486–487. The weighted sum has the shape of the geometric side of
Clozel (1991), §4.3, formula (4.6), printed p. 122, registered as
`clozel-1991-selfdual-galois`. Clozel uses Tamagawa measures there; this file allows any
compatible measures.
