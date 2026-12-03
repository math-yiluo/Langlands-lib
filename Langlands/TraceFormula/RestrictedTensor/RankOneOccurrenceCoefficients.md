# Realizing smooth rank-one coefficients in a unitary occurrence

`rankOneOccurrenceCoefficientRealization` realizes the normalized smooth
rank-one coefficient `ψ(ρ(g)w)` in an isometric Hilbert action `π`
containing an injective intertwiner `j` from the admissible model `ρ`.
Both Hilbert vectors are fixed by a compact open subgroup. The input
specifies a smooth rank-one operator `v ↦ ψ(v)w` with `ψ(w) = 1`.
The topological group carries its Borel σ-algebra and a Haar measure,
which provides the compact average.

The rank-one operator takes values in a fixed space and is right invariant
under the same compact open subgroup. Evaluating it on `w` shows that `w`
is fixed, and applying `ψ` to its right invariance shows that `ψ` is fixed
in the dual action. Admissibility makes the fixed space finite-dimensional.
The intertwiner carries it to a closed subspace of the Hilbert space. Riesz representation
there supplies the first Hilbert vector `y`. The functional `⟪y,j(·)⟫` and
`ψ` agree on the fixed space, and each is unchanged by the normalized compact
average. They therefore agree on the full model. Applying the intertwiner to
`ρ(g)w` gives the coefficient `⟪y,π(g)j(w)⟫`.

This identifies the smooth local coefficients used in the factorization
of a global zeta integral with coefficients in the ambient unitary
occurrence. See Godement–Jacquet, *Zeta Functions of Simple Algebras*
(1972), formula (13.8.1) in the proof of Corollary 13.8.
