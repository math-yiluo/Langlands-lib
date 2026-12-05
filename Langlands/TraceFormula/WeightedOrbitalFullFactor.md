# Weighted orbital integrals as ordinary orbital integrals, and through a full direct factor

The module `Langlands.TraceFormula.WeightedOrbitalFullFactor` proves three facts about the
character-weighted orbital integrals `weightedOrbitalIntegral` of
`Langlands.TraceFormula.AbstractSimpleWeightedStatement`.

## Orbit-weighted functions

Let `G` be a group, `δ ∈ G`, `ω : G →* Circle` and `f : G → ℂ`. The function
`orbitWeight ω δ f : G → ℂ` takes at `g` the value `ω(x) f(g)` for one chosen `x` with
`x⁻¹ δ x = g` (by `Classical.choose`), and `0` when `g` is not conjugate to `δ`.

- `orbitWeight_conj`: if `ω` is trivial on the centralizer `C_δ`, then
  `orbitWeight ω δ f (x⁻¹ δ x) = ω(x) f(x⁻¹ δ x)` for every `x`. Two conjugators `x`, `y` with
  `x⁻¹ δ x = y⁻¹ δ y` differ by `y x⁻¹ ∈ C_δ`, so `ω(x) = ω(y)`.
- `orbitWeight_eq_zero_of_not_mem`: the value off the class of `δ` is `0`.
- `orbitalIntegral_congr_conj`: an orbital integral depends only on the values of the function
  on the class of `δ` (the descended integrands agree pointwise on `C_δ \ G`).
- `weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight`: when `ω` is trivial on `C_δ`,
  `weightedOrbitalIntegral ω δ hω ν f = orbitalIntegral δ ν (orbitWeight ω δ f)` for every measure
  `ν` on `C_δ \ G`; the two descended integrands agree at every coset.

No continuity, measurability or integrability is involved: both sides are Bochner integrals of
the same function on the coset space.

## A full direct factor

Let `D : A × Y ≃ₜ* X` be an isomorphism of topological groups, `δ ∈ Y` and `δX = D (1, δ)`. With the
identity twists, `fullFactorOrbitQuotient` of `Langlands.TraceFormula.FullFactorTwistedOrbital`
identifies `C_δ \ Y` with `C_{δX} \ X`.

- `fullFactor_mem_centralizer`: `D (1, c)` centralizes `δX` when `c` centralizes `δ`.
- `fullFactorWeight D ω` is the character `y ↦ ω (D (1, y))` of `Y`; `fullFactorWeight_trivial`
  says it is trivial on `C_δ` when `ω` is trivial on `C_{δX}`.
- `weightedOrbitalIntegral_fullFactor`: for `ω` trivial on `C_{δX}`, the weighted orbital integral
  at `δX` in `X`, for the image of `ν` under `fullFactorOrbitQuotient`, equals the weighted orbital
  integral at `δ` in `Y`, for `fullFactorWeight D ω` and `ν`, of `y ↦ F (D (1, y))`. The proof
  converts both sides to ordinary orbital integrals of orbit-weighted functions, applies
  `twistedOrbitalIntegral_fullFactor`, and compares the two functions on the class of `δ`,
  using `D (1, x⁻¹ δ x) = D (1, x)⁻¹ δX D (1, x)`.
- In `weightedOrbitalIntegral_average_fullFactor`, `Y` is Hausdorff, locally compact and
  σ-compact, and both `A` and `Y` are second countable. The spaces `A`, `X` and `C_δ \ Y`
  carry their Borel σ-algebras. The class of `δ` is closed in `Y`, and `ω` is a continuous
  character of `Y` trivial on `C_δ`. The measure `αA` on `A` is σ-finite and `ν` on
  `C_δ \ Y` is s-finite, with both finite on compact sets. For continuous compactly supported
  `F` on `X`, the weighted orbital integral of `y ↦ ∫ F (D (a, y)) dαA` is the average over
  `A` of the weighted orbital integrals of `y ↦ F (D (a, y))`. The orbit map is a closed
  embedding (`isClosedEmbedding_twistedOrbitFunction_id`), so `(q, a) ↦ D (a, orb q)` is
  also a closed embedding. Thus `(q, a) ↦ F (D (a, orb q))` is continuous with compact
  support. Multiplication by the continuous weight of absolute value `1` preserves
  integrability (`Integrable.bdd_mul`), and Fubini (`integral_integral_swap`) exchanges
  the integrals.

These are the weighted forms of the lemmas of `FullFactorTwistedOrbital`, used to remove the
average over the positive points of a central torus from a weighted orbital integral, as in the
proof of Henniart–Herb (1995), 7.7, where the weighted orbital integrals of the `κ`-twisted trace
formula are compared with ordinary ones.
