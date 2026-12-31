# Proof that the hull volume is the value of the height family

The module `Langlands.TraceFormula.Local.ArthurWeightProof` proves
`Langlands.TraceFormula.Local.ArthurWeightStatement` as the theorem
`arthurWeight_eq_twistedWeight`.

## The statement

`A : ArthurHeights θ τ R a` gives each chamber `S` of `a` (an element of `parabolics R a`) a
height `H_S(g)` in the relative space `𝔞_M^G = relativeSpace R a`. Put `H(S) = H_S(g)`, read
as a vector of `a`, for chambers `S`, and `H(S) = 0` otherwise. The statement has two parts:

1. `λ ↦ e^{-iλ(H(S))}` (`heightFamily a H`) is a `(G, M)`-family (`IsFamily R a`);
2. its value at `λ = 0`, the regular limit `twistedWeight R a H` of the chamber sum
   `c_M`, equals the volume (`arthurWeight volume`) of the convex hull of the points
   `-H_S(g)` in `𝔞_M^G`, for the Lebesgue measure of that inner product space.

This is the first case of Mœglin–Waldspurger II.1.2: Arthur's weight `v_M(g)` is the value at
`0` of the `(G, M)`-family `v_P(λ, g) = e^{-λ(H_P(g))}`.

## The proof

1. **Positivity.** For adjacent chambers `S, S'` along the simple root `v`, the field
   `A.positive` gives `r ≥ 0` with `H_{S'}(g) - H_S(g) = r v`. With signs reversed this is
   `(-H)(S) - (-H)(S') = r v`, so `-H` is a positive `(G, M)`-orthogonal set
   (`IsPositiveOrthogonalSet R a (-H)`). The only step is that the inclusion
   `𝔞_M^G → 𝔞_M` is linear.

2. **The family.** For a positive orthogonal set `-H`, the exponential family of `H` is a
   `(G, M)`-family (`Langlands.Endoscopy.Weighted.isFamily_heightFamily`).

3. **The value at zero.** `A.roots` and `A.flat` say that `R` is a root set and `a` a Levi
   space of `R`. Under these hypotheses `Langlands.Endoscopy.Weighted.weightHull` (the proof
   of `WeightHullStatement`) identifies `twistedWeight R a H` with `projectedWeight`. That
   is the volume of the convex hull of the orthogonal projections to `𝔞_M^G` of the
   vectors `-H(S)`, `S` a chamber.

4. **Matching the two volumes.** `projectedWeight` gives `E` its Borel σ-algebra, and the
   statement's σ-algebra on `E` equals it (`BorelSpace.measurable_eq`), so the two Lebesgue
   measures on `𝔞_M^G` agree. Each `-H(S)` already lies in `𝔞_M^G`, where it is `-H_S(g)`,
   and the orthogonal projection fixes it
   (`Submodule.orthogonalProjectionOnto_mem_subspace_eq_self`). Hence the projected hull is
   the hull of the points `-H_S(g)`, and the two volumes are equal.
