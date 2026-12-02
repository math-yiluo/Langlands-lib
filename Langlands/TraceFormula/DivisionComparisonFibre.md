# Finiteness of the division fibres of a comparison at Hecke tests

Module `Langlands.TraceFormula.DivisionComparisonFibre`.

## Setting

The setting of `Langlands.TraceFormula.DivisionHeckeClassBridge`: `E` is a number field, `A` a
finite-dimensional `E`-algebra with unit group scheme
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `T₀` a finite set of finite places
of `E`, matrix charts `s p` of `E_p ⊗[E] A` at the finite places `p ∉ T₀` and `sInf` of
`E_∞ ⊗[E] A`, compact open subgroups `U v` and Haar measures `μp v` of `G'(E_v)`, and a family
`P : I → Submodule` of summands of the canonical `L²([G'])` with factorization data
`D i : SummandFactorization hG' U hU μp μinf (P i)`.

In addition, `G₂` is a second affine group scheme over `E` with compact open subgroups `U₂ v`
and Haar measures `μp₂ v` of `G₂(E_v)`. At each finite place `x ∉ T₀` there is an isomorphism
of topological groups `e x : G'(E_x) ≃ G₂(E_x)` that carries `μp x` to `μp₂ x` and `U x` onto
`U₂ x`. Pulling back along `e x` gives the algebra isomorphism
`Hecke.HeckeAlgebra.Corner.pullback (e x) …` from the corner of `U₂ x` onto the corner of
`U x` (`Langlands.Representation.Hecke.CornerTransport`). In the comparison of
`exists_hasSum_heckeArchimedeanFibre` (`Langlands.TraceFormula.HeckeTestComparison`), the
Hecke characters of the summands of `L²([G'])` enter through these pullbacks.

## Result

`finite_divisionComparisonFibre`: assume `DivisionAlgebraRelativeHeckeClassFinitenessStatement`,
and assume the hypotheses of `finite_divisionHeckeFibre`:

- `A` is a central division algebra of dimension `(r + 1)²` over `E`;
- at every `v ∈ T₀` the algebra `E_v ⊗[E] A` is a division algebra or is isomorphic to
  `M_{r+1}(E_v)`;
- for every `p ∉ T₀`, the measure `μp p` is regular and `U p` is the preimage of
  `GL_{r+1}(O_p)` under the chart `s p`, with volume one;
- the summands `P i` are irreducible and their inclusions form a Hilbert sum.

Let `i₀` be an index such that the `U p`-fixed vectors of `(D i₀).ρ p` form a line for every
`p ∉ T₀`, and suppose `P i₀` is infinite dimensional. Consider the indices `i` such that:

- the `U p`-fixed vectors of `(D i).ρ p` form a line for every `p ∉ T₀`;
- for every `x ∉ T₀`, the characters `(D i).heckeCharacter x` and `(D i₀).heckeCharacter x`
  agree after composition with the pullback along `e x`;
- the archimedean transports of `D i` and `D i₀` through `divisionInfiniteChart E A (r + 1) sInf`
  are unitarily equivalent.

These indices form a finite type. Its elements are pairs: an index with lines of fixed vectors
off `T₀`, together with the two agreement conditions. This is the shape of the division fibre in
`exists_hasSum_heckeArchimedeanFibre`.

## Proof

The pullback along `e x` is a surjective algebra homomorphism
(`Hecke.HeckeAlgebra.Corner.pullback_surjective`). Equal composites with it therefore give equal
characters (`AlgHom.cancel_right`), that is,
`(D i).heckeCharacter p = (D i₀).heckeCharacter p` for every `p ∉ T₀`. Hence the map `i ↦ i.1.1`
sends the fibre into the set of `finite_divisionHeckeFibre`, which is finite. The map is injective, because both conditions of the fibre are propositions.
