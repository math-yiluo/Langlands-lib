# Summands of `L²([G'])` in the Hecke class of a summand

Module `Langlands.TraceFormula.DivisionHeckeClassBridge`.

## Setting

`E` is a number field, `A` a finite-dimensional `E`-algebra whose unit group scheme
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` is connected reductive, `T₀` a
finite set of finite places of `E`, `s p : E_p ⊗[E] A ≃ M_{r+1}(E_p)` matrix charts at the
finite places `p ∉ T₀` and `sInf : E_∞ ⊗[E] A ≃ M_{r+1}(E_∞)` an archimedean chart. For each
finite place `v` there are a compact open subgroup `U v` and a Haar measure `μp v` of
`G'(E_v)`, and `μinf` is a measure on `G'(E_∞)`. An irreducible summand `P` of the canonical
`L²([G'])` carries factorization data `D : SummandFactorization hG' U hU μp μinf P`: local
components `D.ρ p`, an archimedean component `D.σ`, and, when the `U p`-fixed vectors of
`D.ρ p` form a line, the Hecke character `D.heckeCharacter p` of the corner
`Hecke.HeckeAlgebra.Corner (μp p) (U p)`.

The definition `DivisionHeckeClass.IsInDivisionHeckeClass hG' P₀ T₀ s sInf P` is phrased in the
model of `GL_{r+1}`: the spherical Hecke algebra of `GL_{r+1}(E_p)` with its `p`-adic topology,
acting through `divisionL2LocalAction hG' p (s p hp)`, and the action
`divisionL2InfiniteAction hG' sInf` of `GL_{r+1}(E_∞)`. This module passes from the data on
`G'` to that model.

## Results

- `divisionL2InfiniteAction_eq_summandInfiniteAction`: the action
  `divisionL2InfiniteAction hG' sInf` equals
  `summandInfiniteAction hG' (divisionInfiniteChart E A (r + 1) sInf)`, the right regular
  representation restricted through the chart `divisionInfiniteChart`. The two sides are equal
  by definition.
- `isInDivisionHeckeClass_of_summandFactorization`: let `P` and `P₀` have factorization data
  `D` and `D₀`. Suppose that for every finite place `p ∉ T₀` the measure `μp p` is regular,
  `U p` is the preimage of `GL_{r+1}(O_p)` under the chart `s p` and has volume one, and the
  `U p`-fixed vectors of `D.ρ p` and of `D₀.ρ p` form lines with
  `D.heckeCharacter p = D₀.heckeCharacter p`. Suppose that
  `D.archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf)` and
  `D₀.archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf)` are unitarily equivalent.
  Then `IsInDivisionHeckeClass hG' P₀ T₀ s sInf P`.
- `finite_divisionHeckeFibre`: assume `DivisionAlgebraRelativeHeckeClassFinitenessStatement`.
  Let `A` be a central division algebra of dimension `(r + 1)²` over `E` such that at every
  `v ∈ T₀` the algebra `E_v ⊗[E] A` is a division algebra or is isomorphic to `M_{r+1}(E_v)`,
  and keep the hypotheses on `μp p` and `U p` for `p ∉ T₀`. Let `P : I → Submodule` be a family
  of irreducible subrepresentations of the right regular representation whose inclusions form a
  Hilbert sum, with factorization data `D i`, and let `i₀` be an index such that `P i₀` is
  infinite dimensional and the `U p`-fixed vectors of `(D i₀).ρ p` form a line for every
  `p ∉ T₀`. Then the set of indices `i` such that, for every `p ∉ T₀`, the `U p`-fixed vectors
  of `(D i).ρ p` form a line with `(D i).heckeCharacter p = (D i₀).heckeCharacter p`, and such
  that the archimedean transports of `D i` and `D i₀` are unitarily equivalent, is finite.

## Proof

For the Hecke condition at `p ∉ T₀`, the theorem
`hasSphericalHeckeCharacterOn_divisionL2LocalAction` of
`Langlands.TraceFormula.DivisionSphericalHeckeBridge` turns a character `χ` of the corner of
`U p` by which the corner acts on the nonzero `U p`-fixed smooth vectors of a subspace into the
character `divisionSphericalCharacter … χ` of the spherical Hecke algebra of `GL_{r+1}(E_p)`,
with `HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp))` for that subspace.
Its hypotheses for `P` and `χ = D.heckeCharacter p` are
`SummandFactorization.exists_fixed_smooth_vector` and
`SummandFactorization.cornerAction_smooth`; the same holds for `P₀`. Since the two corner
characters are equal, so are the two spherical characters, and this common character is the
one required by the definition.

For the archimedean condition, rewrite `divisionL2InfiniteAction` by the first result and apply
`SummandFactorization.exists_archimedean_isometry`
(`Langlands.TraceFormula.SummandArchimedeanClass`) to the chart `divisionInfiniteChart`.

For the finiteness, `DivisionAlgebraRelativeHeckeClassFinitenessStatement`, applied to
the reference subspace `P i₀` and the family `P`, says that the set of `i` with
`IsInDivisionHeckeClass hG' (P i₀) T₀ s sInf (P i)` is finite. The set of the theorem is
contained in it by the second result.

The module raises `maxHeartbeats`: the terms of the definition `IsInDivisionHeckeClass` and
those elaborated in this module agree only up to proof arguments inside the group scheme `G'`,
and the definitional comparison of the two forms is slow.
