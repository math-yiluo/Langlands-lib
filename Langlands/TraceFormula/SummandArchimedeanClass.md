# Summands of `L²([G])` with the same archimedean component

Module `Langlands.TraceFormula.SummandArchimedeanClass`.

## Setting

`F` is a number field, `G` a connected reductive group over `F`, and
`einf : G(F ⊗ ℝ) ≃ₜ* GL_n(F ⊗ ℝ)` an isomorphism of topological groups from
`InfiniteAdelicGroupPoints F G` to `InfiniteAdelicGL F n`. Let `P` and `P₀` be irreducible
summands of the canonical `L²([G])` with factorization data `D` and `D₀`
(`SummandFactorization`). The archimedean component `D.σ` is a norm-preserving, continuous,
topologically irreducible representation of `G(F ⊗ ℝ)` on a Hilbert space `D.H`, with a linear
isometry `D.H → L²([G])` into `P` that intertwines `D.σ` with the right regular representation
restricted to the archimedean points (field `embedding_σ`); `D.archimedeanTransport einf` is
the representation `g ↦ D.σ (einf⁻¹ g)` of `GL_n(F ⊗ ℝ)`.

## Results

- `summandInfiniteAction hG einf`: the right regular representation
  `RestrictionSplitCentre.canonicalL2RightAction` of `G(𝔸_F)` on `L²([G])`, restricted to
  `GL_n(F ⊗ ℝ)` through `einf⁻¹` and the inclusion `AdelicGroupPoints.ofInfinite` of the
  archimedean points.
- `SummandFactorization.exists_archimedean_isometry`: if `D.archimedeanTransport einf` and
  `D₀.archimedeanTransport einf` are unitarily equivalent
  (`ArchimedeanUnitary.UnitarilyEquivalent`), then there is a subspace `W ≤ P₀` which is an
  irreducible subrepresentation of `summandInfiniteAction hG einf`
  (`Analysis.IsIrreducibleSubrepresentation`: closed, nonzero, invariant, with no closed
  invariant subspace other than `0` and `W`), and a linear isometry `f : W → L²([G])` with
  values in `P` such that `f(R(g) x) = R(g) f(x)` for `g ∈ GL_n(F ⊗ ℝ)` and `x ∈ W`, where
  `R = summandInfiniteAction hG einf`.

This is the archimedean condition in the Hecke class of a subspace
(`DivisionHeckeClass.IsInDivisionHeckeClass`), stated for a general group and chart.

## Proof

Let `j₀ : D₀.H → L²([G])` and `j : D.H → L²([G])` be the isometries of `embedding_σ` and
`Eq : D.H ≃ D₀.H` the unitary equivalence. Take `W` to be the range of `j₀`. It lies in `P₀`,
is closed as the range of an isometry from a complete space, is nonzero because `D₀.H` is
nonzero and `j₀` is injective, and is invariant because `R(g) j₀(a) = j₀(D₀.σ(einf⁻¹ g) a)`.
If `W' ≤ W` is closed and invariant, its preimage under `j₀` is a closed subspace of `D₀.H`
invariant under `D₀.σ`, hence `0` or `D₀.H` by topological irreducibility, so `W'` is `0` or
`W`.

The isometry is `f = j ∘ Eq⁻¹ ∘ j₀⁻¹`, where `j₀⁻¹ : W → D₀.H` is the inverse of the isometry
of `D₀.H` onto its range (`LinearIsometry.equivRange`). For `x = j₀(a)`, the vector `R(g) x` is
`j₀(D₀.σ(einf⁻¹ g) a)`, the equivalence gives
`Eq⁻¹(D₀.σ(einf⁻¹ g) a) = D.σ(einf⁻¹ g)(Eq⁻¹ a)`, and `j` intertwines `D.σ` with `R`.
