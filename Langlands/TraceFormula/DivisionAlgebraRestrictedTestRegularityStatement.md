# Regularity of restricted product tests on the units of a finite-dimensional algebra (statement)

The module defines the proposition
`Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularityStatement`. The proposition is
not proved in this module.

## Notation from the Library

- `E` is a number field and `A` a finite-dimensional `E`-algebra (`[Ring A] [Algebra E A]
  [FiniteDimensional E A]`); no centrality, simplicity or division hypothesis is made. `Gₐ` is
  a local notation for the group scheme of units
  `FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`.
- `AdelicGroupPoints E Gₐ` is `Gₐ(𝔸_E)`, `PlaceGroupPoints E Gₐ i` is the group of points over
  the completion at a place `i` (`.inr p` for a finite place `p`), and
  `InfiniteAdelicGroupPoints E Gₐ` is `Gₐ(E_∞)` for `E_∞ = InfiniteAdeleRing E`.
  `AdelicGroupPoints.atPlace E Gₐ (.inr p)` is the projection `x ↦ x_p`.
- `finiteAlgebraInfiniteUnitEquiv E A : Gₐ(E_∞) ≃* (E_∞ ⊗[E] A)ˣ` is the identification of the
  archimedean points with the units of `E_∞ ⊗ A`.
- `ArchimedeanGL.SmoothCompactKernel E n` is the type of smooth compactly supported functions
  on `GL_n(E_∞)`; for such a kernel `fInf`, `fInf.1.1` is the underlying function.
- `IsUniformlyIntegral E Gₐ U'` says that for every regular function on `Gₐ`, at almost every
  finite place `p` its values on `U' (.inr p)` are integral.
- `IsAdelicInfiniteFactorization E Gₐ S φInf φ U f'` says that
  `f'(x) = φInf(x_∞) ∏_{p ∈ S} φ p (x_p)` if `x_p ∈ U p` for every finite place `p ∉ S`, and
  `f'(x) = 0` otherwise.
- `IsAdelicTestFunction E Gₐ f'` says that `f'` is continuous, that all its slices
  `a ↦ f'(a, b)` on `Gₐ(E_∞)` are plot-smooth, that `f'` is invariant under right and under left
  translation by an open subgroup of the finite adelic points, and that `f'` has compact
  support.

## The statement

Let `n : ℕ` and let
`sInf : E_∞ ⊗[E] A ≃ₐ[E_∞] Matrix (Fin n) (Fin n) E_∞` be an isomorphism of `E_∞`-algebras.
Let `U'` be a family of subgroups of the local points `Gₐ(E_i)`, indexed by all places `i`,
such that

1. `IsUniformlyIntegral E Gₐ U'`;
2. for every `x : Gₐ(𝔸_E)`, the component `x_p` lies in `U' (.inr p)` for all but finitely many
   finite places `p`;
3. for every finite place `p`, the subgroup `U' (.inr p)` is open and compact in `Gₐ(E_p)`.

Let `S` be a finite set of finite places, `fInf : ArchimedeanGL.SmoothCompactKernel E n`, and
let `φ' p : Gₐ(E_p) → ℂ` be functions, one for every finite place `p`, such that for `p ∈ S`
the function `φ' p` is locally constant with compact support. (The functions `φ' p` for
`p ∉ S` do not enter.) Let `f' : Gₐ(𝔸_E) → ℂ` satisfy

`IsAdelicInfiniteFactorization E Gₐ S (x ↦ fInf (sInf (x))) φ' (p ↦ U' (.inr p)) f'`,

where `sInf (x)` abbreviates
`Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)`. Then
`IsAdelicTestFunction E Gₐ f'`.

## Origin

For a group `G` over a number field, with compact open subgroups `K_v = G(O_v)` of `G(F_v)` and
Haar measures giving `K_v` volume one for almost all `v`, the space `C_c^∞(G(𝔸_F^∞))` of locally
constant compactly supported functions on the finite adelic points is the restricted tensor
product of the spaces `C_c^∞(G(F_v))` with respect to the idempotents
`e_{K_v} = 1_{K_v} / vol(K_v)`: Getz–Hahn, *An Introduction to Automorphic Representations*,
§5.6, isomorphism (5.13) with the idempotents (5.14) (printed p. 151; the normalization of the
measures is on printed p. 150). At the places where `K_v` has volume one the idempotent
`e_{K_v}` is the characteristic function `1_{K_v}`; these are the reference functions used
here, since the statement concerns the functions themselves and no Haar measure enters it.
A product of such a function with a smooth compactly supported function on
`G(F_∞)` is a smooth compactly supported function on `G(𝔸_F)`, the class of test functions of
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, §3.1, Example (printed p. 192), which
`IsAdelicTestFunction` formalizes. The statement is this fact for the unit group of `A`, with
the archimedean factor given in a matrix chart and with the integral structure given by a
family `U'` satisfying conditions 1–3 instead of the points of an integral model: conditions 1
and 2 force `U' (.inr p)` to be, for almost all `p`, the group of points whose coordinates and
whose inverse's coordinates in the basis `Module.finBasis E A` are integral. It is the
regularity of the division-algebra test function in the comparison of trace formulas of
`DivisionAlgebraProductTraceComparisonStatement`, where `U'`, `sInf` and the local functions
arise from charts of the algebra.
