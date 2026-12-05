# The traces of `GL_n` and of a division algebra at Hecke tests with a cuspidal factor at a division place

The module `Langlands.TraceFormula.RangeCuspidalHeckeTestTraces` proves
`rangeCuspidalHeckeTestComparison`, the version of `cuspidalHeckeTestComparison`
(module `Langlands.TraceFormula.CuspidalHeckeTestTraces`) for the comparison clause of
`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`.

## Setting

`E` is a number field, `A` a finite-dimensional `E`-algebra with unit group scheme `G'`,
`G = GL_n`, `p₁ ≠ p₂` finite places with local algebras `Δ_j` and charts
`t_j : E_{p_j} ⊗ A ≃ Δ_j`, and `s p` (`p ≠ p₁, p₂`), `sInf` matrix charts at the other places.
The hypothesis `hGT` is the comparison clause of
`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement` for these charts, a family `U'`
of subgroups and a constant `c`: for restricted tensor products whose factor at `p₁` has
vanishing constant terms and matches `f'₁`, whose factor at `p₂` is elliptically supported and
matches the regularly supported `f'₂`, the canonical integrated operators are of trace class,
`tr R'(f') = c · tr R(f)`, and `R(f)` has cuspidal range.

## Statement

For a finite set `T₀ ∋ p₁, p₂`, test functions `floc₀ p` at the places of `T₀` (vanishing
constant terms at `p₁`, elliptic support at `p₂`, matching `f'₁`, `f'₂`), the families `fs₂` and
`fs₁` they define on `G` and `G'`, isomorphisms `e x : G'(E_x) ≃ G(E_x)` off `T₀` given by the
charts and preserving Haar measures and integral subgroups, and families `P₂ j`, `P₁ i` of closed
subspaces over which the traces expand (hypotheses `hexp₂`, `hexp₁`): for every archimedean test,
every finite set `T` of places off `T₀` and all Hecke elements `h x`, the Hecke tests
`heckeAdelicTest` on `G'` and `G` built from `e^* h` and `h` are integrable, their compressions
to the summands are of trace class with traces summing to the full traces, and the full traces
satisfy `tr R'(f₁) = c · tr R(f₂)`.

## Proof

The proof is that of `cuspidalHeckeTestComparison`, with two changes. The comparison clause is
applied with the vanishing constant terms at `p₁` and the elliptic and regular supports at `p₂`
in place of the elliptic supports at both places and the cuspidal test at an auxiliary place.
The expansion `hexp₂` is applied at the place `p₁`, where the translates of the test have
vanishing constant terms.
