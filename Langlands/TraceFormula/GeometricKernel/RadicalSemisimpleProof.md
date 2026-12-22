# Proof of quasi-semisimple conjugacy along the rational unipotent radical

Module `Langlands.TraceFormula.GeometricKernel.RadicalSemisimpleProof`.

The theorem `radicalSemisimpleConjugacy` proves the statement
`Langlands.TraceFormula.GeometricKernel.RadicalSemisimpleConjugacyStatement` (module
`Langlands.TraceFormula.GeometricKernel.RadicalSemisimple`). Assume `JordanStatement`, and let
`G` be a connected reductive group over a number field `F` with an automorphism `θ` and a based
action `b`. Let `P_J = M_J N_J` be the standard parabolic for the Levi roots
`J = roots b.perm I` of an index `I`. Take `d ∈ P_J(F)` and `n ∈ N_J(F)`, let `s` be a
quasi-semisimple part of `d` and `t` one of `d * n`. Then `t = r⁻¹ * s * θ(r)` for some
`r ∈ N_J(F)`.

## Proof

The proof combines two results.

- `semisimpleConjugacy_of_levi` (module `Langlands.TraceFormula.GeometricKernel.ParabolicLeviReduction`)
  reduces the statement for `d ∈ P_J(F)` to the case `d ∈ M_J(F)`. It needs the existence of
  quasi-semisimple parts, which is the existence half of the first clause of `JordanStatement`
  (`((hJordan F G hG θ).1 d).exists`), and the inclusion `J ⊆ Δ` of the Levi roots in the simple
  relative roots (`roots_subset`).
- `leviSemisimpleConjugacy` (module `Langlands.TraceFormula.GeometricKernel.LeviSemisimple`) is
  that Levi case, proved from the uniqueness of quasi-semisimple parts in `JordanStatement`.

The hypotheses `FixesPair i ν θ` and `b.Transports` of the statement are not used.

## Supporting modules

The proof uses the following modules, besides the Library:

- `Langlands.TraceFormula.GeometricKernel.SemisimplePartTransport`: quasi-semisimple parts under
  twisted conjugation and under automorphisms commuting with `θ`.
- `Langlands.TraceFormula.GeometricKernel.UnipotentLimit`: a rational point whose orbit under a
  cocharacter has a unipotent limit is unipotent. In particular the product of a unipotent
  point of the centralizer and a point of the unipotent subgroup is unipotent.
- `Langlands.TraceFormula.TwistedParabolic.StableCocharacter`: a cocharacter whose dynamic
  subgroups are `P_J`, `M_J` and `N_J` and whose values `θ` moves only by central factors.
- `Langlands.GroupScheme.Dynamic.RationalFiltrationSeries`: the rational filtration of the
  unipotent subgroup of a cocharacter as a central series with coordinate layers.
- `Langlands.TraceFormula.GeometricKernel.ParabolicLeviReduction` and
  `Langlands.TraceFormula.GeometricKernel.LeviSemisimple`, described above.
