# Restricted tensor product trace factorization from its three local inputs: proof

Module `Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationReduction`.

`groupSchemeL2RestrictedTraceFactorizationReduction` proves
`GroupSchemeL2RestrictedTraceFactorizationReductionStatement`: assuming
`Langlands.FinitePlaceFactorOccurrenceStatement`, `Langlands.InfiniteFactorOccurrenceStatement`
and `Langlands.Hecke.IntegralFamilyCornerCommutativityStatement` (in the universes `0`), every
irreducible summand `P` of the canonical `L²([G])` has the ten properties of
`GroupSchemeL2RestrictedTraceFactorizationStatement`. The supporting results are in the modules
`Langlands.TraceFormula.L2Factorization.*`, each with its own page.

## Helper results in this module

* `isotypic_infinite_subspace`: the archimedean isotypy hypothesis of the trace induction: every
  closed nonzero `E ≤ P` irreducible under `G(F_∞)` carries an action unitarily equivalent to the
  action on `Winf` (`infinite_factor_isotypic` with `σ'` the restricted action and `J` the
  inclusion).

## The proof

1. Finite places: `exists_finite_factor` (from the finite-place occurrence statement) chooses at
   every finite place `p` an irreducible admissible `ρ p` with a nonzero equivariant `j p : V p → P`
   (clause 1). The composite with the inclusion of `P` is the realization (clause 2), and
   `finite_factor_isotypic` gives isotypy (clause 3).
2. Archimedean places: `exists_infinite_factor` (from the archimedean occurrence statement) gives
   `Winf ≤ P`; `H = Winf`, `σ` the restricted action of `G(F_∞)`, with norm preservation and
   measurable orbits. Joint continuity (clause 4) is the Library's
   `RestrictedTensor.continuous_unitaryAction`,
   irreducibility (clause 5) is the Library's `IsotypicTrace.restrictAction_irreducible` together
   with `Winf ≠ ⊥`, the realization
   (clause 6) is the inclusion of `Winf`, and isotypy (clause 7) is `infinite_factor_isotypic`
   (inner products are preserved by norm-preserving linear maps).
3. Exceptional places: `exists_unramified_vector` gives a finite set `E₀` and a nonzero `x₀ ∈ P`
   fixed by `RestrictedTensor.compactTail U E₀`, that is, `x₀ ∈ tailFixed U E₀`. `Ebad` is the
   union of `E₀`, the finite set where `μp v (U v) ≠ 1`, and the finite set where the Hecke corner of `U v` is not commutative (from
   the corner commutativity statement). For `p ∉ Ebad`, `x₀` is a nonzero `U p`-fixed smooth
   vector of `R_p` in `P` (`smoothPartFixedVectorsEquiv`), and `finrank_fixedVectors_eq_one` gives
   the line (clause 8).
4. Hecke characters (clause 9): if the `U p`-fixed vectors of `ρ p` form a line, `χ` is
   `cornerCharacter`, with `cornerAction_smoothPart_eq`, `norm_cornerCharacter_le`,
   `cornerCharacter_star` and `cornerAction_eq_cornerCharacter_smul`.
5. Trace factorization (clause 10): `exists_trace_restrictedTest` (with `E₀ ⊆ Ebad`, `x₀`,
   `hisoinf = isotypic_infinite_subspace`, `hisoq = finite_factor_isotypic`, `hocc` from
   `exists_occurrence_of_factor` and the finite-place occurrence statement, and `hHecke` from
   `summand_integral_eq_smul` and `integratedAction_eq_cornerCharacter_smul` at the places
   outside `Ebad`) gives a real `κ > 0` such that for every finite `S ⊇ Ebad`, every
   `μinf`-integrable `finf` and all Schwartz–Bruhat `fs` with `f` integrable for the Haar
   measure and the compression `RPf` of `R(f)` to `P` trace class,
   `operatorTrace RPf = κ · operatorTrace (P_{Winf} X_∞ ι_{Winf}) · ∏_{p ∈ S} Θ_{ρ p}(fs p)`,
   with the Library's chosen-basis `operatorTrace`. Clause 10 has exactly these premises
   (integrability of `finf` for `μinf`, integrability of `f`, trace class of `RPf`) together
   with the trace-class premise on `σf`, which the proof does not need; under it,
   `operatorTrace σf` is the ordinary trace of `σf`. The constant of the
   clause is `c = κ`; it is the constant of the Library's
   `RestrictedTensor.exists_uniformTailSplit` for the Haar measure `Measure.haar` on `G(𝔸_F)`
   and the Haar measures `μinf`, `μp`, which the operator identity determines as the volume of
   `∏_v U v` relative to `μinf` and the `μp` (see the page of
   `Langlands.TraceFormula.L2Factorization.TraceTransfer`).
   `IsotypicTrace.compression_integratedIsometricAction` identifies the compression of `X_∞` to
   `Winf` with `σf`.

The statement is the trace form of the restricted tensor product theorem (D. Flath,
*Decomposition of representations into tensor products*, Corvallis 1979, Part I, §4,
Theorem 4, printed p. 182). By Theorem 4(1), a continuous irreducible unitary representation
`π` of `G(𝔸_F)` is a Hilbert restricted tensor product `⊗̂ π_v` of continuous irreducible
unitary representations of the `G(F_v)`, almost all unramified. By Theorem 4(3), with `K` the
product of maximal compact subgroups `K_v` of the `G(F_v)` at the archimedean places `v` and of
the `K_v` at the finite places, the `K`-finite vectors of `π` form an admissible irreducible
`G(𝔸_F)`-module (a `(𝔤_∞, K_∞)`-module with a commuting smooth action of `G(𝔸_F^∞)` and
finite-dimensional `K`-isotypic components, §3, printed p. 182); its factorization by §3, Theorem 3 (printed pp. 181–182) has as factors the
`K_v`-finite vectors of the `π_v`, admissible `(𝔤_v, K_v)`-modules at the archimedean places.
Getz–Hahn state the corresponding results as Theorem 6.6.1 (`π ≅ π_∞ ⊗̂ π^∞`), Theorem 6.6.2
(the `K`-finite vectors), Theorem 6.6.3 (the smooth vectors) and Theorem 5.7.1; the restricted
product Haar measure is normalized as in Getz–Hahn, §§2.4 and 5.6. The proof does not use that factorization or Hilbert tensor products:
traces are factored one place at a time through multiplicity spaces
(`Langlands.TraceFormula.L2Factorization.MultiplicitySpace`), on the vectors fixed by a compact
tail (`Langlands.TraceFormula.L2Factorization.Spherical`).
