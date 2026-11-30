# Restricted tensor product trace factorization with the exact Haar constant from its three local inputs: proof

Module `Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReduction`.

`groupSchemeL2ExactRestrictedTraceFactorizationReduction` proves
`GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement`: assuming
`Langlands.FinitePlaceFactorOccurrenceStatement`, `Langlands.InfiniteFactorOccurrenceStatement`
and `Langlands.Hecke.IntegralFamilyCornerCommutativityStatement` (in the universes `0`), every
irreducible summand `P` of the canonical `L²([G])` has the properties of
`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`: the ten clauses of
`GroupSchemeL2RestrictedTraceFactorizationStatement`, and in addition `μp p (U p) = 1` for every
`p ∉ Ebad` and the volume identity
`Measure.haar {y | y_∞ ∈ W ∧ ∀ p, y_p ∈ U p} = c · μinf W · ∏_{p ∈ Ebad} μp p (U p)` for the
constant `c` of the trace formula. The supporting results are in the modules
`Langlands.TraceFormula.L2Factorization.*`, each with its own page.
`GroupSchemeL2RestrictedTraceFactorizationReduction` derives the statement without the two
additional clauses from this theorem.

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
5. The constant, its volume identity and the trace factorization (clause 10):
   `exists_trace_restrictedTest_box` (with `E₀ ⊆ Ebad`, `x₀`,
   `hisoinf = isotypic_infinite_subspace`, `hisoq = finite_factor_isotypic`, `hocc` from
   `exists_occurrence_of_factor` and the finite-place occurrence statement, and `hHecke` from
   `summand_integral_eq_smul` and `integratedAction_eq_cornerCharacter_smul` at the places
   outside `Ebad`) gives a real `κ > 0` with the box identity
   `Measure.haar {g | g_∞ ∈ C, g_v ∈ U v for all v} = μinf C · ∏_{p ∈ Ebad} μp p (U p) · κ`
   for every set `C ⊆ G(F_∞)`, and such that for every finite `S ⊇ Ebad`, every
   `μinf`-integrable `finf` and all Schwartz–Bruhat `fs` with `f` integrable for the Haar
   measure and the compression `RPf` of `R(f)` to `P` trace class,
   `operatorTrace RPf = κ · operatorTrace (P_{Winf} X_∞ ι_{Winf}) · ∏_{p ∈ S} Θ_{ρ p}(fs p)`,
   with the Library's chosen-basis `operatorTrace`. The constant of the statement is `c = κ`.
   - `μp p (U p) = 1` for `p ∉ Ebad` holds because `Ebad` contains every place where
     `μp p (U p) ≠ 1` (step 3).
   - The volume identity for `W` is the box identity for `C = W`, with the factors reordered.
     The proof does not use the hypotheses that `W` is measurable with `0 < μinf W < ∞`.
   - The trace formula has exactly the premises of clause 10 (integrability of `finf` for
     `μinf`, integrability of `f`, trace class of `RPf`) together with the trace-class premise
     on `σf`, which the proof does not need; under it, `operatorTrace σf` is the ordinary trace
     of `σf`. `IsotypicTrace.compression_integratedIsometricAction` identifies the compression
     of `X_∞` to `Winf` with `σf`.

   The constant `κ` is that of the Library's `RestrictedTensor.exists_tailSplit` for `Ebad`
   (through `RestrictedTensor.exists_uniformTailSplit_box` and `exists_restrictedTest_split_box`):
   the volume of `∏_v U v` for `Measure.haar` relative to `μinf` and the `μp`.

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
(the `K`-finite vectors), Theorem 6.6.3 (the smooth vectors) and Theorem 5.7.1.

The volume identity compares `Measure.haar` with product measures as in Getz–Hahn. In §3.6,
(3.11) (printed p. 89), a Haar measure on the full adelic group `G(𝔸_F)`, archimedean factors
included, is the product `∏_v d_r g_v` of local Haar measures with `K_v` of volume one at every
place `v` outside a finite set `S` containing the infinite places. In §5.6, (5.12)–(5.14)
(printed pp. 150–151), the right Haar measure on the finite-adelic group `G(𝔸_F^∞)` is the
restricted product of local right Haar measures at the finite places, normalized so that the
product of the volumes of the `K_v` is finite; volume one at almost all `v` is one such
normalization.
The Lean statement fixes `Measure.haar` on `G(𝔸_F)` and arbitrary Haar measures `μinf` and `μp`;
the box identity of step 5,
`Measure.haar {g | g_∞ ∈ C, g_v ∈ U v for all v} = μinf C · ∏_{p ∈ Ebad} μp p (U p) · κ`,
together with `μp p (U p) = 1` for `p ∉ Ebad`, is the identity that `κ` times the product of
`μinf` and the `μp` would give on these boxes, a product normalized as in (3.11) with `U v` in
place of `K_v` and `S` consisting of the infinite places and `Ebad`. As the `U p` are compact
and open, `0 < μp p (U p) < ∞`, so the box identity for one `C` with `0 < μinf C < ∞`
determines `κ` from the measures. The Lean proof does not construct such product measures, and it does not use
Flath's factorization or Hilbert tensor products: traces are factored one place at a time
through multiplicity spaces
(`Langlands.TraceFormula.L2Factorization.MultiplicitySpace`), on the vectors fixed by a compact
tail (`Langlands.TraceFormula.L2Factorization.Spherical`).
