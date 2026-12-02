# The two-place trace identity at the arithmetic local models

Module: `Langlands.TraceFormula.TwoPlaceAssembly`.

## Statements

* `twoPlaceLocalModelTraceIdentity_of_inputs hGT hsplit hfact hfin hgen harch htc :
  TwoPlaceLocalModelTraceIdentity`. It assumes:
  * the cuspidal trace comparison of a division algebra with `GL_n`
    (`DivisionAlgebraCuspidalProductTraceComparisonStatement`);
  * the spectral expansion and strong multiplicity one for the cuspidal `L²([GL_n])`
    (`GeneralLinearCuspidalTestSpectralExpansionStatement`);
  * the exact restricted tensor product trace factorization
    (`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`);
  * the finiteness of relative Hecke classes of division algebras
    (`DivisionAlgebraRelativeHeckeClassFinitenessStatement`);
  * the local genericity of cuspidal summands of `L²([GL_n])`
    (`GeneralLinearCanonicalCuspidalLocalGenericityStatement`);
  * the archimedean character separation and trace class statements.

  Under these assumptions, the two-place trace identity (`HasTwoPlaceTraceIdentity`) holds at
  every arithmetic local model `E_v`, `D ≃ E_v ⊗ A` of `TwoPlaceLocalModelTraceIdentity`.
* `divisionTwoPlaceIdentity_of_inputs hGT hsplit hfact hfin hgen htc :
  DivisionTwoPlaceIdentityStatement`: the two-place character identity, from the same statements.
  Here the archimedean character separation is supplied by the trace class statement
  (`archimedeanUnitaryCharacterSeparation_of_traceClass`), and the matching integral statement by
  `divisionMatchingIntegral`.

This is the global argument of Deligne–Kazhdan–Vignéras (*Représentations des algèbres centrales
simples p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984,
§B.1.a–e), for a division algebra `A` ramified at exactly two finite places `v`, `w`.

* Globalization gives a base summand of `L²([Aˣ])` with prescribed local components: `B` at `v`,
  the trivial representation at `w`, and a supercuspidal representation at an auxiliary place
  `u`.
* The trace comparison of `Aˣ` with `GL_n` for matching tests is restricted to the summands that
  have the Hecke characters and the archimedean component of the base summand. On the division
  side this leaves a finite family of summands containing the base summand: this is the
  finiteness of relative Hecke classes (DKV, §B.1.d–e). On the split side it leaves at most one
  summand, by strong multiplicity one (DKV, §B.1.c).
* The auxiliary cuspidal test at `u` then turns the comparison into the two-place trace identity
  at `v`, `w`. Its division side is the finite sum over this family, with the base summand among
  its terms.

## Proof of `twoPlaceLocalModelTraceIdentity_of_inputs`

Let `K`, `A`, `v`, `w`, `u`, `n = r + 1`, `D`, `t : K_v ⊗ A ≃ D` and `B` be as in
`TwoPlaceLocalModelTraceIdentity`.

1. *Global groups.* `A` is nontrivial (of dimension `(r + 1)² > 0`) and every nonzero element is
   a unit, so it is a simple ring and its unit group `G'` is connected reductive
   (`FiniteAlgebraUnits.isConnectedReductive`). Nontriviality (recorded as `0 ≠ 1`), the division ring
   and the simple ring structures enter only locally and are never instances of the context, so
   that the unit group scheme is formed from the ring structure, exactly as in the modules applied
   below. `GL_{r+1}` is connected reductive
   (`GeneralLinear.isConnectedReductiveStatement`). The canonical quotient of `G'` is compact
   (`divisionAlgebraUnitsCompactQuotient`).
2. *Local data.*
   * The second local model is `Δ₂ = K_w ⊗ A`, with its module topology. It is a division
     algebra (`IsDivisionAt` at `w`), central (`CentralSimple.isCentral_baseChange`), of dimension
     `(r + 1)²` (`Module.finrank_baseChange`); its unit group carries the Borel σ-algebra, as does
     that of `D`.
   * The Haar measures are `ν_j = haar` on `G'(K_{p_j})`,
     `μ_j = (splitLocalHaar p_j).map (splitLocalChart p_j)` and `μ'_j = ν_j.map (chart_j)`, with
     `t₁ = t`, `t₂ = id`.
3. *Trace comparison.* `hGT` gives the charts `s` off `v`, `w` and `sInf` at infinity, the
   subgroups `U'`, the constant `c > 0`, the box clause and the comparison clause.
4. *Topology and expansions.* The local groups are totally disconnected
   (`divisionPlace_topology`, `splitPlace_topology`). `hsplit` gives the cuspidal summands `P₂ j`
   of `L²([GL_{r+1}])`, irreducible, with the trace expansion and strong multiplicity one.
   `exists_compactQuotientSummandExpansion` gives the summands `P₁ i` of `L²([G'])`: a Hilbert sum
   of irreducible subspaces with the trace expansion.
5. *Factorization data.* `nonempty_summandFactorization` gives the factorization data `D₁ i` and
   `D₂ j`, for the subgroups `U' v`, `GL_n(O_v)`, the measures `divisionLocalHaar`,
   `splitLocalHaar`, the Haar measure `μinf₂` of `GL_n(K_∞)`, and its image `μinf₁` on `G'(K_∞)`.
6. *Base summand.* `exists_twoPlaceBaseSummand` gives the summand `i₀` with local components `B`
   at `v`, trivial at `w`, and an irreducible supercuspidal `πu` with scalar character `χu` at `u`.
   `P₁ i₀` is infinite dimensional.
7. *Places and fibres.* Let `T₀` be the exceptional set of `D₁ i₀` together with `v`, `w`, `u`.
   Then `i₀` has lines of fixed vectors off `T₀` (`SummandFactorization.spherical`). The division
   fibre is finite (`finite_twoPlaceDivisionFibre`), and the split fibre has at most one element
   (`subsingleton_twoPlaceSplitFibre`).
8. *Auxiliary test.* `exists_auxiliarySupercuspidalTest` gives a test `φ` at `u` with vanishing
   constant terms, trace `1` on `πu`, and trace `0` on the irreducible admissible representations
   with scalar character `χu` inequivalent to `πu`.
9. `twoPlaceTraceIdentity_of_global` concludes.

`divisionTwoPlaceIdentity_of_inputs` combines this with `divisionTwoPlaceIdentity_of_localModels`.
