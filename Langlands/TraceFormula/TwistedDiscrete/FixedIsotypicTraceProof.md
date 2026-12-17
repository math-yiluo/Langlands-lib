# Proof of the trace on a fixed isotypic part

Module `Langlands.TraceFormula.TwistedDiscrete.FixedIsotypicTraceProof`, namespace
`Langlands.TraceFormula.TwistedDiscrete`.

`fixedIsotypicTrace` proves `FixedIsotypicTraceStatement` (module
`Langlands.TraceFormula.TwistedDiscrete.TraceStatement`, whose
[page](TraceStatement.md) describes its data and hypotheses) at its full universes, with no
added hypothesis.

## Statement

- `fixedIsotypicTrace : FixedIsotypicTraceStatement.{uG, uH}`.

  For a norm-preserving representation `ρ` of `G` on a complex Hilbert space `H`, a twist `U`
  with `TwistCovariant ρ θ ω U`, an operator `X` with `IsInBicommutant ρ X`, a
  `PointedIrreducible ρ` named `P` and a twisted self-intertwiner `A` of `P.space`, if the
  compression `(X U)_E` of `X ∘L U` to the isotypic part `E = isotypicPart ρ hρ P.space` is
  trace class, then `X_W ∘L A` is trace class (`X_W = summandCompression P.space X`), the
  operator `B_A = twistedMultiplicityOperator hρ hU P A hA` on the multiplicity space is trace
  class when `X_W ∘L A ≠ 0`, and

  ```
  operatorTrace (summandCompression (isotypicPart ρ hρ P.space)
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) =
    operatorTrace (summandCompression P.space X ∘L
        A.toContinuousLinearEquiv.toContinuousLinearMap) *
      operatorTrace (twistedMultiplicityOperator hρ hU P A hA)
  ```

## Proof

Notation: `W = P.space` with unit vector `w₀ = P.point`; the intertwiners are the bounded
intertwiners `T : W →L[ℂ] H` (`L2Factorization.intertwiners` with target `⊤`); `M` is the
multiplicity space `multiplicity hρ P`, and `T_m` is the intertwiner with value `m` at `w₀`
(`L2Factorization.lift`). By `inner_intertwiners` (module
`Langlands.TraceFormula.L2Factorization.MultiplicitySpace`, Schur's lemma for the irreducible
`W`), `⟪S w', T w⟫ = ⟪S w₀, T w₀⟫ ⟪w', w⟫` for intertwiners `S`, `T`.

1. **The values of the intertwiners lie in `E` and span a dense subspace of it.**
   [`norm_intertwiner_apply`](IntertwinerNorm.md) gives `‖T w‖ = ‖T w₀‖ ‖w‖`.
   If `T ≠ 0`, then `r⁻¹ T` with `r = ‖T w₀‖` is an isometric intertwiner.
   Its range `Q` is closed and invariant, and `Q` is
   irreducible (a closed invariant subspace of `Q` pulls back to one of `W`). The isometry
   onto `Q` is a unitary equivalence with `W`, so `Q` belongs to `equivalentIrreducibles`, and
   `intertwiner_apply_mem_isotypicPart` follows. Conversely, every irreducible subspace
   unitarily equivalent to `W` is the image of an intertwiner (the equivalence followed by the
   inclusion), so `E` lies in the closed span of the values
   (`isotypicPart_le_closure_span_values`); `closure_span_values_eq_isotypicPart` records the
   equality.

2. **`X` and `X U` on the values of intertwiners.** The operator `T ∘ P_W`, with `P_W` the
   orthogonal projection onto `W`, commutes with every `ρ g` (`starProjection_map_comm`, module
   `Langlands.Representation.Unitary.DiscretePartHilbertSum`), so an operator in the
   bicommutant satisfies `X (T w) = T (X_W w)` (`bicommutant_apply_intertwiner`). Writing
   `U T w = (U ∘ T ∘ A⁻¹)(A w)`, where `U ∘ T ∘ A⁻¹` is again an intertwiner
   (`twistComposition_mem`, module `Langlands.TraceFormula.TwistedDiscrete.Basic`), and
   applying Schur's lemma gives `inner_intertwiner_bicommutant_twist`:

   ```
   ⟪S w', X U T w⟫ = ⟪S w₀, U T A⁻¹ w₀⟫ · ⟪w', X_W A w⟫.
   ```

3. **The first factor is trace class.** Let `ι_W : W → E` be the inclusion and
   `S = U ∘ ι_W ∘ A⁻¹`, both corestricted to `E` by step 1 (`intertwinerToIsotypic`). Since
   `⟪S w₀, U A⁻¹ w₀⟫ = ‖w₀‖² = 1`, step 2 gives `S† (X U)_E ι_W = X_W ∘ A`, which is trace class
   because the trace class operators form an operator ideal (`traceClassIdeal`, module
   `Langlands.Analysis.TraceClassIdealProof`)
   (`isTraceClass_compression_comp_selfIntertwiner`).

4. **The multiplicity factor is trace class when `X_W ∘ A ≠ 0`.** For `c ∈ W` let
   `V_c : M → E`, `m ↦ T_m c` (`multiplicityEval`). Choose `a` with `b = X_W A a ≠ 0`. By step
   2, with `B_A m = U T_m A⁻¹ w₀` (`twistedMultiplicityOperator_apply`) and `T_{m'} w₀ = m'`
   (`lift_apply_w₀`), so that `⟪m', B_A m⟫ = ⟪T_{m'} w₀, U T_m A⁻¹ w₀⟫`, one gets
   `V_b† (X U)_E V_a = ⟪b, b⟫ · B_A`; dividing by `⟪b, b⟫ ≠ 0` shows that `B_A` is trace class
   (`isTraceClass_twistedMultiplicityOperator`).

5. **The trace.** For Hilbert bases `h` of `W` and `e` of `M`, the vectors `T_{e_k} h_i`
   (`isotypicProdVec`) are orthonormal (`orthonormal_isotypicProdVec`, from Schur's lemma) and
   their span has zero orthogonal complement in `E` (`orthogonal_span_isotypicProdVec`: a vector
   of `E` orthogonal to them is orthogonal to all values of intertwiners by
   `inner_eq_zero_of_basis`, hence zero by the density of step 1 and
   `eq_zero_of_mem_closure_span`). So they form a Hilbert basis of `E`
   (`HilbertBasis.mkOfOrthogonalEqBot`). `L2Factorization.prodBasis` (module
   `Langlands.TraceFormula.L2Factorization.MultiplicitySpace`) builds the same kind of basis
   from further data, an operator family `ℬ` with the hypotheses `hℬα`, `hℬE`, `hirr` and
   `hWE`; here the density of step 1 takes their place. By step 2 the diagonal coefficients of
   `(X U)_E` in this basis are

   ```
   ⟪T_{e_k} h_i, (X U)_E T_{e_k} h_i⟫ = ⟪h_i, X_W A h_i⟫ · ⟪e_k, B_A e_k⟫.
   ```

   The trace of `(X U)_E` is the sum of these over `(i, k)` (`operatorTraceBasis`, module
   `Langlands.Analysis.OperatorTraceProof`). If `X_W ∘ A = 0`, every term is `0` and the right
   side is `operatorTrace 0 · tr(B_A) = 0` (`operatorTrace_zero`), whether or not `B_A` is trace
   class. Otherwise both factors are trace class by steps 3 and 4, their diagonal sums in the
   bases `h` and `e` converge absolutely, and `tsum_mul_tsum_of_summable_norm` splits the double
   sum into `tr(X_W A) · tr(B_A)` (`operatorTrace_isotypicPart_eq_mul`).

## Declarations, in order

- `intertwiner_apply_mem_isotypicPart`
- `isotypicPart_le_closure_span_values`
- `closure_span_values_eq_isotypicPart`
- `bicommutant_apply_intertwiner`
- `bicommutant_twist_apply_intertwiner`
- `inner_intertwiner_bicommutant_twist`
- `intertwinerToIsotypic`
- `multiplicityEval`
- `multiplicityEval_apply`
- `isTraceClass_compression_comp_selfIntertwiner`
- `isTraceClass_twistedMultiplicityOperator`
- `isotypicProdVec`
- `orthonormal_isotypicProdVec`
- `orthogonal_span_isotypicProdVec`
- `operatorTrace_isotypicPart_eq_mul`
- `fixedIsotypicTrace`

## Literature

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2
  (2016), X.5.1, printed pp. 1204–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`):
  the operator `ρ_disc(f) ρ_disc(γ, ω)` on the discrete spectrum, whose trace on an isotypic
  part this module computes. The factorization itself is the standard computation behind the
  spectral side of the twisted trace formula, which the source does not write out; the proof
  here follows the derivation on the statement's page.
