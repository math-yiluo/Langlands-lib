# The multiplicity space of an irreducible factor of a unitary representation

Module `Langlands.TraceFormula.L2Factorization.MultiplicitySpace`. General Hilbert-space results
used to factor traces on an irreducible summand of `L²([G])` place by place.

Setting: `α : G →* (H →L[ℂ] H)` preserves inner products on a Hilbert space `H` (`hα`);
`E, W ≤ H` are complete (hence closed) subspaces; `W` is `α`-invariant and has no closed
`α`-invariant subspaces other than `⊥` and `W` (`hWirr`); `w₀ ∈ W` is a unit vector. The
inclusion `W ≤ E` is assumed only where stated (`hWE`).

## Intertwiners and the multiplicity space

* `intertwiners α E W hW`: the elements `T : W →L[ℂ] H` of the Library's space
  `Archimedean.boundedIntertwiners (restrictAction α W hW) α` (bounded operators with
  `T (α g w) = α g (T w)`) whose values lie in `E` (`mem_intertwiners`, `intertwiners_le`). It is
  closed (`isClosed_intertwiners`): the range condition is closed and the Library proves
  `Archimedean.isClosed_boundedIntertwiners`.
* `restrictAction_isTopologicallyIrreducible`, `boundedIntertwiners_self_eq_smul`: the action on
  `W` is topologically irreducible, so by the Library's unitary Schur lemma
  (`Archimedean.exists_eq_scalar_of_unitary_commute`) every bounded operator on `W` commuting
  with it is a scalar.
* `exists_adjoint_comp_eq_smul`, `inner_intertwiners`: for two intertwiners `S, T`, the adjoint
  `S†` intertwines `α` with the action on `W` (Library
  `Archimedean.adjoint_mem_boundedIntertwiners`), so `S† T` is a scalar and
  `⟪S w', T w⟫ = ⟪S w₀, T w₀⟫ ⟪w', w⟫`.
* `evalIsometry`: evaluation at `w₀`, the Library's isometry
  `Archimedean.boundedIntertwinerEvaluationIsometry` composed with the inclusion of
  `intertwiners` into `boundedIntertwiners`. Its range `multiplicitySpace` is a closed subspace
  of `E` (`multiplicitySpace_le`, `isClosed_multiplicitySpace`), and
  `lift : multiplicitySpace ≃ₗᵢ[ℂ] intertwiners` inverts the evaluation (`lift_apply_w₀`,
  `lift_eval`).
* Operators `b` commuting with `α` and preserving `E` act on intertwiners by composition
  (`comp_mem_intertwiners`) and preserve the multiplicity space (`mapsTo_multiplicitySpace`).

## The product basis and irreducibility

Let `ℬ` be a set of operators commuting with `α` and preserving `E` such that `E` has no closed
subspaces invariant under `α` and `ℬ` other than `⊥` and `E` (`hirr`), with `W ≤ E` (`hWE`).

* `closure_span_values`: the closed span of the values `T w` of all intertwiners is `E` (it is a
  closed subspace of `E` invariant under `α` and `ℬ`, containing `W`).
* `prodBasis`: for Hilbert bases `(h_i)` of `W` and `(e_k)` of the multiplicity space, the vectors
  `T_{e_k} h_i` form a Hilbert basis of `E` (`orthonormal_prodVec` from the inner product formula,
  completeness from `closure_span_values` and `inner_eq_zero_of_basis`).
* `multiplicitySpace_irreducible`: the multiplicity space `M` has no closed `ℬ`-invariant
  subspaces other than `⊥` and itself. For such a `Q`, let `S` be the set of values `T w` of the
  intertwiners `T` with `T w₀ ∈ Q`. Its closed span lies in `E` and is invariant under `α`
  (`α g (T w) = T (α g w)`) and under `ℬ` (the `b ∘ T`, since `Q` is `ℬ`-invariant),
  hence is `⊥` or `E`. If it is `⊥`, every `q ∈ Q` vanishes: `q` is the value at `w₀` of its
  lift `lift q`, an intertwiner with value `q ∈ Q` at `w₀`. If it is `E`, take `m ∈ M` and its
  orthogonal projection `q` onto `Q`; the intertwiner `S' = lift (m - q)` satisfies
  `⟪S' w₀, T w⟫ = ⟪S' w₀, T w₀⟫ ⟪w₀, w⟫ = 0` for every element `T w` of `S` (`inner_intertwiners`
  and `m - q ⊥ T w₀ ∈ Q`), so `S' w₀ = m - q` is orthogonal to the closed span `E`, which contains
  it; hence `m = q ∈ Q`.

## Traces

Let `X, Y : H →L[ℂ] H` and `XW : W →L[ℂ] W` satisfy

* the intertwiner identity `X (T w) = T (XW w)` for every intertwiner `T ∈ intertwiners α E W hW`
  and every `w ∈ W` (`hX`);
* `Y` commutes with every `α g` (`hYα`) and maps `E` into itself (`hYE`).

Write `(X ∘ Y)_E` for the compression `P_E ∘ X ∘ Y ∘ ι_E` of `X ∘ Y` to `E` and `Y_M` for the
compression of `Y` to the multiplicity space `M`.

* `inner_comp_intertwiners`: for intertwiners `S, T` and `w', w ∈ W`,
  `⟪S w', X (Y (T w))⟫ = ⟪S w₀, Y (T w₀)⟫ · ⟪w', XW w⟫`; here `Y ∘ T` is again an intertwiner.
* `evalAt c`: the operator `m ↦ T_m c` from `M` to `E`, `T_m` the intertwiner with value `m` at
  `w₀` (`evalAt_apply`).
* `isTraceClass_compression_multiplicitySpace`: if `XW ≠ 0` and `(X ∘ Y)_E` is trace class, then
  `Y_M` is trace class. With `Va, Vb` the operators `evalAt a` and `evalAt (XW a)` for some `a`
  with `XW a ≠ 0`, `Vb† (X ∘ Y)_E Va = ⟪XW a, XW a⟫ · Y_M`, and trace-class operators form an
  ideal (`traceClassIdeal`).
* `operatorTrace_compression_comp`: in the setting of the previous section (`ℬ`, `hirr`, `hWE`),
  if `XW` is trace class and `(X ∘ Y)_E` is trace class, then
  `operatorTrace ((X ∘ Y)_E) = operatorTrace XW · operatorTrace Y_M`. Here `operatorTrace` is the
  Library's diagonal sum in a chosen Hilbert basis, defined for every bounded operator and equal
  to the basis-independent trace on trace-class operators. If `XW ≠ 0`, the previous item makes
  `Y_M` trace class: the diagonal coefficients of `(X ∘ Y)_E` in the product basis are
  `⟪h_i, XW h_i⟫ ⟪e_k, Y_M e_k⟫` (`inner_comp_intertwiners`), and the basis formula
  (`operatorTraceBasis`) turns the double sum into the product of the two traces. If `XW = 0`,
  `Y_M` need not be trace class, but both sides vanish: the double sum is zero and
  `operatorTrace 0 = 0`, whatever the chosen-basis value `operatorTrace Y_M` is.

In `TraceInduction` the intertwiner identity is proved for a local integrated operator `Xq p`
(with `XW` its compression to `W`) by `integral_commute`: an intertwiner commutes with the
local action, hence with its integral.

The construction is the multiplicity-space description of an isotypic component (Folland,
*A Course in Abstract Harmonic Analysis*, 2nd ed., §7.3, Theorem 7.17), implemented here without
Hilbert tensor products.
