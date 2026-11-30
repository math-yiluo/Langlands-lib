# The closure of an occurrence of an irreducible admissible representation

Module `Langlands.TraceFormula.L2Factorization.FiniteFactor`.

Setting: a locally profinite, second countable group `Gv`, a unitary action `σ` of `Gv` on a
Hilbert space `H` with continuous orbits, an irreducible admissible representation `ρ` of `Gv`
on `V`, and a nonzero linear `j : V → H` with `j (ρ y x) = σ y (j x)`. Let `W` be the closure of
the range of `j`.

* `closureRange_irreducible`: `W` has no closed `σ`-invariant subspaces other than `⊥` and `W`.
  For a closed invariant `Q ≤ W`, the orthogonal projection `P_Q` commutes with `σ`
  (`IsotypicTrace.starProjection_commute`). The Library's `IsotypicTrace.exists_block_lift`
  gives an endomorphism `Ψ` of `V` with `j ∘ Ψ = P_Q ∘ j`, which is `ρ`-equivariant
  (`IsotypicTrace.lift_equivariant`) and hence a scalar `c` (Schur's lemma for irreducible
  admissible representations, `IsotypicTrace.exists_eq_smul_of_commute`). Since `P_Q` is
  idempotent, `c² = c`; `c = 0` gives `Q = ⊥` and `c = 1` gives `Q = W`.
* `trace_compression_closureRange`: for a Schwartz–Bruhat function `f` on `Gv` and an operator
  `X` with `X x = ∫ f(y) σ(y) x dμ(y)`, the compression `D` of `X` to `W` is trace class and its
  trace is `Character.distribution μ ρ hρ f`. A compact open `K` makes `f` bi-invariant; the
  values of `D` are `K`-fixed vectors of `W` (`IsotypicTrace.integral_fixed`), which lie in
  `j(V^K)` (`IsotypicTrace.exists_fixed_preimage_of_mem_closure`), a finite-dimensional space on
  which `D` acts through `ρ(f)` (`IsotypicTrace.map_integratedAction`). So `D` factors through a
  finite-dimensional subspace and is trace class (`traceClassIdeal`), and
  `IsotypicTrace.operatorTrace_eq_trace_of_range` together with
  `Character.distribution_eq_subspace` identifies its trace with the character of `ρ` at `f`.
