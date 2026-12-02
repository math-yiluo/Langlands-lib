# The traces of `GL_n` and of a division algebra at Hecke tests with a cuspidal factor

Let `E` be a number field, `A` a finite-dimensional `E`-algebra, `G' = Aˣ` its unit group scheme
and `G = GL_n` over `E`. Let `p₁`, `p₂` be finite places of `E` with local algebras `Δ_j` and
charts `t_j : E_{p_j} ⊗ A ≃ Δ_j`, and let `s p : E_p ⊗ A ≃ M_n(E_p)` (`p ≠ p₁, p₂`) and
`sInf : E_∞ ⊗ A ≃ M_n(E_∞)` be matrix charts. The module
`Langlands.TraceFormula.CuspidalHeckeTestTraces` specializes the comparison clause of
`DivisionAlgebraCuspidalProductTraceComparisonStatement` to the test functions
`heckeAdelicTest` of the module `Langlands.TraceFormula.HeckeTestComparison` and expands both
traces over families of summands. Its main theorem produces exactly the hypothesis `hcmp` of
`exists_hasSum_heckeArchimedeanFibre`.

## The matrix-coordinate family

Let `T₀` be a finite set of finite places, `U₂ p` compact open subgroups and `μp₂ p` Haar
measures of the local points `G(E_p)`, `floc₀ p` locally constant compactly supported functions
on the matrix groups `GL_n(E_p)`, and `h x` elements of the Hecke algebras
`Corner (μp₂ x) (U₂ x)` for the places `x ∉ T₀`.

* `heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h p` is the function on `GL_n(E_p)` equal to
  `floc₀ p` if `p ∈ T₀` and to the function of the Hecke element `h p` transported by the
  inverse of the chart `localGLHomeomorph` if `p ∉ T₀`.
* `heckeMatrixTestFamily_of_mem` and `heckeMatrixTestFamily_of_notMem` evaluate the two cases;
  in the second, `heckeMatrixTestFamily … p (localGLEquiv x) = h p x`.
* `heckeTestFamily_eq_heckeMatrixTestFamily`: if `fs₂ p x = floc₀ p (localGLEquiv x)` for
  `p ∈ T₀`, then `heckeTestFamily U₂ hU₂ μp₂ T₀ fs₂ h p x` equals
  `heckeMatrixTestFamily … p (localGLEquiv x)` at every finite place `p`.

## The comparison at Hecke tests

`cuspidalHeckeTestComparison` has the following hypotheses.

* `hGT`: the comparison clause of `DivisionAlgebraCuspidalProductTraceComparisonStatement` for
  the charts `s`, `sInf`, the subgroups `U'` and the constant `c` (verbatim, as a hypothesis).
* `hexp₂`: for a family `P₂ j` of closed subspaces of `L²([G])`, the expansion clause of
  `GeneralLinearCuspidalTestSpectralExpansionStatement`: for a test function `f` whose
  translates have vanishing constant terms at one finite place and with `R(f)` of trace class,
  the compressions of `R(f)` to the `P₂ j` are of trace class and their traces sum to
  `tr R(f)`.
* `hexp₁`: for a family `P₁ i` of closed subspaces of `L²([G'])`, the compressions of every
  trace-class operator to the `P₁ i` are of trace class and their traces sum to its trace (the
  conclusion of `exists_compactQuotientSummandExpansion`).
* Compact open subgroups `U₁ p` of `G'(E_p)` with underlying subgroups `U' p` at the finite
  places `p ≠ p₁, p₂` (at `p₁` and `p₂` they are arbitrary), and `U₂ p` of
  `G(E_p)` with underlying subgroups `GL_n(O_p)`; Haar measures `μp₁ p`, `μp₂ p`.
* A finite set `T₀ ∋ p₁, p₂` and, for `x ∉ T₀`, isomorphisms of topological groups
  `e x : G'(E_x) ≃ G(E_x)` equal to `s x` in matrix coordinates (`hes`), preserving the Haar
  measures (`he`) and the subgroups (`hKL`).
* Functions `floc₀ p` on `GL_n(E_p)` and `f'_j` on `Δ_jˣ` with `floc₀ p_j` elliptically
  supported, `f'_j` supported in the regular set, `floc₀ p_j` and `f'_j` matching, and
  `floc₀ u` with vanishing constant terms at a place `u ∈ T₀`, `u ≠ p₁, p₂`.
* Functions `fs₂ p` on `G(E_p)` with `fs₂ p = floc₀ p ∘ localGLEquiv` for `p ∈ T₀`, and `fs₁ p`
  on `G'(E_p)` with `fs₁ p_j = f'_j ∘ t_j` and `fs₁ p = floc₀ p ∘ s p` for the other `p ∈ T₀`.

Conclusion: for every `finf`, every finite set `T` of places off `T₀` and all Hecke elements
`h x`, with

* `f₁ = heckeAdelicTest (divisionInfiniteChart E A n sInf) U₁ hU₁ μp₁ T₀ fs₁ finf T (e^* h)`,
* `f₂ = heckeAdelicTest (GeneralLinearGroupPoints.infiniteHomeomorph E n) U₂ hU₂ μp₂ T₀ fs₂ finf T h`,

both are integrable, the compressions of `R'(f₁)` to the `P₁ i` and of `R(f₂)` to the `P₂ j`
are of trace class, their traces sum to `tr R'(f₁)` and to `tr R(f₂)`, and
`tr R'(f₁) = c · tr R(f₂)`.

## Proof

Put `S = T₀ ∪ T` and `floc = heckeMatrixTestFamily … floc₀ h`.

* `f₂` is the restricted tensor product (`IsAdelicInfiniteFactorization`) of
  `finf ∘ infiniteEquiv`, of `floc p ∘ localGLEquiv` at `p ∈ S` and of the indicators of
  `GL_n(O_p)` off `S`: unfold `heckeAdelicTest`, replace `U₂ p` by `GL_n(O_p)` and use
  `heckeTestFamily_eq_heckeMatrixTestFamily`.
* `f₁` is the restricted tensor product of `finf ∘ sInf`, of
  `φ' p = heckeTestFamily U₁ … fs₁ (e^* h) p` at `p ∈ S` and of the indicators of `U' p` off
  `S`: unfold and replace `U₁ p` by `U' p`; the archimedean factors agree by the definition of
  `divisionInfiniteChart`.
* `φ' p_j = f'_j ∘ t_j` by the hypotheses on `fs₁`. For `p ∈ S`, `p ≠ p₁, p₂`: if `p ∈ T₀`,
  then `φ' p = fs₁ p = floc₀ p ∘ s p = floc p ∘ s p`; if `p ∉ T₀`, then
  `φ' p x = h p (e p x)` and `floc p (s p x) = floc p (localGLEquiv (e p x)) = h p (e p x)` by
  `hes` and `heckeMatrixTestFamily_of_notMem`.
* At `p₁`, `p₂`, `u ∈ T₀` the family `floc` equals `floc₀`, so the support, matching and
  cuspidality hypotheses of `hGT` hold. `hGT` gives that `f₂` is a test function, that `f₁`
  and `f₂` are integrable, that `R'(f₁)` and `R(f₂)` are of trace class, and the trace
  identity.
* The expansion on the division side is `hexp₁` applied to `R'(f₁)`. On the split side the
  translates `g ↦ f₂ (x · ι_u(g) · y)` have vanishing constant terms by
  `hasVanishingConstantTerms_translate_of_factorization` (`u ∈ S`, `floc u = floc₀ u`), so
  `hexp₂` applies to `f₂`.
