# Proof of the σ-stable twisted trace globalization

This module proves `SigmaTwistedTraceGlobalizationStatement` (module
`Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement`; its Markdown states the
result and explains the notation):

- `sigmaTwistedTraceGlobalization_sameUniverse :
  SigmaTwistedTraceGlobalizationStatement.{u, u, uR, uW}`, the case where the extension `E` lies
  in the universe of the base field `F`;
- `sigmaTwistedTraceGlobalization : SigmaTwistedTraceGlobalizationStatement.{uF, uE, uR, uW}`,
  the statement at all universe parameters.

In words: for a cyclic extension `E/F` of number fields of degree `l` with generator `σ`, split
at the infinite places, a finite place `v` of `F` with a single place `w` of `E` above it, three
distinct finite places `v₁, v₂, v₃ ≠ v` split in `E`, a Haar measure `μ` and a Schwartz–Bruhat
function `φ` on `GL_{r+1}(F_v ⊗_F E)` with `tr (τ(φ) ∘ A) ≠ 0` for some irreducible admissible
`τ` and `A : τ ≅ τ^σ`, there is a cuspidal automorphic representation `Π` of `GL_{r+1}(𝔸_E)` with
unitary central character and `σ`-stable class, supercuspidal at every place above `v₁` and
`v₂`, whose component `Π_w` is irreducible, admissible and has a nonzero twisted trace against
`φ`.

## The same-universe case

Write `K = F`, `L = E`, `s = σ`, and `W = Res_{L/K} GL_{r+1}` (`cyclicWeilGroup K L (r + 1)`).

1. **Global setup.** `IsCyclicAlgebra s l` makes `L/K` finite of degree `l ≥ 1`; write
   `l = m + 1`. The adelic localization statement is `generalLinearWeilAdelicLocalization`, the
   parabolic dynamic statement is `parabolicDynamic`,
   `WeilGeneralLinearSplitComponent.isConnectedReductive_weilGroup` makes `W` connected
   reductive, and `normOneHaarRightInvariant` gives right invariance of Haar measure on its
   norm-one subgroup. `WeilGeneralLinearSplitComponent.exists_galoisFixed_centralSplitTorus`
   gives central data `T → W` fixed by the twist of `W` by `s`.
2. **Local factors** (module `SigmaTwistedTraceLocalFactors`). At `v`,
   `exists_uniquePlaceWeilTest` applied to `μ`, `φ`, `τ`, `A` gives upper factors `F₀` whose
   lower factor on `W(K_v)` is `φ` read through `localPointsEquiv`, with nonzero local twisted
   orbital integrals on a nonempty open set `U₀`. At `v₁` and `v₂`, `exists_splitPlaceWeilTest`
   gives functions `f_{v₁}`, `f_{v₂}` on `GL_{r+1}(K_{vᵢ} ⊗_K L)` that detect supercuspidal
   components, upper factors `F₁`, `F₂` whose lower factors are `f_{vᵢ}` read through
   `localPointsEquiv`, with nonzero local twisted orbital integrals on nonempty open sets `U₁`,
   `U₂`, and a place `w₁ | v₁` with `F₁ w₁` having vanishing constant terms. At `v₃` the
   splitting `IsCyclicShiftSplit` gives the isomorphism `c₃ : K_{v₃} ⊗_K L ≃ K_{v₃}^{m+1}`
   carrying `s` to the cyclic shift.
3. **Global test** (module `SigmaTwistedTraceGlobalTest`). `exists_sigmaFourPlaceGlobalTest`
   with the places `v, v₁, v₂, v₃` gives a Haar-integrable `f` on `W(𝔸_K)` whose operator `R(f)`
   on `L²(Γ \ W(𝔸_K))` is trace class with cuspidal range and has `tr (R(f) ∘ I_Θ) ≠ 0`, and
   which at `v`, `v₁`, `v₂` is the local factor of step 2 times a function invariant under right
   translation by the local points.
4. **Extraction** (module `WeilTwistedTraceCuspidalExtraction`).
   `weilTwistedTraceCuspidalExtraction` gives a cuspidal operator realization `R` of
   `GL_{r+1}` over `L` and a spectral presentation `D` of `R` (local spaces in the universe
   `uW`) with unitary central character and `σ`-stable class, all local components irreducible
   and admissible, and, for every finite place `u` of `K` and every Haar measure `μ_u`, an
   admissible tensor product `ρ_u` of the components above `u` with an isomorphism
   `A_u : ρ_u ≅ ρ_u^σ` such that `tr (ρ_u(f_u) ∘ A_u) ≠ 0` whenever `f(g) = f_u(g_u) · f^u(g)`
   with `f^u` invariant under right translation by `W(K_u)`.
5. **The place `v`.** Step 4 at `u = v`, `μ_v = μ` and `f_v = φ`, with the factorization of
   step 3, gives `tr (ρ_v(φ) ∘ A_v) ≠ 0`. Since `w` is the only place above `v`,
   `exists_twistedDistribution_ne_zero_of_subsingleton` replaces the tensor product `ρ_v` by
   the component `Π_w` read on `GL_{r+1}(K_v ⊗_K L)`, giving an isomorphism `A'` with
   `tr (Π_w(φ) ∘ A') ≠ 0`.
6. **The places `v₁` and `v₂`.** Step 4 at `u = vᵢ` with Haar measure and `f_{vᵢ}` gives a
   nonzero twisted trace of `ρ_{vᵢ}` against `f_{vᵢ}`, and the detection property of step 2
   makes every component of `D` above `vᵢ` supercuspidal.
7. **Conclusion.** `R` and `D` satisfy all the conditions of the statement; irreducibility and
   admissibility of `Π_w` come from step 4.

In the Lean proof, the nonvanishing `tr (R(f) ∘ I_Θ) ≠ 0` of step 3 is passed to
`weilTwistedTraceCuspidalExtraction` through `with_reducible_and_instances exact`, and the final
twisted trace likewise: the two statements are elaborated in modules with different local
instance names for the same structures, and this keeps the definitional unfolding small.

## All universes

`sigmaTwistedTraceGlobalization` applies `sigmaTwistedTraceGlobalization_of_sameUniverse`
(module `SigmaTwistedTraceGlobalizationUniverse`), which transports the statement from an
extension in the universe of the base field to an extension in any universe, to
`sigmaTwistedTraceGlobalization_sameUniverse`.

## Origin

This is the global trace-formula step of Henniart–Lemaire, *Changement de base et induction
automorphe pour `GL_n` en caractéristique non nulle*, Mém. SMF 124 (2011), II.6.16 (printed
pp. 131–132), with split auxiliary places as in Arthur–Clozel, *Simple algebras, base change,
and the advanced theory of the trace formula*, Annals of Mathematics Studies 120 (1989),
Chapter 1, Lemma 2.5 and the proof of Proposition 2.7 (printed pp. 13–17), and §6.3 (printed
pp. 54–57), for the twisted trace formula without central character. Unlike II.6.16, which
fixes the tests at two places, then chooses the rational point and then shrinks an auxiliary
test to isolate its orbit, the global test here takes three local tests as inputs and isolates
the orbit at a fourth place (see the Markdown of `SigmaTwistedTraceGlobalTest`). The steps
above follow the outline "Why the statement is true" in the Markdown of
`SigmaTwistedTraceGlobalizationStatement`:
step 2 there is the split-place factor of `exists_splitPlaceWeilTest`, steps 1 and 3 are carried
out in `exists_uniquePlaceWeilTest` and `exists_sigmaFourPlaceGlobalTest`, and steps 4 and 5
are `weilTwistedTraceCuspidalExtraction`.
