# Change of local coordinates in distribution traces

Module `Langlands.TraceFormula.LocalTraceGroupTransport`, namespace `Langlands.TraceFormula`.
It contains three theorems:

- `finiteRankIntegratedAction_pullback_groupIso`;
- `character_pullback_groupIso`;
- `twistedDistribution_pullback_groupIso`.

## Setting

`G` and `H` are Hausdorff, locally compact, totally disconnected topological groups with their
Borel σ-algebras, `ν` and `μ` are left-invariant measures on `G` and `H` that are finite on
compact sets, and `e : G ≃ₜ* H` is a continuous group isomorphism with continuous inverse that
is measure preserving from `ν` to `μ` (hypothesis `he : MeasurePreserving e ν μ`). Let `ρ` be an
admissible representation of `H` on a complex vector space `V` (`hρ : IsAdmissible ρ`) and
suppose that its pullback `ρ ∘ e` is admissible as well (`hρ'`). For a Schwartz–Bruhat function
`f` on `H`, `Hecke.TestFunction.pullback e.toHomeomorph f` is the function `f ∘ e` on `G`.

## Statements

1. `finiteRankIntegratedAction_pullback_groupIso`: the finite-rank operator
   `Character.finiteRankIntegratedAction ν (ρ ∘ e) hρ' (f ∘ e)`, that is
   `∫_G f(e g) ρ(e g) dν(g)`, equals `Character.finiteRankIntegratedAction μ ρ hρ f`, that is
   `∫_H f(h) ρ(h) dμ(h)`.
2. `character_pullback_groupIso`: consequently the distribution characters agree,
   `Character.distribution ν (ρ ∘ e) hρ' (f ∘ e) = Character.distribution μ ρ hρ f`.
3. `twistedDistribution_pullback_groupIso`: for every endomorphism `A` of `V`, the twisted
   distributions agree,
   `BaseChange.twistedDistribution ν (ρ ∘ e) hρ' A (f ∘ e) =
   BaseChange.twistedDistribution μ ρ hρ A f`.

The measures are the ones supplied: the hypothesis `he` fixes how `ν` and `μ` are related, and
nothing is renormalized.

## Proof

The integrated operators are elements of a subtype of finite-rank endomorphisms, so it is enough
to compare them on a vector `x`. The algebraic simple-function integrand
`Hecke.actionIntegrand` for `ρ ∘ e`, `f ∘ e` and `x` is, by definition, the integrand for `ρ`,
`f` and `x` composed with `e`. `AlgebraicIntegral.integral_comp_measurePreserving` then gives
equality of the two integrals. The character and the twisted distribution are obtained from the
integrated operator by taking the trace, directly or after composing with `A`
(`Character.distribution_apply`, `BaseChange.twistedDistribution_apply`), so parts 2 and 3
follow by rewriting with part 1. No character formula is used.

## Use and provenance

This is a change of variables for distribution traces. The module
`Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceProof` uses it to move the
local ordinary and twisted trace factors of a cuspidal summand from the local points of the
Weil restriction `Res_{L/K} GL_{r+1}` at a finite place `v` to the matrix group
`GL_{r+1}(K_v ⊗_K L)`. In Henniart–Lemaire, *Changement de base et induction automorphe pour
GL_n en caractéristique non nulle* (2011), II.6.4, printed p. 120, the spectral side of the
twisted simple trace formula is a sum over representations of products over the places `v` of
the base field of local twisted traces `tr(Π_v(φ_v) ∘ A_{Π_v})` on `G(E_v)`; the Proposition of
II.6.5, printed pp. 121–122, shows that the local intertwiners `A_{Π_v}` can be taken to be the
normalized ones. The ordinary analogue, II.6.3, printed p. 119, is a product of local traces
`tr(π_v(f_v))` on the base-field groups `G(F_v)`. The change of variables proved here is not
taken from the source. It is needed because the Library's isotypic trace factorization gives the
local factor on the local points `W(K_v)` of the Weil restriction, while the statement it is
used for is phrased on the matrix group `GL_{r+1}(K_v ⊗_K L)`.

## Dependencies

- `Langlands.BaseChange.TwistedCharacter.Basic` (and through it
  `Character.finiteRankIntegratedAction`, `Character.distribution`,
  `BaseChange.twistedDistribution` and `AlgebraicIntegral.integral_comp_measurePreserving`).
