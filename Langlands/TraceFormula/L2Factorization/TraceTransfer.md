# The trace of the restricted product operator on an irreducible summand

Module `Langlands.TraceFormula.L2Factorization.TraceTransfer`.

## Generic results

* `trace_compression_of_mapsTo`: let `E ≤ P` be complete subspaces of an inner product space and
  `Y` a bounded operator mapping `P` into `E`. If the compression of `Y` to `P` is trace class,
  so is its compression to `E`, with the same trace. With `A` the compression to `P`, `Q` the
  projection `P → E` and `I` the inclusion `E → P`, the compression to `E` is `(Q ∘ A) ∘ I`,
  and bounded rectangular cyclicity (`operatorTraceCyclicity`) gives
  `operatorTrace ((Q ∘ A) ∘ I) = operatorTrace (A ∘ (I ∘ Q)) = operatorTrace ((I ∘ Q) ∘ A) =
  operatorTrace A`, the last because `I ∘ Q` is the identity on the range of `A`. Here
  `operatorTrace` is the Library's diagonal sum in a chosen Hilbert basis, which on trace-class
  operators is the basis-independent trace.
* `integratedIsometricAction_mapsTo`: let `π` be an action of a group by operators preserving
  inner products on a Hilbert space, with measurable orbit maps, `f` integrable, and `Q` a
  subspace with an orthogonal projection, invariant under every `π g`. Then the integrated
  operator `∫ f(g) π(g) dν(g)` maps `Q` into itself: the orthogonal projection onto `Q` commutes
  with every `π g` (`IsotypicTrace.starProjection_commute`), hence with the integrated operator
  (`Analysis.commute_integratedIsometricAction`), and `mapsTo_of_commute_starProjection`
  applies.

## The adelic setting

Let `F` be a number field, `G` a connected reductive group over `F` (affine, locally of finite
type), `R` the right regular representation of `G(𝔸_F)` on the canonical `L²([G])` (`Rb`),
`R(f) = ∫ f(g) R(g) dg` its integrated operator for the Haar measure `Measure.haar` on `G(𝔸_F)`
(`canonicalIntegratedAction`), and `αinf`, `αq q` the restrictions of `R` to `G(F_∞)` and to
`G(F_q)`. Let `U v ≤ G(F_v)` be open subgroups at the finite places `v`.

* `restrictedTest U finf fs S`: for `finf : G(F_∞) → ℂ`, Schwartz–Bruhat functions `fs p` on
  `G(F_p)` and a finite set `S` of finite places, the function
  `f(y) = 1[y_p ∈ U p for all p ∉ S] · finf(y_∞) · ∏_{p ∈ S} fs p (y_p)`.

### The operator splitting

`exists_restrictedTest_split_box` assumes:

* every `U v` is compact (`hU`), the family `U` is uniformly integral (`IsUniformlyIntegral` of
  `extendFinite U`, `hUint`), and every adelic point has `v`-component in `U v` for all but
  finitely many `v` (`hii`);
* `μp v` is a Haar measure on `G(F_v)` for every finite place `v`, and `μinf` a Haar measure on
  `G(F_∞)`;
* `Ebad` is a finite set of finite places with `μp p (U p) = 1` for every `p ∉ Ebad` (`hμU`).

It concludes: there is a real `κ > 0` such that, first, for every set `C ⊆ G(F_∞)`,

`haar{g | g_∞ ∈ C, g_v ∈ U v for all v} = μinf(C) · ∏_{p ∈ Ebad} μp p (U p) · κ`

(the box identity, an equality in `[0, ∞]` with `κ` read as `ENNReal.ofReal κ`), and second, for
every finite set `S ⊇ Ebad`, every `μinf`-integrable `finf`, all Schwartz–Bruhat `fs`, and
`f = restrictedTest U finf fs S` integrable for `Measure.haar`,

`R(f) = (∏_{q ∈ S} R_q(fs q)) ∘ R_∞(finf) ∘ κ · E_S`,

where `R_q(fs q) = ∫ fs q (y) αq q y dμp q (y)` (`RestrictedTensor.heckeOperator`),
`R_∞(finf) = ∫ finf(g) αinf g dμinf(g)`, the product runs over `S.toList`, and `E_S` is the
orthogonal projection onto `tailFixed U S`. This is `RestrictedTensor.exists_uniformTailSplit_box`
for `ν = Measure.haar` and the representation `R`, after rewriting `f` in the form used there.

So `κ` is the volume of `∏_v U v` for `Measure.haar` relative to the product of `μinf` and the
local measures `μp`, normalized by `μp p (U p) = 1` outside `Ebad`: by the box identity for a
compact neighbourhood `C` of `1` in `G(F_∞)`, where `0 < μinf(C) < ∞`, `κ` is determined by the
measures. The box identity is the one of `RestrictedTensor.exists_tailSplit` for `Ebad`.

### The trace on an irreducible summand

`exists_trace_restrictedTest_box` assumes, besides the hypotheses of `exists_restrictedTest_split_box`
and that every `G(F_v)` at a finite place is totally disconnected (needed to form the
distribution characters):

* `P` is an irreducible subrepresentation of `L²([G])` (`hP`: nonzero, closed, `G(𝔸_F)`-invariant,
  with no closed invariant subspaces other than `0` and `P`);
* `Winf` is a complete `G(F_∞)`-invariant subspace (`hWinf`) such that every nonzero complete
  `G(F_∞)`-invariant `E ≤ P` without closed `G(F_∞)`-invariant subspaces other than `0` and `E`
  is unitarily equivalent to `Winf` as a representation of `G(F_∞)` (`hisoinf`);
* `ρq q` are admissible representations of `G(F_q)` (`hρq`) such that every smooth irreducible
  representation of `G(F_q)` with a nonzero intertwining linear map into `L²([G])` with range in
  `P` is isomorphic to `ρq q` (`hisoq`);
* for every finite place `p` and every list `l` of finite places not containing `p`, every
  nonzero complete `E ≤ P` invariant and irreducible under the operators of `G(F_∞)` and of
  `G(F_q)`, `q ∈ p :: l` (`gens`), receives a nonzero intertwining linear map from an admissible
  irreducible representation of `G(F_p)` with values in `E` (`hocc`);
* `E₀ ⊆ Ebad` is finite, and `x₀ ∈ P` is nonzero and fixed by `compactTail U E₀`;
* for every `p ∉ Ebad` and `y₀ ∈ G(F_p)` there is `c ∈ ℂ` such that the double coset element of
  `U p y₀ U p` (`Hecke.HeckeAlgebra.Corner.doubleCoset`) acts on every `U p`-fixed vector
  `x ∈ P` by `∫ h(y) • αq p y x dμp p (y) = c • x` (`hHecke`).

It concludes: there is a real `κ > 0` with the box identity of `exists_restrictedTest_split_box`
(it is the constant of that theorem) such that for every finite `S ⊇ Ebad`, every
`μinf`-integrable `finf`, all Schwartz–Bruhat `fs` with
`f = restrictedTest U finf fs S` integrable for `Measure.haar`, if the compression of `R(f)` to
`P` is trace class, then

`operatorTrace (P_P R(f) ι_P) = κ · operatorTrace (P_{Winf} R_∞(finf) ι_{Winf}) ·
∏_{q ∈ S} Θ_{ρq q}(fs q)`,

where `Θ` is `Character.distribution` for the measure `μp q`. The compression
`P_{Winf} R_∞(finf) ι_{Winf}` is not assumed trace class; its `operatorTrace` is the Library's
diagonal sum in a chosen Hilbert basis, which is the basis-independent trace when it is trace
class.

Proof: by the splitting, `R(f) = (∏_q R_q(fs q)) ∘ R_∞(finf) ∘ κ E_S`. The projection `E_S`
maps `P` into `P` (`starProjection_tailFixed_mem`), and `R_∞(finf)`, `R_q(fs q)` (`q ∈ S`) map
`P` and `tailFixed U S` into themselves (`integratedIsometricAction_mapsTo`,
`tailFixed_invariant_inf`, `tailFixed_invariant_place`), so `R(f)` maps `P` into
`E_S = P ⊓ tailFixed U S`, and `trace_compression_of_mapsTo` moves the trace to `E_S`. On
`E_S` the projection is the identity and `R_∞(finf)` commutes with the local operators
(`Analysis.commute_integratedIsometricAction`, `commute_αq_αinf`), so the compression of `R(f)`
to `E_S` is `κ` times that of `R_∞(finf) ∘ ∏_q R_q(fs q)`, which is therefore trace class. The
subspace `E_S` contains `x₀` (because `compactTail U S ≤ compactTail U E₀`,
`RestrictedTensor.compactTail_anti`), so it is nonzero; it is invariant under `G(F_∞)` and
`G(F_q)`, `q ∈ S`, and its only closed subspaces invariant under them are `0` and `E_S`
(`spherical_irreducible`, applied with `hHecke` at the places outside `S`). The trace induction
`trace_compression_list` computes the `operatorTrace` of the compression to `E_S`.

`exists_restrictedTest_split` and `exists_trace_restrictedTest` give the splitting and trace
identities with a positive scalar `κ`. Their `_box` versions also compute its Haar normalization.
