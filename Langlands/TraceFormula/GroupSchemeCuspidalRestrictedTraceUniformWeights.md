# Uniform local weights of the traces on an irreducible cuspidal summand

Module `Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceUniformWeights` contains

- the lemma `Langlands.TraceFormula.RestrictedPadding.restrictedTrace_pad_scalars`,
- the proposition definition
  `Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceUniformWeightsStatement.{u}`,
- its proof `Langlands.TraceFormula.groupSchemeCuspidalRestrictedTraceUniformWeights`.

The statement is an implication: its first hypothesis is the proposition
`GroupSchemeCuspidalRestrictedTraceFactorizationStatement.{u}` (module
`Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationStatement`), at the same
universe `u`. This module does not prove that proposition.

The factorization statement gives, on an irreducible summand `P` of the cuspidal space, a trace
formula for test functions `finf ⊗ (⊗_{p ∈ places} fs p) ⊗ (⊗_{v ∉ places} 1_{U v})` whose finite
set `places` contains an exceptional set `Ebad` that depends on `P`. The present statement
removes the condition `Ebad ⊆ places`. It fixes a finite set `B` and allows every finite
`places ⊇ B`; at a place `p ∈ places` outside `B` the local trace of `fs p` is assumed to be a
scalar `x p` times the local trace of the indicator of `U p`, and the trace on `P` is then one
coefficient, independent of `places`, `fs` and `x`, times the archimedean trace, the local traces
at `B` and the scalars `x p`.

## Notation

All notation is that of `GroupSchemeCuspidalRestrictedTraceFactorizationStatement`; its Markdown
explains each item. In brief: `G(𝔸_F) = AdelicGroupPoints F G`; for a finite place `v`
(`Langlands.Global.FinitePlace F`), `G(F_v) = PlaceGroupPoints F G (.inr v)` and
`g_v = atPlace F G (.inr v) g`; `G(F_∞) = InfiniteAdelicGroupPoints F G` and
`g_∞ = infinite F G g`; `S = fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc` is the cuspidal
subspace of `L²` of the quotient of `G(𝔸_F)` by `positiveRationalSubgroup F G T i`, with right
translation `πc a = fullAEL2CuspidalBoundedRightAction … a`; `R_S(f)` is
`fullAEL2CuspidalIntegratedAction … ν f hf` and `R(f)` is
`haarQuotientL2IntegratedAction F G T i hi I e hc ν f hf`; `I_Θ` is `twistOperator` of an
automorphism `Θ`; `Character.distribution μ ρ hρ f` is the trace of the finite-rank operator
`ρ(f)` and `Langlands.BaseChange.twistedDistribution μ ρ hρ A f` the trace of `ρ(f) ∘ A`;
`σ(finf) = Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf`;
`IsTraceClass` and `operatorTrace` are the trace-class predicate and the trace.

In addition, `1_p` denotes the Schwartz–Bruhat function
`TestFunction.subgroupIndicator (U p) (hU p)`, the indicator of the compact open subgroup `U p`.

## Statement

**Hypotheses.**

0. `GroupSchemeCuspidalRestrictedTraceFactorizationStatement.{u}` holds.
1. `F : Type u` is a number field, with decidable equality on `Langlands.Global.FinitePlace F`
   (an instance binder; it is used only to form the set difference of finite sets of places and
   the case distinction `p ∈ B`).
2. `G` is a group scheme over `Spec F`, affine and locally of finite type, with
   `hPD : ParabolicDynamicStatement.{u}` and `hG : IsConnectedReductive G`; `T` is a commutative
   group scheme over `Spec F` with a homomorphism `i : T.toGrp ⟶ G` that is central
   (`hc : IsCentral i`), whose character restriction `characterRestrict i` is injective (`hi`)
   with range of finite index; `I : Type u` is a finite type and `e` an isomorphism of `T.toGrp`
   with the split torus indexed by `I`; the Haar measure of `normOneSubgroup F G` is right
   invariant.
3. For every finite place `v`, `G(F_v)` carries a measurable structure that is Borel, and is
   locally compact and totally disconnected (instance binders).
4. `U v` is an open subgroup of `G(F_v)` for every finite place `v`, with every `U v` compact
   (`hU`), with `IsUniformlyIntegral F G (extendFinite F G (fun v => (U v).toSubgroup))`, and
   such that for every `g ∈ G(𝔸_F)`, `g_v ∈ U v` for all but finitely many `v`.
5. `μp v` is a Haar measure on `G(F_v)` for every finite place `v`, with `μp v (U v) = 1` for all
   but finitely many `v`; `μinf` is a Haar measure on `G(F_∞)`; `ν` is a Haar measure on
   `G(𝔸_F)`.
6. `P : Submodule ℂ S` is complete, `P ≠ ⊥`, `πc a` maps `P` into `P` for every `a ∈ G(𝔸_F)`,
   and every closed `πc`-invariant subspace `Q ≤ P` is `⊥` or `P`.

Hypotheses 1–6 are those of the factorization statement, with the decidable equality added and
the compactness of the subgroups named `hU`.

**Conclusion.** There exist the data of the conclusion of the factorization statement:

- for every finite place `p`, a complex vector space `V p : Type u`, a representation `ρ p` of
  `G(F_p)` on `V p` and `hρ p : IsAdmissible (ρ p)`;
- a complex Hilbert space `H : Type u`, a homomorphism `σ : G(F_∞) →* (H →L[ℂ] H)`, a proof
  `hσnorm` that every `σ g` preserves the norm and a proof `hσmeas` that every orbit map
  `g ↦ σ g x` is a.e. strongly measurable for `μinf`;
- a finite set `Ebad` of finite places,

such that clauses 1–8 of the factorization statement hold word for word (irreducibility of every
`ρ p`; realization of `ρ p` in `P` and isotypy of `P` at every finite place; joint continuity,
topological irreducibility, realization and isotypy of `σ`; and, for `p ∉ Ebad`,
`μp p (U p) = 1` and `Module.finrank ℂ (fixedVectors (ρ p) (U p)) = 1`), and such that the
following two clauses hold.

**9. Trace with uniform weights.** There is a real number `c > 0` with the following property.
Let `B` and `places` be finite sets of finite places with `B ⊆ places`. Let `finf : G(F_∞) → ℂ`
be `μinf`-integrable (`hfinf`) with `σf := σ(finf)` trace class. Let
`fs p : SchwartzBruhat G(F_p)` for `p ∈ places`, and let `x` be a function from the finite places
of `F` to `ℂ` such that, for every `p ∈ places` with `p ∉ B`,

`Character.distribution (μp p) (ρ p) (hρ p) (fs p) = x p * Character.distribution (μp p) (ρ p) (hρ p) 1_p`.

Put `f g = finf (g_∞) * (∏_{p ∈ places} fs p (g_p)) * 1_{U^places}(g)`, where
`U^places = {g ∈ G(𝔸_F) | g_v ∈ U v for every finite v ∉ places}`. If `f` is `ν`-integrable
(`hf`) and the compression `RPf = P.orthogonalProjectionOnto ∘L R_S(f) ∘L P.subtypeL` is trace
class, then

`operatorTrace RPf = c * (∏_{p ∈ Ebad \ B} Character.distribution (μp p) (ρ p) (hρ p) 1_p) * operatorTrace σf * ∏_{p ∈ places} (if p ∈ B then Character.distribution (μp p) (ρ p) (hρ p) (fs p) else x p)`.

**10. Twisted trace with uniform weights.** Let `Θ` be a topological group automorphism of
`G(𝔸_F)` with `Θ x ∈ positiveRationalSubgroup F G T i ↔ x ∈ positiveRationalSubgroup F G T i`
(`hΘ`) and such that the inverse of the induced homeomorphism of the quotient preserves
`positiveRationalQuotientHaarMeasure F G T i` (`hΘμ`). Let `θ v` be topological group
automorphisms of `G(F_v)` for all finite places `v`, and `θinf` one of `G(F_∞)`, such that for
all `v`, `g` and `x`

- `atPlace F G (.inr v) (Θ g) = θ v (atPlace F G (.inr v) g)` and
  `Θ (ofPlace F G (.inr v) x) = ofPlace F G (.inr v) (θ v x)`;
- `infinite F G (Θ g) = θinf (infinite F G g)` and
  `Θ (ofInfinite F G x) = ofInfinite F G (θinf x)`;
- for all but finitely many `v`: `θ v x ∈ U v ↔ x ∈ U v` for all `x`.

If `I_Θ` maps `P` into `P` (for every `x ∈ P` there is `y ∈ P` with `y = I_Θ x` in `L²`), then
there are

- linear maps `A p : V p →ₗ[ℂ] V p`, bijective, with `A p (ρ p y x) = ρ p (θ p y) (A p x)`, for
  every finite `p`;
- a bounded operator `Ainf : H →L[ℂ] H`, bijective, with `Ainf (σ g x) = σ (θinf g) (Ainf x)`;
- a finite set `Ebad'` with `Ebad ⊆ Ebad'` such that, for every finite `p ∉ Ebad'`,
  `θ p x ∈ U p ↔ x ∈ U p` for all `x`, and `A p x = x` for every
  `x ∈ fixedVectors (ρ p) (U p)`;
- a complex number `c' ≠ 0` with the following property. Let `B ⊆ places`, `finf`, `hfinf`,
  `σf` (trace class), `fs` and `f` (`ν`-integrable) be as in clause 9, and let `x` be a function
  from the finite places to `ℂ` such that, for every `p ∈ places` with `p ∉ B`,

  `twistedDistribution (μp p) (ρ p) (hρ p) (A p) (fs p) = x p * twistedDistribution (μp p) (ρ p) (hρ p) (A p) 1_p`.

  Let `BP = P.orthogonalProjectionOnto ∘L (S.orthogonalProjectionOnto ∘L (R(f) ∘L I_Θ) ∘L S.subtypeL) ∘L P.subtypeL`.
  If `BP` is trace class, then

  `operatorTrace BP = c' * (∏_{p ∈ Ebad' \ B} twistedDistribution (μp p) (ρ p) (hρ p) (A p) 1_p) * operatorTrace (σf ∘L Ainf) * ∏_{p ∈ places} (if p ∈ B then twistedDistribution (μp p) (ρ p) (hρ p) (A p) (fs p) else x p)`.

The properties of `A p`, `Ainf` and `Ebad'` listed before `c'` are those of clause 10 of the
factorization statement, unchanged.

**Remarks on the form.**

- The data `V`, `ρ`, `σ`, `Ebad`, the constant `c`, and in clause 10 the data `A`, `Ainf`,
  `Ebad'`, `c'`, are those given by the factorization statement; they are chosen before `B`,
  `places`, `finf`, `fs` and `x`. Neither `Ebad ⊆ places` nor `Ebad ⊆ B` is assumed.
- The values of `x` at places of `B` and at places outside `places` are not used.
- No condition relates `B` to the subgroups `U p`, and `x p` is not assumed to come from a
  character of a Hecke algebra. If the trace of `1_p` vanishes at a place `p ∈ places` outside
  `B`, the hypothesis on `x` says that the trace of `fs p` vanishes, and `x p` is arbitrary.
- The coefficient is `c` times the product of the unit traces over `Ebad \ B`. In clause 9
  the unit trace at `p` is `μp p (U p)` times the dimension of the `U p`-fixed vectors of `ρ p`
  (first part of `unitTwistedTrace` with the identity twist), so the coefficient is nonzero
  exactly when `ρ p` has nonzero `U p`-fixed vectors at every `p ∈ Ebad \ B`. The statement
  does not record this consequence.
- For `B = places ⊇ Ebad` (respectively `⊇ Ebad'`) the hypothesis on `x` is empty, the product
  over `Ebad \ B` is empty and the clauses reduce to clauses 9 and 10 of the factorization
  statement.

## The finite-product lemma

`RestrictedPadding.restrictedTrace_pad_scalars` is stated for the abstract setting of the module
`Langlands.TraceFormula.RestrictedTraceSphericalPadding`: an index type `κ` with decidable
equality, a type `A` with coordinates `coord p : A → X p`, subsets `U p ⊆ X p`, types `T p` of
local tests with evaluations `ev p : T p → X p → ℂ`, a weight `w : A → ℂ`, default tests `dflt p`
that evaluate to the indicators of the sets `U p`, an arbitrary relation `Q` between functions
on `A` and complex numbers, local values `D p : T p → ℂ`, a finite set `Ebad` and a scalar `c`.
Its hypotheses are

- `Q (restrictedTest coord U ev w places fs) (c * ∏_{p ∈ places} D p (fs p))` for every finite
  `places ⊇ Ebad` and every family `fs` on `places`;
- `D p (dflt p) = 1` for every `p ∉ Ebad`;
- finite sets `B ⊆ places`, a family `fs` on `places` and `x : κ → ℂ` with
  `D p (fs p) = x p * D p (dflt p)` for every `p ∈ places` outside `B`.

Its conclusion is

\[Q\Bigl(\mathrm{restrictedTest}\ \mathrm{places}\ fs,\;
c\cdot\prod_{p\in \mathrm{Ebad}\setminus B}D_p(\mathrm{dflt}_p)\cdot
\prod_{p\in\mathrm{places}}\bigl(\text{if }p\in B\text{ then }D_p(fs_p)\text{ else }x_p\bigr)\Bigr).\]

Proof. `restrictedTrace_pad` gives `Q` for the value
\(c\cdot\prod_{p\in\mathrm{places}}D_p(fs_p)\cdot\prod_{p\in\mathrm{Ebad}\setminus\mathrm{places}}D_p(\mathrm{dflt}_p)\).
By the hypothesis on `x`,
\[\prod_{p\in\mathrm{places}}D_p(fs_p)=
\prod_{p\in\mathrm{places}}\bigl(\text{if }p\in B\text{ then }D_p(fs_p)\text{ else }x_p\bigr)\cdot
\prod_{p\in\mathrm{places}\setminus B}D_p(\mathrm{dflt}_p).\]
Since the unit values are one outside `Ebad`, the last product is the product over
`(places \ B) ∩ Ebad`. As `B ⊆ places`, the set `Ebad \ B` is the disjoint union of
`Ebad \ places` and `(places \ B) ∩ Ebad`, so the two products of unit values combine to the
product over `Ebad \ B`.

## Proof of the statement

`groupSchemeCuspidalRestrictedTraceUniformWeights` applies the factorization statement to the
given data and keeps its data and its clauses 1–8. For clause 9 it applies
`restrictedTrace_pad_scalars` with index type the finite places, `A = G(𝔸_F)`,
`coord p = atPlace F G (.inr p)`, the sets `U p`, local tests the Schwartz–Bruhat functions on
`G(F_p)` with their evaluation, weight `g ↦ finf (g_∞)`, default tests `1_p`, local values
`Character.distribution (μp p) (ρ p) (hρ p)`, the scalar `c * operatorTrace σf`, and the relation

`Q f t`: for every proof `hf` that `f` is `ν`-integrable, if the compression of `R_S(f)` to `P`
is trace class then its trace is `t`.

The test function of clause 9 of the factorization statement is, by unfolding definitions, the
function `restrictedTest` of these data, so that clause is the first hypothesis of the lemma.
The second hypothesis, `Character.distribution (μp p) (ρ p) (hρ p) 1_p = 1` for `p ∉ Ebad`,
follows from the first part of `unitTwistedTrace` (module `Langlands.BaseChange.UnitTwistedTrace`)
with the identity twist and `twistedDistribution_one`: the unit trace is
`μp p (U p) * finrank (fixedVectors (ρ p) (U p))`, and both factors are one by clause 8.

Clause 10 is proved in the same way from clause 10 of the factorization statement, with `Ebad'`
in place of `Ebad`, local values `twistedDistribution (μp p) (ρ p) (hρ p) (A p)`, the scalar
`c' * operatorTrace (σf ∘L Ainf)` and the relation `Q` for the compression of `R(f) ∘ I_Θ`. For
`p ∉ Ebad'` the map `A p` fixes the `U p`-fixed vectors, so the first part of `unitTwistedTrace`
gives the twisted unit trace `μp p (U p) * finrank (fixedVectors (ρ p) (U p))`, which is one by
clause 8, as `Ebad ⊆ Ebad'`.

## Use and provenance

The statement is internal; it is not taken from a source. Its origin is the separation of Hecke
eigenvalues in Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (Annals of Mathematics Studies 120, 1989), Chapter 1, §6.3, printed pp. 55–57: there a
trace identity between sums over cuspidal representations is used for test functions whose
components at a varying finite set of unramified places are arbitrary spherical functions, and
each representation contributes the product of the scalars by which these spherical functions
act on its spherical vectors. In a sum over the irreducible summands of the cuspidal space the
exceptional set of the factorization statement varies with the summand, while the comparison
needs one fixed set `B` outside which the tests vary. Clauses 9 and 10 give each summand one
coefficient for all such tests, with `x p` the scalar of the spherical function at `p`. Two
results give a hypothesis of this shape. The second part of `unitTwistedTrace` says that a test
in the Hecke corner of `U p` acting on the `U p`-fixed vectors by a scalar `a` has twisted trace
`a * μp p (U p)⁻¹` times the twisted trace of `1_p`. For an external tensor product of
admissible representations of finitely many groups, `externalSphericalTraceWeights` (module
`Langlands.BaseChange.ExternalSphericalTraceWeights`) says that the twisted trace of a pure
tensor of corner tests acting by scalars is the product of the scalars times the twisted trace
of the pure tensor of the normalized corner units. This module does not carry out the sum over
the summands and does not construct the scalars `x p`.
