# The cuspidal trace comparison between `GL_n` and a division algebra for restricted tensor products (statement)

The module defines the proposition
`Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement`. It does not
prove it.

The proposition is the global trace identity of Deligne–Kazhdan–Vignéras, §B.1.a, between
`G = GL_n` and the unit group `G' = Aˣ` of a central division algebra `A` of dimension `n²`
over a number field `E`. It is written for restricted tensor products of local test functions.
The algebra `A` is a division algebra at two distinct finite places `p₁`, `p₂` and is split at
every other place, finite and infinite. After a choice of matrix charts of `E_p ⊗ A` at the
split places, of integral subgroups of `G'(E_p)` and of a constant `c > 0`, the statement says
the following. Suppose the components of `f` and `f'` at `p₁`, `p₂` are matching functions with
regular support, the other components of `f'` are those of `f` read through the charts, and the
component of `f` at one further finite place has vanishing constant terms. Then `R'(f')` on
`L²([G'])` and `R(f)` on the whole of `L²([G])` are trace class, and `tr R'(f') = c · tr R(f)`.

The statement differs from the Library's `DivisionAlgebraProductTraceComparisonStatement` (same
directory) in three ways:

- it has a cuspidal factor at an auxiliary place;
- it uses the whole space `L²([G])` instead of the discrete spectrum;
- the constant `c` is not only asserted to exist. A volume identity for product sets
  determines it: `c` is the ratio of the factors that compare `Measure.haar` on `G'(𝔸_E)` and
  on `G(𝔸_E)` with products of local Haar measures. The integral subgroups are the charts'
  preimages of `GL_n(O_p)` at every finite place other than `p₁` and `p₂`.

## Notation from the Library

- `E : Type` is a number field, and `A : Type` carries `[Ring A] [Algebra E A]
  [FiniteDimensional E A] [Algebra.IsCentral E A]` with `Module.finrank E A = n ^ 2`. That `A`
  is a division algebra follows from the division model at `p₁`, as explained in
  `DivisionAlgebraProductTraceComparisonStatement.md`.
- `Gₐ` is a local notation for `FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, the unit
  group scheme of `A`. `GLₙ` is a local notation for
  `GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)`. The module installs local
  instances for `GLₙ`: `IsAffine`, `Smooth`, and the Borel σ-algebra with its `BorelSpace`
  instance on `GeneralLinear n (FiniteCompletion E p)` for every finite place `p`.
- `FiniteCompletion E p` is `E_p`, with ring of integers `O_p = p.adicCompletionIntegers E`.
  `InfiniteAdeleRing E` is `E_∞ = E ⊗ ℝ`.
- `AdelicGroupPoints E G` is `G(𝔸_E)`, `PlaceGroupPoints E G (.inr p)` is `G(E_p)` and
  `InfiniteAdelicGroupPoints E G` is `G(E_∞)`. The projections are `atPlace E G (.inr p)`,
  `x ↦ x_p`, and `infinite E G`, `x ↦ x_∞`. The Borel σ-algebra on `G(E_∞)` is the instance of
  `Langlands/Global/InfiniteAdelicModularCharacter.lean`.
- `localGLEquiv E n (.inr p) : G(E_p) ≃* GL_n(E_p)` and
  `GeneralLinearGroupPoints.infiniteEquiv E n : G(E_∞) ≃* GL_n(E_∞)` identify the points of
  `GLₙ` with invertible matrices. `glIntegralSubgroup E n p` is the subgroup `GL_n(O_p)` of
  `G(E_p)`. `Langlands.GeneralLinearGroup.integralSubgroup (Fin n) O_p` is `GL_n(O_p)` inside
  `GL_n(E_p)`.
- `finiteAlgebraPlaceUnitEquiv E A p : G'(E_p) ≃* (E_p ⊗[E] A)ˣ` and
  `finiteAlgebraInfiniteUnitEquiv E A : G'(E_∞) ≃* (E_∞ ⊗[E] A)ˣ` read the points of `G'` as
  units of `A` over `E_p` and `E_∞`. `IsAdelicInfiniteFactorization F G S φInf φ U f` says that
  `f = φInf ⊗ ⊗_{p ∈ S} φ p ⊗ ⊗_{p ∉ S} 1_{U p}`. These three are defined in
  `Langlands/TraceFormula/DivisionAlgebraProductTraceComparisonStatement.lean`.
- `ArchimedeanGL.SmoothCompactKernel E n` is the space of smooth compactly supported functions on
  `GL_n(E_∞)`, with underlying function `fInf.1.1`. `SchwartzBruhat X` is the space of locally
  constant compactly supported functions on `X`.
- `IsEllipticSupported f` (`Langlands.BaseChange`) says that `f` vanishes off the regular
  elliptic set of `GL_n(F)`. `IsDivisionRegularSupported F D f'` says that `f'` vanishes off the
  regular set of `Dˣ`. `AreMatching μ μ' f f'` (`Langlands.JacquetLanglands.DivisionMatching`)
  says two things, for the measures `μ` on `GL_n(F)` and `μ'` on `Dˣ` and for all associated
  Haar measures on the centralizers:
  - the orbital integrals of `f` vanish at the regular semisimple elements that are not
    elliptic;
  - the orbital integrals of `f` at `γ` and of `f'` at `γ'` agree for every pair of regular
    elements with the same (reduced) characteristic polynomial.
- `HasVanishingConstantTerms f` (`Langlands/BaseChange/CuspForm.lean`) concerns every proper
  standard block parabolic subgroup `P = M U` of `GL_n(F)` (block shape with at least two
  blocks) and every Haar measure on `U`. For each such pair, every function
  `u ↦ f(x u y)` on `U` is integrable with integral `0`.
- `IsUniformlyIntegral E G U` says that every regular function on `G` takes values in `O_p` on
  `U (.inr p)` at almost every finite place `p`. `IsAdelicTestFunction E G h` is the Library's
  notion of a smooth compactly supported test function on `G(𝔸_E)`.
- `canonicalIntegratedAction E G hG h hh` (`DivisionAlgebraSimpleTraceComparisonStatement`) is
  `R(h)` on the canonical `L²([G])`, `[G] = A_G G(E) \ G(𝔸_E)`, for `Measure.haar` on
  `G(𝔸_E)`. `IsTraceClass` and `operatorTrace` are the Library's trace-class predicate and
  trace.

## Statement

Fix `E`, `A`, `n` as above, connected-reductivity witnesses `hD : IsConnectedReductive Gₐ` and
`hG : IsConnectedReductive GLₙ`, and finite places `p₁ ≠ p₂` of `E`.

**Division models.** For `j = 1, 2` let `Δ_j : Type` be a central division algebra over
`E_{p_j}` (`[DivisionRing Δ_j] [Algebra E_{p_j} Δ_j] [FiniteDimensional E_{p_j} Δ_j]
[Algebra.IsCentral E_{p_j} Δ_j]`). Give `Δ_j` its module topology
(`[TopologicalSpace Δ_j] [IsModuleTopology E_{p_j} Δ_j]`), and let
`t_j : E_{p_j} ⊗[E] A ≃ₐ[E_{p_j}] Δ_j` be an algebra isomorphism. `Δ_jˣ` carries the units
topology and its Borel σ-algebra.

**Measures.** `μ_j` is an arbitrary Haar measure on `GL_n(E_{p_j})`, and `μ'_j` is an arbitrary
Haar measure on `Δ_jˣ`, `j = 1, 2`.

**Hypotheses.**

1. For every finite place `p ≠ p₁, p₂` there is an `E_p`-algebra isomorphism
   `E_p ⊗[E] A ≃ M_n(E_p)`.
2. There is an `E_∞`-algebra isomorphism `E_∞ ⊗[E] A ≃ M_n(E_∞)`.

**Conclusion.** There exist the following data:

- for every finite place `p ≠ p₁, p₂`, an `E_p`-algebra isomorphism
  `s p : E_p ⊗[E] A ≃ M_n(E_p)`;
- an `E_∞`-algebra isomorphism `sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)`;
- a subgroup `U' i` of `G'(E_i)` for every place `i`;
- a real number `c`.

They satisfy:

1. `0 < c`;
2. the family `U'` is uniformly integral (`IsUniformlyIntegral E Gₐ U'`);
3. for every `x ∈ G'(𝔸_E)`, `x_p ∈ U' p` for all but finitely many finite places `p`;
4. `U' p` is open and compact in `G'(E_p)` for every finite place `p`;
5. for every finite place `p ≠ p₁, p₂`, `U' p = {x ∈ G'(E_p) : s p (x) ∈ GL_n(O_p)}`. Here `x`
   is read in `(E_p ⊗[E] A)ˣ` through `finiteAlgebraPlaceUnitEquiv` and sent to `GL_n(E_p)` by
   `s p`.
6. (*The constant.*) Take a Haar measure `μinf` on `G(E_∞)` and measurable sets
   `W ⊆ G(E_∞)`, `V_j ⊆ GL_n(E_{p_j})`, `V'_j ⊆ Δ_jˣ` (`j = 1, 2`), with
   `0 < μinf(W), μ_j(V_j), μ'_j(V'_j) < ∞`. Let `B ⊆ G(𝔸_E)` be the set of `y` with
   - `y_∞ ∈ W`,
   - `y_{p_j} ∈ V_j` (read in `GL_n(E_{p_j})` through `localGLEquiv`),
   - `y_p ∈ GL_n(O_p)` for every other finite `p`.

   Let `B' ⊆ G'(𝔸_E)` be the set of `y` with
   - the component at infinity, sent to `G(E_∞)` through `sInf`, in `W`,
   - `t_j(y_{p_j}) ∈ V'_j`,
   - `y_p ∈ U' p` for every other finite `p`.

   Then, with `vol = Measure.haar` on `G(𝔸_E)` and on `G'(𝔸_E)`,

   `c · vol(B) · μ'₁(V'₁) · μ'₂(V'₂) = vol(B') · μ₁(V₁) · μ₂(V₂)`

   (an identity in `ℝ≥0∞`, with `c` entering through `ENNReal.ofReal`).
7. (*The comparison.*) Let `S` be a finite set of finite places with `p₁, p₂ ∈ S`. Take local
   data
   - `fInf ∈ SmoothCompactKernel E n`,
   - `floc p ∈ SchwartzBruhat (GL_n(E_p))` for every finite place `p`,
   - `f'_j ∈ SchwartzBruhat (Δ_jˣ)`, `j = 1, 2`.

   Assume, for `j = 1, 2`:
   - `floc p_j` is supported in the regular elliptic set (`IsEllipticSupported`);
   - `f'_j` is supported in the regular set (`IsDivisionRegularSupported E_{p_j} Δ_j`);
   - `AreMatching μ_j μ'_j (floc p_j) f'_j`.

   Assume moreover that some `u ∈ S` with `u ≠ p₁, p₂` has
   `HasVanishingConstantTerms (floc u)`. Let `φ' p` be functions on `G'(E_p)` (`p` finite) with
   - `φ' p_j (x) = f'_j (t_j (x))` for `x ∈ G'(E_{p_j})`, `j = 1, 2`;
   - `φ' p (x) = floc p (s p (x))` for `p ∈ S`, `p ≠ p₁, p₂` and `x ∈ G'(E_p)`.

   Points are read through `finiteAlgebraPlaceUnitEquiv`, and units are mapped by
   `Units.mapEquiv`. Let `f` on `G(𝔸_E)` and `f'` on `G'(𝔸_E)` satisfy
   - `IsAdelicInfiniteFactorization E GLₙ S (fInf ∘ infiniteEquiv) (p ↦ floc p ∘ localGLEquiv)
     (p ↦ GL_n(O_p)) f`, that is
     `f = fInf ⊗ ⊗_{p ∈ S} floc p ⊗ ⊗_{p ∉ S} 1_{GL_n(O_p)}`;
   - `IsAdelicInfiniteFactorization E Gₐ S (fInf ∘ sInf ∘ finiteAlgebraInfiniteUnitEquiv) φ'
     (p ↦ U' p) f'`, that is `f' = (fInf ∘ sInf) ⊗ ⊗_{p ∈ S} φ' p ⊗ ⊗_{p ∉ S} 1_{U' p}`.

   Then `f` and `f'` are test functions (`IsAdelicTestFunction`). There are witnesses `hf'`,
   `hf` that `f'` and `f` are integrable for `Measure.haar` such that
   `R'(f') = canonicalIntegratedAction E Gₐ hD f' hf'` on `L²([G'])` and
   `R(f) = canonicalIntegratedAction E GLₙ hG f hf` on `L²([G])` are trace class, and

   `operatorTrace R'(f') = c · operatorTrace R(f)`.

### Remarks on the formulation

- *Division models, splitting, topologies.* These hypotheses are those of
  `DivisionAlgebraProductTraceComparisonStatement`, and the remarks in its Markdown apply
  unchanged. In particular, a division model `(Δ_j, t_j)` exists exactly when `E_{p_j} ⊗[E] A`
  is a division algebra.
- *The cuspidal place.* The hypothesis on `u` is written as
  `∀ u ∈ S, u ≠ p₁ → u ≠ p₂ → HasVanishingConstantTerms (floc u) → …`, which says that one such
  place suffices. The place `u` lies in `S`, so it is a place where `f'` has the component
  `floc u ∘ s u`. The condition takes the place of the supercuspidal component at a place
  outside the ramified set `{p₁, p₂}` in DKV §B.1.a. There the supercuspidal component serves to
  make `R(f)` cuspidal, and vanishing constant terms suffice for that (next remark).
- *The full quotient.* Because of the cuspidal factor, `R(f)` maps `L²([G])` into the cuspidal
  spectrum, and so does `R(f)* = R(f*)`. Hence `R(f)` vanishes on the orthogonal complement of the
  cuspidal spectrum, and its trace is the trace on the cuspidal spectrum. No discrete compression
  is needed.
- *The integral subgroups.* Conclusion 5 holds at every finite place `p ≠ p₁, p₂`, not only
  outside an exceptional finite set. So every `S ∋ p₁, p₂` is allowed, and the local functions
  of `f'` outside `S` are the indicators of the subgroups that the charts send to `GL_n(O_p)`.
  The subgroups `U' p₁`, `U' p₂` are constrained only by conclusions 2–4, so any compact open
  subgroups can be chosen at those two places. They enter neither `f'` nor the sets `B'`:
  since `p₁, p₂ ∈ S`, the factorization of `f'` uses the functions `φ' p_j` there, and `B'`
  uses the sets `V'_j` through the division charts `t_j`.
- *The constant.* Conclusion 6 determines `c`: for one choice of `μinf`, `W`, `V_j`, `V'_j` the
  volumes `vol(B)`, `vol(B')` and the four local masses are finite and positive (step 2 below).
  The value of `c` does not depend on `S`, on the test functions or on `μinf`. Indeed
  `vol(B)` and `vol(B')` are formed with the fixed measures `Measure.haar` on the adelic
  groups, and `μinf` enters conclusion 6 only through the condition `0 < μinf(W) < ∞`. In
  step 2 below, replacing `μinf` by `t · μinf` with `t > 0` divides both normalization factors
  `a` and `a'` by `t` and preserves their ratio `c`.
  Replacing `μ₁` by `t · μ₁` multiplies `c` by `t`. This is consistent with the comparison: for
  a fixed `f'₁`, the functions `floc p₁` that match it for `t · μ₁` are those matching it for
  `μ₁`, divided by `t`. The same holds at `p₂`, and inversely for `μ'_j`. The comparison
  `tr R'(f') = c · tr R(f)` therefore has an explicit constant. The sources normalize the
  measures so that no constant appears.

## Why it is true

1. *Charts and integral subgroups.* Choose `s p`, `sInf` and `U'` as in step 1 of
   `DivisionAlgebraProductTraceComparisonStatement.md`:
   - let `Λ ⊆ A` be the `O_E`-span of `Module.finBasis E A`. For almost every finite `p`,
     `Λ_p = O_p ⊗ Λ` is a maximal order of `E_p ⊗[E] A`;
   - at those split places choose `s p` with `s p (Λ_p) = M_n(O_p)`; at the finitely many other
     split places take any isomorphism;
   - put `U' p = (s p)⁻¹(GL_n(O_p))` for `p ≠ p₁, p₂`, the units of a maximal order of `Δ_j` at
     `p_j`, and the whole group at infinity.

   Conclusion 5 then holds by definition. The arguments there for uniform integrality, for
   almost-everywhere integrality of adelic points and for openness and compactness apply
   unchanged, because they use the integral subgroups only at almost every place.
2. *The constant.* Write `G(𝔸_E) = G(E_∞) × G(E_{p₁}) × G(E_{p₂}) × C`, with `C` the restricted
   product over the other finite places and `K = ∏ GL_n(O_p) ⊆ C` its compact open subgroup.
   Define `G'(𝔸_E) = G'(E_∞) × Δ₁ˣ × Δ₂ˣ × C'` and `K' = ∏ U' p` in the same way; the charts
   identify `G'(E_∞)` with `G(E_∞)` and `C'` with `C`, `K'` with `K`. Fix `μinf` and let `ν` be
   the Haar measure on `C` with `ν(K) = 1`. By uniqueness of Haar measure on the product,
   `Measure.haar = a · (μinf × μ₁ × μ₂ × ν)` on `G(𝔸_E)` for some `a > 0`. Likewise
   `Measure.haar = a' · (μinf × μ'₁ × μ'₂ × ν)` on `G'(𝔸_E)` for some `a' > 0`, with `μinf` and
   `ν` transported by the charts. Then `vol(B) = a · μinf(W) μ₁(V₁) μ₂(V₂)` and
   `vol(B') = a' · μinf(W) μ'₁(V'₁) μ'₂(V'₂)`. So `c = a'/a` satisfies conclusion 6. Replacing
   `μinf` by `t · μinf` replaces `a`, `a'` by `a/t`, `a'/t`, so `c` does not depend on `μinf`.
3. *Test functions.* As in step 2 of `DivisionAlgebraProductTraceComparisonStatement.md`, `f`
   and `f'` are test functions. By the factorization, `f` is the adelic tensor of `fInf` with the
   finite tensor `⊗_{p ∈ S} floc p ⊗ ⊗_{p ∉ S} 1_{GL_n(O_p)}` on the finite adelic points.
4. *Reduction to the simple comparison with a cuspidal factor.* The traces are compared by the
   simple trace formulas of DKV §B.1.a for `f'` and `c · f`, in the following form. Both
   operators are trace class, with equal traces, under four conditions:
   - the finite factor of `c · f` has vanishing two-block unipotent integrals at `u`, after
     every left and right translation;
   - the support of `c · f` is regular elliptic at `p₁`;
   - the averages over the positive split centre satisfy the three geometric conditions of the
     Library's `DivisionAlgebraSimpleTraceComparisonStatement`:
     - `f'¹` vanishes at the inseparable classes;
     - the orbital integrals of `f'¹` and of `(c · f)¹` agree at matching rational classes;
     - the orbital integrals of `(c · f)¹` vanish at the regular elliptic classes that do not
       come from `A`.

   For `G = GL_n` this rests on the simple trace formula for tensors with a cuspidal factor, the
   Library's `GeneralLinearTensorSimpleTraceFormulaStatement`. On the division side it rests on
   the compact quotient expansion, `DivisionAlgebraCanonicalTraceExpansionStatement`. Since
   `R(c f) = c R(f)`, this gives the conclusion. The conditions are checked as follows.
   - *Cuspidal factor.* The translate of the finite tensor by finite adelic points `x`, `y` is a
     product of local factors. Along the subgroup at `u` only the factor at `u` varies, as
     `z ↦ floc u (x_u z y_u)`. The two-block unipotent subgroups for `p + q = n`, `p, q > 0`, are
     the unipotent radicals of the standard parabolic subgroups with two blocks. An additive
     Haar measure on `M_{p×q}(E_u)`, pushed forward to such a subgroup, is a Haar measure on it.
     So `HasVanishingConstantTerms (floc u)` gives the vanishing.
   - *Support at `p₁`.* If `f(g) ≠ 0` then `floc p₁ (g_{p₁}) ≠ 0`, so `g_{p₁}` is regular
     elliptic. The support of the locally constant `floc p₁` is closed, so this holds on the
     closed support of `f` too.
   - *No inseparable classes for `f'`; classes that do not transfer.* These are checked as in
     step 3 of `DivisionAlgebraProductTraceComparisonStatement.md`:
     - the component at `p₁` of an element of `G'(𝔸_E)` conjugate, up to the positive split
       centre, to a rational element with inseparable reduced characteristic polynomial is not
       regular, so `f'₁` vanishes there;
     - a regular elliptic `r ∈ GL_n(E)` whose characteristic polynomial does not occur in `A` is
       not elliptic at `p₁` or at `p₂` (Platonov–Rapinchuk §1.5.1). There `floc p_j` has
       vanishing orbital integrals, because `floc p_j` is supported in the elliptic set. The
       orbital integral of `f¹` at `r` is an integral over the positive split centre of
       orbital integrals of central translates of `f` (see the next item). Each of these has
       the vanishing local factor at `p_j`, since the translation changes only the
       archimedean factor.
   - *Matching of global orbital integrals.* Let `r ∈ GL_n(E)` be regular elliptic and `r' ∈ Aˣ`
     with the same characteristic polynomial `P`, and let `T ≅ T'` be their centralizers, both
     isomorphic to `(E[X]/P)ˣ`. Use the local measures of step 2: `μinf`, `μ_j`, and at the
     other finite places `μ_p` with `μ_p(GL_n(O_p)) = 1`; on `G'` use `μ'_j` and the transports
     of the others. Take local Haar measures on the centralizers that correspond under the local
     isomorphisms, with the integral points of the centralizer of measure `1` at almost every
     place.

     The global orbital integrals of product functions for product measures are then products of
     local orbital integrals, with local factor `1` at almost every place (Getz–Hahn,
     Lemma 17.8.3). The local factors agree at every place:
     - at `p_j` by `AreMatching`;
     - at the other places because the local factor of `f'` is that of `f` read through an
       algebra isomorphism. That isomorphism sends `r'` to a conjugate of `r`, since both have
       the separable characteristic polynomial `P`.

     So, for local centralizer measures that correspond in this way, the orbital integrals of
     `f` at `r` and of `f'` at `r'`, formed with the product measures on the groups and on the
     centralizers, are equal.

     *Central translates.* The operators `R(f)`, `R'(f')` live on the quotients by the positive
     split centres, so the condition to check concerns the averages `f¹`, `f'¹`
     (`canonicalNormOneAverage`), not `f` and `f'` at the class of `r`. The positive split
     centre `A_G` of `G` is the group of positive real scalars in `E_∞ˣ`, the centre of
     `GL_n(E_∞)`, and `A_{G'}` is the same group of scalars in `(E_∞ ⊗[E] A)ˣ`. The chart
     `sInf` is `E_∞`-linear, so it carries `z' ∈ A_{G'}` to the same scalar `z ∈ A_G`. For
     such `z`, `z'` the translates `f_z = f(z ·)` and `f'_{z'} = f'(z' ·)` are again product
     functions: the archimedean factors become `fInf(z ·)` and `fInf(z ·) ∘ sInf`, and the
     finite factors are unchanged. The argument above applies to them (at infinity the chart
     sends `z' r'` to a conjugate of `z r`). So the product-measure orbital integrals of `f_z`
     at `r` and of `f'_{z'}` at `r'` are equal, for every `z`.

     *Passage to the norm-one groups.* One has `G(𝔸_E) = A_G × G(𝔸_E)¹` and
     `T(𝔸_E) = A_G × T(𝔸_E)¹`, where `T(𝔸_E)¹ = T(𝔸_E) ∩ G(𝔸_E)¹` is the centralizer of `r`
     in `G(𝔸_E)¹`; hence `T(𝔸_E)¹ \ G(𝔸_E)¹ = T(𝔸_E) \ G(𝔸_E)`. The same holds for `G'`.
     The isomorphism `T(𝔸_E) ≅ T'(𝔸_E)` (both are `(𝔸_E ⊗ E[X]/P)ˣ`) carries `A_G` to
     `A_{G'}`, rational points to rational points, and `T(𝔸_E)¹` to `T'(𝔸_E)¹`: on the
     centralizers both `|det|` and `|Nrd|` are the idele norm of `E[X]/P`.

     Fix one Haar measure `dz` on `A_G`, transported to `A_{G'}`. The measures on the positive
     split centres used in `f¹` and `f'¹` are `κ · dz` and `κ' · dz` for some `κ, κ' > 0`.
     By their definition, `Measure.haar` on `G(𝔸_E)` is `κ · (dz ⊗ Measure.haar)` on
     `A_G × G(𝔸_E)¹`, and likewise with `κ'` on `G'`. Let `μC` be a Haar measure on `T(𝔸_E)¹`
     and `μD` its transport to `T'(𝔸_E)¹`. They give the rational points the same covolume,
     and every pair of centralizer measures of equal covolume arises in this way. The
     measures `dz ⊗ μC` on `T(𝔸_E)` and `dz ⊗ μD` on `T'(𝔸_E)` correspond. For a function `h`
     on `G(𝔸_E)`, the orbital integral at `r` of its restriction to `G(𝔸_E)¹`, for
     `Measure.haar` on `G(𝔸_E)¹` and `μC`, is the orbital integral of `h` over
     `T(𝔸_E) \ G(𝔸_E)` for `dz ⊗ Measure.haar` and `dz ⊗ μC`. Since
     `dz ⊗ Measure.haar = κ⁻¹ a · (product measure)`, it is `κ⁻¹ a` times the product-measure
     orbital integral of `h` formed with `dz ⊗ μC`. Applied to `h = f_z` and, on `G'`, to
     `f'_{z'}`, this and the equality of the product-measure orbital integrals give, for
     every `z`,

     `κ' a'⁻¹ · O_{r'}(f'_{z'} |_{G'(𝔸_E)¹}) = κ a⁻¹ · O_r(f_z |_{G(𝔸_E)¹})`,

     where `O` denotes the orbital integrals on the norm-one groups for `μD` and `μC`.

     *Integration over the centre.* By definition `f¹ = κ ∫ f_z |_{G(𝔸_E)¹} dz` and
     `f'¹ = κ' ∫ f'_{z'} |_{G'(𝔸_E)¹} dz`. Integrating the last identity against `dz` and
     exchanging the integrals (the functions are continuous with compact support) gives

     `O_{r'}(f'¹) = κ' ∫ O_{r'}(f'_{z'}) dz = (a'/a) · κ ∫ O_r(f_z) dz = (a'/a) · O_r(f¹)`.

     With `c = a'/a` this says that the orbital integral of `f'¹` at `r'` equals that of
     `(c · f)¹` at `r` for centralizer measures of equal covolume: the matching condition for
     `f'` and `c · f`. The factors `κ`, `κ'` cancel, and the integration over the centre
     cannot be omitted: the orbital integrals of `f` and `f'` at the single classes of `r`,
     `r'` do not determine those of the averages.

## Sources and provenance

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
  Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*
  (1984), registered `bdkv-1984-representations-local-field` (printed page = PDF page − 4),
  §B.1.a, printed p. 78. For `G = GL(n, F)` and `G' = GL(m, D)`, the functions `φ`, `φ'` lie in
  the Hecke algebras of `L²(G, ω)` and satisfy four conditions:
  - their local components are equal outside the finite set `S` of places where `D` ramifies;
  - they have a supercuspidal component at one place outside `S`;
  - they have components supported in the regular elliptic elements at a place of `S`;
  - the orbital integrals of `φ_S` are equal to the extension by `0` of those of `φ'_S`.

  Then `trace ρ(φ) = trace ρ'(φ')` for compatible measures on `G(𝔸)`, `G'(𝔸)` and on the
  centralizers.
- Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*
  (1989), registered `arthur-clozel-1989-base-change`, Chapter 1, §4, printed pp. 42–44. The
  global argument uses product functions whose local components are associated at every place
  and are unit elements of the Hecke algebras at almost all places. The global orbital
  integrals are products of local ones.
- Getz–Hahn, *An introduction to automorphic representations* (2024), registered
  `getz-hahn-2024-automorphic-representations`:
  - §17.8, Lemma 17.8.3 (printed p. 464; the setting on p. 463): global orbital integrals of
    product functions are products of local orbital integrals for product measures, with local
    factor `1` at almost all places;
  - Theorem 9.1.2 (printed p. 241): the trace class property on the cuspidal subspace;
  - Corollary 18.4.1 (printed p. 485): the simple trace formula for test functions with cuspidal
    image, with its normalization of the centralizer measures.
- Platonov–Rapinchuk, *Algebraic groups and number theory* (1994), registered
  `platonov-rapinchuk-1994-algebraic-groups-number-theory`, §1.5.1, printed p. 38: the criterion
  for a field extension of degree `n` to be a maximal subfield of a division algebra of index
  `n` over a number field.

This is derived content. The proposition combines the comparison of the simple trace formulas
with a cuspidal factor (DKV §B.1.a) with the passage from local to global matching for
restricted tensor products. It relates to the sources as follows.

- *Product test functions.* The sources take factorizable functions in the Hecke algebras with a
  fixed central character. Here:
  - the archimedean factor is an arbitrary smooth compactly supported function on `GL_n(E_∞)`;
  - the finite factors are arbitrary locally constant compactly supported functions;
  - the quotient is the canonical `A_G G(E) \ G(𝔸_E)` of the Library, without central
    character.
- *Cuspidal factor.* The supercuspidal component of §B.1.a is replaced by the weaker condition of
  vanishing constant terms (`HasVanishingConstantTerms`). It is the hypothesis under which the
  simple trace formula of Getz–Hahn, Corollary 18.4.1, applies, through the cuspidal image of
  `R(f)`.
- *Matching.* Deligne–Kazhdan–Vignéras ask for equal local components outside the ramified
  places. Here equality is expressed through the algebra isomorphisms `s p`, `sInf`, which are
  part of the conclusion together with the integral subgroups `U' p` they determine. At the two
  ramified places the local hypothesis is `AreMatching`, as in
  `DivisionAlgebraProductTraceComparisonStatement`.
- *The constant `c`.* The sources normalize the measures so that no constant appears. Here the
  adelic operators are formed with `Measure.haar`, and `c` is the ratio of the factors that
  compare `Measure.haar` with products of local measures. Conclusion 6 makes this ratio explicit
  through the volumes of product sets, so that the constant can be computed from the measures
  alone.
