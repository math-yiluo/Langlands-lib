# The reduction statement from the trace identity at the second non-split place

The module proves

`cyclicRegularInductionAtNonsplitPlacesReduction_of_traceIdentity :
  CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW} →
    CyclicRegularInductionAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW}`.

So the trace identity at `v₁`, together with the elliptic test functions at `v₁`, gives cyclic
automorphic induction at two non-split supercuspidal places, under the fundamental lemma, the
matching cusp forms and the nonvanishing `κ`-lift. The proof adapts the elliptic-test nonvanishing
argument of Henniart and Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)* (1995), §8.12, printed p. 178, to the finite spectral sum for the fixed cuspidal class.

## Proof

Assume the four local statements and the hypotheses of the target for `E/F`, `σ`, `l`, `v₀`,
`w₀`, `v₁`, `w₁`, `m`, `T`, `P`.

1. **A supercuspidal presentation at `w₁`.** The class of `T` has a supercuspidal component at
   `w₁`. By `CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff` some
   presentation `P₁` of `T` itself has a supercuspidal component `τ` at `w₁`. By
   `LocalRealization.isSupercuspidal_iff_representation`, `τ` is irreducible and
   `GeneralLinear.IsSupercuspidal`, in particular admissible.
2. **The rank.** Put `r = (m + 1) l − 1`, so `r + 1 = (m + 1) l` because `l` is prime and so
   positive.
3. **The trace identity.** The trace identity statement, applied to `P₁` and `r` with the
   irreducibility and admissibility of `τ` from step 1, gives `κ`,
   `b`, `e₀` at `v₁`, and for every pair of Haar measures the data `a₀ ≠ 0`, `Ξ`, `D`, `A`, `c`
   and the identity on matching pairs for which the support on the `F`-side is regular elliptic
   and the image of the support on the `E`-side under `restrictionEmbedding b (m + 1)` is regular
   elliptic.
4. **The local field data.** `F_{v₁}` has characteristic zero because `F` embeds in it.
   `Langlands.Automorphic.Unramified.isCyclicAlgebra_uniquePlace` presents `E_{w₁}` as a cyclic
   algebra over `F_{v₁}` for `σ₁` of degree `[E : F] = l`. This gives finite dimensionality.
   `E_{w₁}` has the module topology over `F_{v₁}` (`Langlands.BaseChange.isModuleTopology_adicCompletion`).
5. **The elliptic test functions.** Take the Haar measures `μG = Measure.haar` on
   `GL_{(m+1)l}(F_{v₁})` and `μH = Measure.haar` on `GL_{m+1}(E_{w₁})`.
   `CyclicInductionSupercuspidalEllipticTestStatement` with `d = l` and rank `m + 1`, applied to
   `κ`, `b`, `e₀` and `τ`, gives `φ`, `f` and `a ≠ 0` with the following properties:
   - `φ` is supported in the regular elliptic set;
   - the image of the support of `f` under `restrictionEmbedding b (m + 1)` is regular
     elliptic;
   - `φ` and `f` have matching `κ`-orbital integrals;
   - `tr (τ ∘ σ₁^j)(f) = a` for every `j < l`.
6. **Admissibility of the conjugates.** Each `τ ∘ σ₁^j` is admissible: `entrywiseAutContinuous`
   makes the entrywise action of `σ₁^j` an automorphism of topological groups, and
   `isAdmissible_comp_continuousMulEquiv` transports admissibility along it.
7. **Nonvanishing.** The trace identity of step 3 at `(φ, f)` reads
   `∑_{i : Fin k} c i · tr (π_i(φ) ∘ A i) = a₀ · l · a`. The right side is not zero, so `k ≠ 0`.
   `Ξ 0` is a cuspidal operator realization of `GL_{r+1}` over `F` whose class is weakly
   induced from the class of `T`, which is the conclusion.

## Dependencies

`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesReductionStatement`,
`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement`,
`Langlands.Automorphic.SupercuspidalComponentRepresentation`,
`Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers` (`entrywiseAutContinuous`) and
`Langlands.Representation.CuspidalSupport.GroupTransport`
(`isAdmissible_comp_continuousMulEquiv`).
