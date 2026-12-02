# Descent of a stable cusp at two non-split places from local matching

`Langlands.TraceFormula.cyclicStableCuspidalDescentAtNonsplitPlacesReduction` proves
`CyclicStableCuspidalDescentAtNonsplitPlacesReductionStatement.{u, uV, uW}`. The two number
fields lie in universe `u`, and the lower and upper spectral presentations may lie in
independent universes `uV` and `uW`. The premise supplies matching cusp forms for a
Galois-stable supercuspidal representation over a cyclic extension of local fields. The
conclusion is the existence of a cuspidal realization with unitary central character of
which the given upper cusp is a weak base change.

## Proof

1. `cuspidalGaloisStableSplitCentreTwist` supplies a real exponent `t` such that twisting the
   upper cusp by the character `‖·‖_E^(it)` on the determinant makes it trivial on the
   split centre and preserves Galois stability. The proof uses `normComp_normPower` to
   identify this character with the norm pullback of `χ = ‖·‖_F^(it)`. The twisted spectral
   presentation remains supercuspidal at both specified places by
   `heckeDeterminantTwistSupercuspidal`.
2. The test family varies over the elliptic norm test pairs at `v`, with the upper functions
   on `GL_(r+1)(F_v ⊗_F E)` and the lower functions on `GL_(r+1)(F_v)`. The comparison fixes
   the Haar measures on these groups. `cyclicScalarPlaceTestChoice_elliptic` uses the local
   matching premise at `v'` for the supercuspidal component read on `GL_(r+1)(F_{v'} ⊗_F E)`.
   It also uses `twistedTraceRegularNonvanishing` to supply the auxiliary regular tests.
3. `cyclicScalarSphericalTraceComparisonDischarge` applies the simple trace formula and its
   twisted form using `generalLinearBaseChangeGlobalMatching`, `fundamentalLemma`, and the
   Euler constituent recovery clause of `cuspidalSpectralRigidity`. The unique-place bridge
   `cyclicBaseChangeSphericalComparisonAt_of_uniquePlace` gives the comparison in the
   arithmetic coordinates at `v`, with the same intertwiner and measures.
4. `HasCuspidalSphericalTraceComparison.to_heckeComparison` puts both expansions over a common
   family of Hecke tests. `cuspidalHeckeTraceAssembly` isolates the Hecke character of the
   twisted cusp and uses `cyclicCuspidalFiber` to enumerate the matching lower classes by
   `Fin k`. Each lower class is cuspidal with unitary central character and has the twisted
   cusp as a weak base change. On each test pair, a weighted sum of the lower local traces
   equals the upper twisted trace.
5. `exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace`, applied with
   `twistedSupercuspidalEllipticNonvanishing`, supplies a supported upper function with
   nonzero trace for the comparison's intertwiner. `exists_isEllipticNormTestPair` supplies
   its lower partner for the same measures. On this pair an empty `Fin k` would give a zero
   sum, so an index yields a descent of the normalized cusp.
6. The proof twists this lower cusp by `χ⁻¹` on the determinant. The inverse character is
   unitary, so the resulting cusp still has unitary central character.
   `heckeDeterminantTwist_isWeakBaseChangeOf` twists its upper weak base change by the norm
   pullback of `χ⁻¹`. This is inverse to the original upper twist, which recovers the
   given upper class.

## Sources

The separation of the two cuspidal trace expansions follows Arthur–Clozel, Chapter I §6.3,
printed pp. 54–57. The proof adapts their split auxiliary places to the two places with a
unique place above them using local cusp-form matching and twisted elliptic nonvanishing.
Retained source `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
[Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*](https://www.math.toronto.edu/arthur/pdf/30.pdf#page=68)

Henniart–Lemaire II.6.3–II.6.6, printed pp. 119–123, give the ordinary and twisted simple
trace comparison for function fields with their test-function and measure conventions. In
II.6.6 their cyclic degree multiplies the twisted cuspidal sum. The proof here uses the
comparison with the Library's measures and the Hecke assembly's resulting coefficients.
Retained source `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
[Henniart and Lemaire, *Changement de base et induction automorphe pour GLₙ en caractéristique non nulle*](https://numdam.org/item/10.24033/msmf.436.pdf#page=131)
