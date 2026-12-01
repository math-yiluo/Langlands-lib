# Proof of the cuspidal trace comparison between `GL_n` and a division algebra for restricted tensor products

The theorem `Langlands.TraceFormula.divisionAlgebraCuspidalProductTraceComparison` proves
`DivisionAlgebraCuspidalProductTraceComparisonStatement` (module
`DivisionAlgebraCuspidalProductTraceComparisonStatement`). That statement adapts the global
trace identity of Deligne–Kazhdan–Vignéras 1984, §B.1.a (printed p. 78), between `G = GL_n`
and the unit group `D = Aˣ` of a central division algebra `A` of dimension `n²` over a number
field. It specializes that identity to two designated finite places with division charts and
changes its normalization to the quotients by the positive split centre. In detail:

- *Places.* Deligne–Kazhdan–Vignéras work with the finite set `S` of places where the division
  algebra ramifies, and their functions have equal local components outside `S`. Here `p₁ ≠ p₂`
  are two designated finite places at which the completion of `A` is identified with a central
  division algebra `Δ_j` over `F_{p_j}` (the division charts `t_j`), and `A` is split at every
  other place, finite or infinite. When `n > 1`, `p₁` and `p₂` are exactly the ramified places
  of `A`. The statement also allows `n = 1`: then `A` is the ground field, each `Δ_j` is the
  completion `F_{p_j}`, and no place ramifies.
  At the places other than `p₁`, `p₂`, the components of the division-side function are those
  of the split-side function read through matrix charts of the completions of `A`. Outside a
  finite set of places they are the indicators of the charts' preimages of `GL_n(O_p)`, while
  the split-side components are the indicators of `GL_n(O_p)`.
- *The two division places.* Deligne–Kazhdan–Vignéras ask for a component supported in the
  regular elliptic set at one place of `S`, and for the orbital integrals of `φ_S` to be the
  extension by `0` of those of `φ'_S`. Here, at both `p₁` and `p₂`, the split-side component is
  supported in the elliptic set, the division-side component is supported in the regular set,
  and the two components are matching functions.
- *The cuspidal factor.* The simple trace formula of Deligne–Kazhdan–Vignéras is stated for
  supercuspidal global functions in the sense of §A.1.b (printed pp. 42–43): their integrals
  `∫_{N(𝔸)} f(x n y) dn` along the unipotent radical `N` of every proper rational parabolic
  subgroup vanish for all `x`, `y`. This holds as soon as one local component satisfies the
  corresponding local condition, for example when it is a coefficient of a supercuspidal
  representation. Here the split-side component `floc u` at a further finite place `u` satisfies
  that local condition: `HasVanishingConstantTerms (floc u)` says that its integrals
  `∫_N floc u (x n y) dn` along the unipotent radicals of the proper standard block parabolic
  subgroups of `GL_n(F_u)` vanish for all `x`, `y`. The trace on the split side is taken on the
  whole of `L²([GL_n])`.
- *Normalization.* Deligne–Kazhdan–Vignéras fix a central character and compatible measures on
  `G(𝔸)`, `D(𝔸)` and the centralizers (§A.1.a, printed pp. 41–42), so that no constant appears.
  Here both automorphic quotients are the canonical quotients by the positive split centre, the
  adelic operators are formed with `Measure.haar` on each adelic group, and the local Haar
  measures at `p₁` and `p₂` are chosen independently. The conclusion has an explicit scalar
  `c = k⁻¹`, fixed by the identity between the Haar volumes of corresponding product sets.

The passage from local matching at `p₁`, `p₂` to equality of global orbital integrals uses the
factorization of orbital integrals of product functions into local orbital integrals
(Deligne–Kazhdan–Vignéras 1984, §A.1.c, printed p. 44; Getz–Hahn 2024, Lemma 17.8.3, printed
pp. 463–464). The comparisons through the split charts away from `p₁`, `p₂`, the calculation of
the Haar scale `k` and the volume identity for product sets
(`DivisionAlgebraCuspidalProductTraceComparisonReduction.md`) are derived in the Library for
this setting. They are not taken from the sources.

## Proof

The theorem applies `divisionAlgebraCuspidalProductTraceComparison_of_prerequisites` (module
`DivisionAlgebraCuspidalProductTraceComparisonReduction`). That theorem derives the statement
from two others:

- `DivisionAlgebraCuspidalSimpleTraceComparisonStatement`, the simple trace comparison for a
  finite sum of tensors with a cuspidal factor, under matching of the rational orbital terms.
  It is proved by `divisionAlgebraCuspidalSimpleTraceComparison` (module
  `DivisionAlgebraCuspidalSimpleTraceComparisonProof`).
- `DivisionAlgebraRestrictedTestRegularityStatement`, the regularity of restricted product
  tests on the adelic units of a finite-dimensional algebra. It is proved by
  `divisionAlgebraRestrictedTestRegularity` (module `DivisionAlgebraRestrictedTestRegularity`).

`DivisionAlgebraCuspidalProductTraceComparisonReduction.md` describes the derivation: the
choice of split charts with integral levels, the volume identity that fixes the constant, and
the application of the simple comparison to a single tensor.
