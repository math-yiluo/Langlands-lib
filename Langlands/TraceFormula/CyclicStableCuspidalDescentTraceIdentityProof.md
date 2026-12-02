# Proof of the weak descent of a stable cusp with a trace identity at a place with one place above

Module `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityProof`, namespace
`Langlands.TraceFormula`. The theorem

- `Langlands.TraceFormula.cyclicStableCuspidalDescentTraceIdentity.{uF, uE, uV, uW}`

proves `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement.{uF, uE, uV, uW}`
at all four universe parameters, with no hypothesis beyond those of the statement.
[Statement](CyclicStableCuspidalDescentTraceIdentityStatement.md)

In words: let `E/F` be a cyclic extension of number fields of any degree `l` with generator `σ`,
in which every infinite place of `F` splits completely. Let `v` be a finite place of `F` with
only one place `w` of `E` above it, and let `v₁ ≠ v₂` be finite places of `F` that split
completely in `E`. Let `Π` be a `σ`-stable cuspidal automorphic representation of
`GL_{r+1}(𝔸_E)` with unitary central character. Its components above `v₁` and `v₂` are
supercuspidal, and `Π_w` is irreducible and admissible. Then `Π` is a weak base change of a
cuspidal `π` of `GL_{r+1}(𝔸_F)` with unitary central character, and there are a
`σ`-intertwiner `A` of `Π_w` and a constant `c ≠ 0` with
`tr (Π_w(φ) ∘ A) = c · tr π_v(f)`. This holds for every Haar pair and every concordant pair
`(φ, f)` with `φ` supported in the `σ`-regular set, `f` supported in the regular semisimple set
and `det g` a norm wherever `f g ≠ 0`.

## Lean proof

The proof is one application of the reduction
`cyclicStableCuspidalDescentTraceIdentity_of_reduction`, which proves
`CyclicStableCuspidalDescentTraceIdentityReductionStatement`. That statement derives the target
from three premises. Each premise is discharged by a Library theorem at the universes the
reduction requires.
[Reduction proof](CyclicStableCuspidalDescentTraceIdentityReduction.md)

1. **Spectral comparison at `v`.** `cyclicStableCuspidalSpectralComparison` proves
   `CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}`. For the given `Π`, it
   provides a finite family `S_i` of cuspidal representations of `GL_{r+1}(𝔸_F)` of which
   `Π` is a weak base change, a `σ`-intertwiner `A` of `Π_w`, coefficients `a_i` and fixed
   Haar measures. For these, the twisted trace of `Π_w` is the weighted sum of the traces of
   the components `π_{i,v}` on regular concordant pairs with norm determinants.
   [Spectral comparison proof](CyclicStableCuspidalSpectralComparisonProof.md)
2. **Equal traces across a weak base change fibre.** The theorem
   `weakBaseChangeFiberNormTraceReduction` proves
   `CyclicCuspidalFiberStatement.{uF, uE, uV, uV} →
   WeakBaseChangeFiberNormTraceStatement.{uF, uE, uV, uW}`. It is applied to the cyclic
   cuspidal fibre theorem `cyclicCuspidalFiber` at `{uF, uE, uV, uV}`. The result is
   `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement.{uF, uE, uV, uW}`:
   two cuspidal representations of `GL_{r+1}(𝔸_F)` with the same weak base change have equal
   local traces on test functions whose support has norm determinants.
   [Fibre trace reduction](../Automorphic/Unramified/WeakBaseChangeFiberNormTraceReduction.md),
   [Fibre theorem](../Automorphic/Unramified/CyclicCuspidalFiberProof.md)
3. **Twisted trace nonvanishing.** `Langlands.BaseChange.twistedTraceRegularNonvanishing`
   proves `TwistedTraceRegularNonvanishingStatement` at every universe; it is used at
   `{uF, max uF uE, uE}`, the universes the reduction requires. Applied to the component of `Π`
   at `w`, viewed as a representation of `GL_{r+1}(F_v ⊗_F E)`, it gives a test function
   supported in the `σ`-regular set on which its twisted trace with `A` is nonzero.
   [Nonvanishing](../BaseChange/TwistedTraceRegularNonvanishing.md)

Inside the reduction, the nonvanishing test selects a member `S_{i₀}` of the family and the
fibre equality collapses the weighted sum to `c · tr π_{i₀,v}(f)` with `c = Σ_i a_i ≠ 0`. The
identity then extends from the fixed Haar measures to all Haar pairs by scaling. The descent `π`
is `S_{i₀}`.

## Noncircularity

The proof does not use `SigmaDiscreteDescentStatement`, `SigmaDiscreteRegularDescentStatement`,
`CuspidalSigmaLiftExistenceStatement`, `CuspidalSigmaLiftConductorStatement`,
`LocalCyclicBaseChangeStatement`, a cyclic stable descent result of Arthur–Clozel Chapter 3
(`CyclicStableDescentStatement`, `CyclicPrimeStableCuspidalDescentStatement`) or the local
Langlands correspondence. This was checked by traversing every constant reachable from
`cyclicStableCuspidalDescentTraceIdentity` through types and values, theorem and opaque bodies
included, about 356,000 constants. No reached name contains any of these statement names, and no
name contains `LocalLanglands` or `LanglandsCorrespondence`. The only reached names containing
`CyclicStableDescent` are three degree-one transport lemmas in the namespace
`Langlands.Automorphic.Unramified.CyclicStableDescentReduction`:
`eigenvalues_congr_place`, `ramificationIdx_eq_one_of_finrank_eq_one` and
`isWeakBaseChangeOf_arithmeticComap_of_finrank_eq_one`, together with the auxiliary proof
constant `ramificationIdx_eq_one_of_finrank_eq_one._proof_1_1` that Lean generates for the
second. They are in the traversed closure, so they reach none of the excluded statements either.

## Provenance

The theorem is the comparison step in the proof of Theorem 6.2(b) in Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (Annals of Mathematics
Studies 120, 1989), Chapter 1, §6.3(b), printed pp. 54–57. Identity (6.5) on p. 57 is the
spectral comparison. Chapter 3, Theorem 3.1 (printed p. 201) describes the fibre of weak base
change, whose members have equal characters on elements with norm determinants. A twisted
character that is nonzero on regular elements then gives the nonzero constant. Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle* (Mém. SMF
124, 2011), II.6.16–II.6.17, printed pp. 131–132, follows the same pattern in positive
characteristic. The Lean proof is the characteristic-zero argument of Arthur–Clozel, assembled
from the three Library theorems above.
