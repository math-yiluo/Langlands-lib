# Proof of the elliptic twisted trace identity at a non-split place

Module `Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityProof`, namespace
`Langlands.TraceFormula`.

`cyclicBaseChangeEllipticTraceIdentity` proves
`CyclicBaseChangeEllipticTraceIdentityStatement.{uF, uE, uV, uW}`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityStatement.lean`) with all four
universe parameters free. Let `E/F` be a cyclic extension of number fields of prime degree `l`,
unramified at the infinite places. Let `S` be a cuspidal realization of `GL_{r+1}` over `F` with
unitary central character, and `T` a cuspidal realization over `E` that is a weak base change of
`S`. Let `v ≠ v'` be finite places of `F`, each with a single place `w`, `w'` of `E` above it,
where the components of `T` are supercuspidal. Then for every presentation of `S` whose
component at `v` is irreducible and admissible, there are a `σ`-intertwiner `A` of `T_w` and a
constant `c ≠ 0` with `tr(T_w(φ) ∘ A) = c · tr S_v(f)`. This holds for all Haar measures and all
concordant pairs `(φ, f)` with `φ` supported in the `σ`-elliptic set, `f` in the regular
elliptic set, and `det g` a norm wherever `f g ≠ 0`.

The module contains this one theorem. Its proof is a term that combines Library theorems.

## The proof

The proof applies `cyclicBaseChangeEllipticTraceIdentity_of_splitCentreComparison`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityOfSplitCentreComparison.lean`)
at the universes `(u, uE, uV, uW, uI, uJ) = (uF, uE, uV, uW, uF, uF)`. That theorem derives the
identity from three inputs about number fields in the single universe `uF`. It first passes
from independent universes of `F` and `E` to one universe. Then it twists `S` and `T` by
compatible powers `|det|^s` to make them trivial on their positive split centres, and
deduces the local conclusion from a spherical trace comparison at `v`. The three inputs are
supplied as follows.

1. *Cyclic cuspidal fibre.* `CyclicCuspidalFiberStatement.{uF, uF, uV, uV}` is supplied by
   `cyclicCuspidalFiber`
   (`Langlands/Automorphic/Unramified/CyclicCuspidalFiberProof.lean`). Two cuspidal
   representations over `F` whose unramified Satake parameters have equal residue-degree
   powers at almost all places differ by a twist by a character trivial on norms from `E`
   (Arthur–Clozel 1989, Chapter III, Theorem 3.1).
2. *Elliptic nonvanishing.* `TwistedSupercuspidalEllipticNonvanishingStatement.{uF, uF, uF}` is
   supplied by `twistedSupercuspidalEllipticNonvanishing`
   (`Langlands/BaseChange/TwistedSupercuspidalEllipticNonvanishing.lean`). The twisted character
   of a `σ`-stable irreducible supercuspidal representation does not vanish on all test
   functions supported in the `σ`-elliptic set (Arthur–Clozel 1989, Chapter 1, Lemma 2.12(i)).
3. *Spherical comparison producer.*
   `CyclicBaseChangeSplitCentreComparisonProducerStatement.{uF, uV, uW, uF, uF}` is supplied by
   `cyclicBaseChangeSplitCentreComparisonProducer.{uF, uV, uW}`
   (`Langlands/TraceFormula/CyclicBaseChangeSplitCentreComparisonProducer.lean`). That theorem
   proves the producer statement from six premises, all supplied by Library theorems:
   - `GeneralLinearBaseChangeGlobalMatchingStatement.{uF}`, by
     `generalLinearBaseChangeGlobalMatching`
     (`Langlands/TraceFormula/GeneralLinearBaseChangeGlobalMatchingProof.lean`). For restricted
     tensor products `φ` and `f` of concordant local functions, let `φ¹` and `f¹` be their
     averages over the positive real points of a central split torus, functions on the
     norm-one groups. There is a constant `c > 0` with two properties. First, the twisted
     orbital integral of `φ¹` at a rational norm-one point `r` is `c` times the orbital
     integral of `f¹` at a rational norm-one point `q` associated with it, whenever the norm
     of `r` is regular elliptic at a finite place of `E` or `q` is regular elliptic at a
     finite place of `F`. Second, the orbital integral of `f¹` vanishes at every rational
     norm-one point `q` that is regular elliptic at a finite place of `F` and is associated
     with no norm. The base-place comparison used here applies both with `q` regular elliptic
     at `v` (Arthur–Clozel 1989, Chapter 1, §4, (4.4)–(4.6)).
   - `FundamentalLemmaStatement.{uF, uF}`, by `fundamentalLemma`
     (`Langlands/BaseChange/FundamentalLemma.lean`). This is the fundamental lemma for
     unramified base change of spherical functions (Henniart–Lemaire 2011, I.1.1–I.1.3;
     Arthur–Clozel 1989, Chapter 1, Proposition 4.9 for the unit elements).
   - `CuspidalEulerConstituentRecoveryStatement` in the universes `(uF, uF)` and `(uF, uW)`, by
     the third component of `cuspidalSpectralRigidity.{uF, uF}` and of
     `cuspidalSpectralRigidity.{uF, uW}`
     (`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityProof.lean`). This is the
     recovery of cuspidal constituents from their Euler factors at almost all places
     (Jacquet–Shalika 1981, Theorem 4.4).
   - `TwistedSupercuspidalCuspFormMatchingStatement.{uF, uF, uF}`, by
     `twistedSupercuspidalCuspFormMatching`
     (`Langlands/BaseChange/TwistedSupercuspidalCuspFormMatching.lean`). A `σ`-stable
     irreducible supercuspidal representation `τ` of `GL_n(E)` with a `σ`-intertwiner `A` has
     concordant functions `φ` on `GL_n(E)` and `f` on `GL_n(F)`, both with vanishing constant
     terms, such that `tr(τ(φ) ∘ A) ≠ 0`. The Library proof descends `τ` (Henniart–Lemaire
     2011, II.4.12, Remarque) and cuts off matrix coefficients. The auxiliary-place conditions
     of Henniart–Lemaire 2011, II.6.3–II.6.4, motivate this input but are not the conditions
     used. There, the auxiliary factors are supported in the regular elliptic and
     `σ`-elliptic sets and are combinations of cuspidal matrix coefficients. In the producer,
     the pair from this theorem is used at `v'`, and the elliptic support conditions are
     imposed on the tests at `v`.
   - `TwistedTraceRegularNonvanishingStatement.{uF, uF, uF}`, by
     `twistedTraceRegularNonvanishing`
     (`Langlands/BaseChange/TwistedTraceRegularNonvanishing.lean`). The twisted character of an
     irreducible admissible `σ`-stable representation does not vanish on all test functions
     supported in the `σ`-regular set (Henniart–Lemaire 2011, II.2.7–II.2.8; Arthur–Clozel
     1989, Chapter 1, Proposition 2.2).

In the producer, `cyclicScalarPlaceTestChoice_elliptic` fixes the test functions at the places
of a finite set: the cusp-form conditions at `v'`, factors with nonzero twisted traces, and the
elliptic norm test pairs at `v`. The cusp-form matching and regular nonvanishing statements
enter there. Recovery of Euler constituents over `E` in the universes `(uF, uW)` shows that the
class of `T` is `σ`-stable. `cyclicScalarSphericalTraceComparisonDischarge` then gives the
spherical trace comparison at `v` from global matching, the fundamental lemma, recovery over `E`
in the universes `(uF, uF)`, this stability and the test choice. It follows the localization
step of Arthur–Clozel, Chapter 1, §6.3. The modules named above give these steps in detail.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120, Princeton University Press, 1989. Chapter 1,
  §6.3, printed p. 57: the comparison of the simple trace formula and its twisted form, which
  gives a local identity of this form at a place `v₃`. Chapter III, Theorem 3.1, printed p. 201:
  the cyclic cuspidal fibre.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011). II.6.3–II.6.13, printed pp. 119–130: the
  simple trace formulas at auxiliary places and the resulting identity at the place `v₀`.
- H. Jacquet and J. A. Shalika, *On Euler Products and the Classification of Automorphic Forms
  II*, Amer. J. Math. 103 (1981), 777–815, Theorem 4.4.
