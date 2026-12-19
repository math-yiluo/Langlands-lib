# Local Langlands for GL_n over p-adic fields: the route of the proof

This note has dated versions. First version 10 November 2026, second
version 11 November 2026, third to fifth versions 12 November 2026, sixth
to thirteenth versions 13 November 2026, fourteenth to sixteenth versions
14 November 2026, seventeenth to nineteenth versions 15 November 2026,
twentieth to twenty-third versions 17 November 2026, twenty-fourth to
twenty-sixth versions 18 November 2026, twenty-seventh and twenty-eighth
versions 19 November 2026, twenty-ninth version 20 November 2026, thirtieth
version 19 December 2026. The twenty-ninth version is kept unchanged in
[llc-proof-route-2026-11-20.md](llc-proof-route-2026-11-20.md). It
describes the reductions and premises of the route as they stood at
Library commit `d6b462beebdb629f6b6746bdf0698a800d84104f`, and the routes
then pursued for the two open premises. Module pages and notes that cite
"the route note" for the totally complex route, the completed equation
(A2), the reduction D and its links, Harris's exact-stabilizer route, the
global class-field interface F or the decisions of 16 and 17 November 2026
refer to that text.

**Snapshot.** At Library commit `ca168052e877dd79809db165b8b11ef0e90ba831` the theorem

```lean
Langlands.Correspondence.fullCorrespondenceStatement :
  FullCorrespondenceStatement.{uF, uP, uA}
```

(module `Correspondence/FullCorrespondenceProof`) is proved at independent
universes: `uF` of the p-adic field, `uP` of the carriers of the
parameters and `uA` of the carriers of the representations. Its axioms are
`propext`, `Classical.choice` and `Quot.sound`. Every statement of this
note about what the Library proves is of commit `ca168052`. Paths are relative
to `Langlands/` unless they start with `notes/`.

## The statement

`Correspondence.FullCorrespondenceStatement.{uF, uP, uA}` (module
`Correspondence/FullSpecification`) says: for every prime `p` and every
p-adic field `F` (`PadicField.{uF} p`, a finite extension of `ℚ_p`) there
is exactly one family `c` of maps, one for each rank `n ≥ 1`, from the
classes of Frobenius-semisimple Weil–Deligne representations of rank `n`
of `F` to the classes of irreducible admissible representations of
`GL_n(F)`, such that `IsFullCorrespondence F c` holds:

- each map is bijective;
- `c` commutes with taking contragredients;
- there is a reciprocity map `e` from the Weil group of `F` to `F^×` that
  sends geometric Frobenius elements to uniformizers
  (`IsGeometricReciprocity`), such that
  - in rank one, `c` sends the parameter `χ ∘ e` to the character `χ ∘ det`
    of `GL_1(F)`, for every quasi-character `χ` of `F^×`;
  - the centre element `e(w)` acts on `c(D)` by the scalar `det D(w)`;
  - `c` sends the twist of `D` by `χ ∘ e` to the twist of `c(D)` by
    `χ ∘ det`;
- for every nontrivial unitary additive character `ψ` of `F` and the Haar
  measure self-dual for `ψ`, the Rankin–Selberg L- and ε-factors of every
  pair `(c(D), c(D'))` equal the L- and ε-factors of `D ⊗ D'`
  (`FullFactorCompatibility`).

This is the characterization of Harris–Taylor 2001, Introduction,
pp. 1–2, and of Henniart 2002, §§1.1, 1.5, 1.8 and 2.9, with Borel 1979,
§10.4, for the Weil–Deligne side. The page
`Correspondence/FullSpecification.md` gives the source of each clause and
the interpretation; [the specification coverage
note](llc-specification-coverage.md) and [the audit of
normalizations](audit.md) record the conventions.

## The route

The proof composes five theorems. They are listed from the base of the
route to the target; each entry gives the theorem, its module, the
statement it proves (with the statement's module) and the source followed.
The universes of the statements are those of the full correspondence:
`uK = uF`, `uW = uP`, `uV = uA`.

### 1. Henniart's candidate

`Henniart.candidateExistence : CandidateExistenceStatement.{uK, uW, uV, uE, uQ}`
(module `Correspondence/HenniartCandidateExistenceProof`; statement in
`Correspondence/HenniartStableMapStatement`). This is Henniart 2000,
Théorème 3.1 with §§3.7–3.8: for every finite quotient of the absolute
Galois group of a p-adic field there is a lattice map from the virtual
Weil-group representations that factor through the quotient to virtual
representations of the groups `GL_n`, with the properties listed in
§3.8.

The proof applies `Henniart.candidateExistenceRestrictedCyclic` (module
`Correspondence/HenniartCandidateExistenceRestrictedCyclicProof`). That
theorem combines Henniart's single-field construction with the restricted
cyclic form of the exact-stabilizer reduction of Harris 1998,
Proposition 4.8; the page
`Correspondence/HenniartCandidateExistenceRestrictedCyclicStatement.md`
explains its six global inputs. The proof supplies them at universe
level 0:

1. Harris 1998, Theorem 1.2, in the multiplicity form of Henniart 2001,
   §5.5: `GaloisRepresentation.harris1998Multiplicity_of_evenGeometric`
   (module `Galois/HarrisEvenGeometricMultiplicityStatement`) applied to
   `GaloisRepresentation.galoisSemisimplification` and to
   `Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.harrisEvenGeometricMultiplicityPurityAssembly`
   (module `Shimura/PEL/RightFrame/HarrisEvenGeometricMultiplicityPurityAssemblyProof`).
   The assembly takes the one-place datum
   `Shimura.FiniteUnitary.harrisEvenOnePlaceDatum`, the automorphic
   occurrence `clozelAutomorphicOccurrenceEveryDatum` and the Galois
   representations attached to cohomological transfers,
   `harrisCohomologicalTransferGaloisEveryDatum` (module
   `Shimura/PEL/RightFrame/HarrisCohomologicalTransferGaloisEveryDatumProof`).
   The last one uses Kottwitz's regular-support Lefschetz–automorphic
   trace identity `cmHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatum`
   (module `Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzRegularLefschetzProof`;
   Kottwitz 1992, Lemma 3.2 and (5.2)–(5.3)).
2. Regular cyclic induction:
   `TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces`
   applied to `TraceFormula.cyclicRegularInductionAtNonsplitPlaces`
   (module `TraceFormula/CyclicRegularInductionAtNonsplitPlacesProof`;
   Arthur–Clozel 1989, III.4.2(e) with III.6.2–6.4).
3. Stable descent: `Automorphic.Unramified.restrictedCyclicStableDescent`
   (module `Automorphic/Unramified/RestrictedCyclicStableDescentProof`;
   Arthur–Clozel III.4.2(d); Henniart 2001, §§5.9–5.12).
4. Supercuspidal descent:
   `Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders`
   (module `Automorphic/Unramified/CyclicSupercuspidalDescentPairOrders`).
5. Comparison along cyclic towers:
   `Automorphic.Unramified.restrictedTowerBaseChangeHeckeComponent`
   (module `Automorphic/Unramified/RestrictedTowerBaseChangeHeckeComponentProof`).
6. Complex places:
   `Automorphic.Unramified.restrictedCyclicWeakBaseChangeComplexPlace`
   (module `Automorphic/Unramified/RestrictedCyclicWeakBaseChangeComplexPlaceProof`).

Inputs 4 and 5 are the local consequences of the strong lifting
comparison of Arthur–Clozel III.5.1 that Harris's argument uses; input 6
transports the parameters at complex places.

### 2. Weak cyclic base change

`Henniart.candidateBaseChangeCompatibility :
CandidateBaseChangeCompatibilityStatement.{uK, uW, uV}` (module
`Correspondence/HenniartCandidateBaseChangeCompatibilityProof`; statement
in `Correspondence/HenniartCandidateBaseChangeCompatibility`). For every
cyclic extension of prime degree of p-adic fields there is one map of
supercuspidal classes, for all ranks, that is a weak cyclic base change
and with which Henniart's candidate is compatible: (CI1) on restriction of
Weil classes and (CI2) on Galois conjugation. The sources do not state
this compatibility. Henniart 2000 obtains the bijectivity of the candidate
from the numerical theorem instead; the statement's page explains how the
proposition comes from the usual global argument behind the construction
of the candidate.

The proof obtains (CI1) from
`Henniart.candidateCompatibleWeakBaseChangeReduction` (module
`Correspondence/HenniartCandidateCompatibleWeakBaseChangeReductionProof`)
with candidate existence, and (CI2) from
`Henniart.candidateGaloisEquivarianceReduction` (module
`Correspondence/HenniartCandidateGaloisEquivarianceReductionProof`). The
weak base change itself is the local cyclic base change
`BaseChange.certifiedLocalCyclicBaseChange` (module
`BaseChange/CertifiedLocalCyclicBaseChange`; Arthur–Clozel 1989, Chapter
I, §6, Definition 6.1 and Theorem 6.2), with twist equivariance from
`Henniart.certifiedCyclicBaseChangeTwistEquivariance` and
`BaseChange.sigmaLiftUniqueness`. Compatibility on finite-image classes
is `Henniart.candidateFiniteImageBaseChangeCompatibilityReduction`
(module
`Correspondence/HenniartCandidateFiniteImageBaseChangeCompatibilityReductionProof`),
an application of
`Henniart.candidateFiniteImageBaseChangeRestrictedInputsReduction` to
inputs 1 and 2 of step 1; `Henniart.candidateBaseChangeTwistReduction`
extends it to unramified twists.

### 3. Numerical surjectivity

`Henniart.numericalSurjectivity : NumericalSurjectivityStatement.{uK, uW, uV}`
(module `Correspondence/HenniartNumericalSurjectivityProof`; statement in
`Correspondence/HenniartNumericalStatement`). This is the surjectivity in
Henniart 1988, Théorème 1.2: every injection from the irreducible
Weil classes of dimension `n` to the supercuspidal classes of `GL_n(K)`
that preserves conductors and commutes with unramified twists is
bijective.

The proof is the second component of `Henniart.numericalDescent` (module
`Correspondence/HenniartNumericalDescentProof`), the counting argument of
Henniart 1988, §2, organized as a descent along cyclic towers of prime
degree. Its five inputs are:

- (I1) `Henniart.supercuspidalStratumUpperBound` (module
  `Correspondence/HenniartGLUpperBoundProof`), an upper bound for the
  supercuspidal strata, from the type theory of Bushnell–Kutzko 1993;
- (LD) `Henniart.laumonDeligneCount_of_ladicTwistBijection` applied to
  `Henniart.laumonLadicTwistBijection` (module
  `Correspondence/HenniartLadicTwistBijectionProof`), the count on the
  Weil side from Laumon's local Fourier transform (Laumon 1987, Théorème
  (2.4.3)(i), in the form used by Henniart 1988, §4.3);
- (I4) `Henniart.candidateCompatibleNumericalInjectionsReduction` (module
  `Correspondence/HenniartCandidateCompatibleInjectionsReductionProof`)
  applied to steps 1 and 2: the candidate gives numerical injections
  compatible with cyclic base change;
- the twist Swan bound `Henniart.supercuspidalTwistSwanBound` (module
  `Correspondence/HenniartTwistSwanProof`), proved through the levels of
  Bushnell 1987 and Bushnell–Kutzko 1993 rather than through the
  Jacquet–Langlands argument of Henniart 1988, §6.7;
- `Henniart.weilArtinConductorExistence` (module
  `Correspondence/HenniartWeilArtinConductorExistenceProof`), integrality
  of the Artin conductor (Serre, *Local Fields*, Chapter VI, §2,
  Theorem 1′).

### 4. The supercuspidal correspondence

`Correspondence.supercuspidalCorrespondence :
SupercuspidalCorrespondenceStatement.{uF, uP, uA}` (module
`Correspondence/SupercuspidalCorrespondenceProof`; statement in
`Correspondence/SupercuspidalSpecification`). The proof applies
`Henniart.Extension.supercuspidalCorrespondenceHenniartSupercuspidalConductor`
(module `Correspondence/HenniartSupercuspidalConductorReductionProof`) to
candidate existence (step 1), numerical surjectivity (step 3) and the
conductor of supercuspidal representations,
`Conductor.supercuspidalPadicConductorExponent` (module
`Representation/Conductor/SupercuspidalPadicConductorExponentProof`;
Jacquet–Piatetski-Shapiro–Shalika 1981, Théorème (5.1), for
supercuspidal representations). This is Henniart's induction on the rank,
Henniart 2000, §4.3, which proves Théorème 1.1; the twenty-ninth version,
section "Published: Henniart's construction of the supercuspidal
correspondence", lists the reductions it consists of.

### 5. The full correspondence

`Correspondence.fullCorrespondenceStatement` is
`Correspondence.fullCorrespondenceStatement_of_supercuspidalCorrespondence`
(module `Correspondence/FullCorrespondenceReduction`) applied to step 4.
The reduction follows Henniart 2002, Théorème 1.5 and Corollaires 1.6 and
1.8, through the Zelevinsky and Langlands classifications; it uses only
the existence part of the supercuspidal correspondence. Its page lists
the classification and local-factor results it uses.

## The statement and its audit

The meaning of `FullCorrespondenceStatement` depends only on the
definitions it unfolds to, not on any proof. The audit of 17 December 2026
traversed that definitional closure: types and bodies of definitions,
types of inductive types and their constructors, but no proofs. At
`ca168052` it has 10,856 constants in 830 modules: 122 modules of the
Library with 1,163 constants, the rest from Mathlib, Batteries and the
Lean core. The only axioms in it are `Classical.choice` and `Quot.sound`.
The audit compared the definitions of the closure with the sources named
in their pages and found no discrepancy. In particular:

- **Reciprocity.** `IsGeometricReciprocity` asks that the valuation of
  `e(w)` be the degree of `w` and that a uniformizer correspond to a
  geometric Frobenius element. Exactly one such map exists:
  `LocalClassField.geometricWeilReciprocityExistenceUniqueness`.
- **Parameters.** A Weil–Deligne representation has a nilpotent `N` with
  `r(w) N r(w)⁻¹ = ν(w) N`, where `ν(w) = q^(−deg w)` (`ν` of a geometric
  Frobenius element is `q⁻¹`), the kernel of `r` is open in inertia, and
  Frobenius-semisimplicity is semisimplicity of `r(w)` for `deg w ≠ 0`.
  The domains contain parameters with `N ≠ 0`
  (`WeilDeligneRepresentation.specialBlock_monodromy_ne_zero`).
- **Representations.** The classes are those of irreducible admissible
  representations with no bound on the dimension; contragredients are
  smooth contragredients; twists are by `χ ∘ det`.
- **ε-factors of pairs.** On the representation side, the ε-factor of a
  pair is the product, over the pairs of essentially square-integrable
  blocks of the Langlands data, of the ε-factors defined by the
  functional equation of Jacquet–Piatetski-Shapiro–Shalika 1983,
  Theorem 2.7; the definition requires that every choice of Langlands
  data give the same product (`RankinSelberg.IsLanglandsPairEpsilonFactor`,
  Henniart 2002, §2.8). The block factors use Whittaker functionals for
  `ψ` on the first representation and for `ψ⁻¹` on the second, with the
  larger rank first (JPSS 1983, (2.12)). On the parameter side the
  ε-factor is the value of a system of local constants (Tate 1979, (3.4.1);
  Deligne 1973, §4: normalized reciprocity, additivity, Haar-measure
  scaling, inductivity in degree 0, Tate's rank-one factors) with the
  correction for `N` of Tate 1979, (4.1.6);
  `LocalFactor.NonabelianSystem.unique` proves that such a system is
  unique.
- **L-factors of pairs.** The representation side is the L-factor of the
  standard modules of the Langlands data (JPSS 1983, §9.4); the parameter
  side is the Euler factor of `(ker N)^I` of the tensor product at
  geometric Frobenius.
- **Measures and characters.** The factor clauses hold for every
  nontrivial unitary `ψ` and require a self-dual measure; for each `ψ`
  exactly one exists (`Correspondence.existsUnique_localSelfDualMeasure`),
  and some nontrivial unitary `ψ` exists
  (`HarmonicAnalysis.padicUnitaryAdditiveCharacterExists`).

The page `Correspondence/FullSpecification.md` lists the deliberate
differences from the sources: the factor clauses hold for every `ψ`
rather than one; duality is asked on all classes; the maps go from
parameters to representations; unramified normalization and γ-factors are
consequences rather than clauses; fields of positive characteristic are
not covered.

## What changed since the twenty-ninth version

At `d6b462be` the full correspondence reduced to two premises without
proof: candidate existence and numerical surjectivity. At `ca168052` both are
proved (steps 1 and 3), and so is the compatibility with weak cyclic base
change (step 2) that the numerical route needs through (I4).

- Candidate existence goes through the restricted cyclic form of Harris's
  exact-stabilizer reduction with the six inputs of step 1. The
  multiplicity form of Harris 1998, Theorem 1.2, comes from the
  cohomology of Harris–Taylor's Shimura varieties, Kottwitz's
  Lefschetz–automorphic trace identity and the regular spherical
  fundamental lemma.
- Numerical surjectivity follows the plan of the twenty-ninth version,
  section "The two open premises", premise 2: the units (I1), (LD), (I4),
  the twist Swan bound and Artin integrality, assembled by the numerical
  descent.

## Sources

- J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced
  theory of the trace formula*, 1989.
- A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33,
  part 2, 1979.
- C. J. Bushnell, *Hereditary orders, Gauss sums and supercuspidal
  representations of GL_N*, J. reine angew. Math. 375/376, 1987.
- C. J. Bushnell, P. C. Kutzko, *The admissible dual of GL(N) via compact
  open subgroups*, 1993.
- P. Deligne, *Les constantes des équations fonctionnelles des fonctions
  L*, 1973.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic
  field, n < p*, Invent. Math. 134, 1998.
- M. Harris, R. Taylor, *The geometry and cohomology of some simple
  Shimura varieties*, 2001.
- G. Henniart, *La conjecture de Langlands locale numérique pour GL(n)*,
  Ann. Sci. ÉNS 21, 1988.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n)
  sur un corps p-adique*, Invent. Math. 139, 2000.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J.
  Théorie des Nombres de Bordeaux 13, 2001.
- G. Henniart, *Une caractérisation de la correspondance de Langlands
  locale pour GL(n)*, Bull. SMF 130, 2002.
- H. Jacquet, I. Piatetski-Shapiro, J. Shalika, *Conducteur des
  représentations du groupe linéaire*, Math. Ann. 256, 1981; *Rankin–Selberg
  convolutions*, Amer. J. Math. 105, 1983.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108, 1992.
- G. Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65, 1987.
- J.-P. Serre, *Local Fields*, 1979.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33,
  part 2, 1979.
