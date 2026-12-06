# Declaration and dependency matrix for general Aubert duality

The declaration inventory is pinned to Library commit
`add3df439886fbb095971fcab7846770edf09252`. The [coverage guide](general-program-coverage.md)
locates the five result families, and the [corrected source map](general-program-source-map.md)
gives their original-source locators and corrections. The dependency accounts
below refer to the named proof terms and their paired Markdown. Each cited
constant traversal retains the pin given in its own account.

## Scope and reading the matrix

`R` denotes `Langlands.Aubert.General.RationalPointFamily`, `A` denotes
`Langlands.Aubert`, and `GS` denotes `Langlands.GroupScheme`. Unprefixed
rational names below belong to `R`. `R.GL` is its GL namespace.

The general rational targets use the actual point group of a connected
reductive group scheme over a nonarchimedean local field, with complex
coefficients and canonical evaluation topology. They include either field
characteristic, nonsplit and non-quasisplit groups, and the empty simple-root
set. They keep independent universes `u` and `v`, with representation carrier
universe `max (u + 1) v`. The canonical versions substitute the Library's
structural constructions for the corresponding rational binders.

A named proof has the displayed proposition type. A checked application
gives a term of that type from the listed Library declarations. Each
proposition retains its own binders. Some canonical identities quantify
over two global dynamic finite-length propositions, whose witnesses
are given below. The classification and character accounts trace
reachable Lean types and values, including opaque theorem proofs.

## Structural data and representation prerequisites

The [Renard Chapter V ledger](../renard/chapter-v-structural-inputs.md) gives
S01–S23 with their precise source locators, and D01–D08 with the retained
constructions and deductions. The source rows limit the allowed external
structural assertions. The following table maps the structural data used in
the endpoints to the Library declarations that realize them.

| Data used in the targets | Chapter V location | Realization and scope |
| --- | --- | --- |
| Rational-point topology, standard triples and their intrinsic laws | S01–S07, S10–S11 and S15, with D01 and D06 | `canonicalRationalAlternatingOperator` supplies the point-topology instances, closed standard subgroups, continuous Levi projections and compact-limit radicals. `GS.standardCocharacter`, `GS.standardParabolicOrder`, `GS.standardParabolicEndpoints` and `GS.standardLeviIntersection` supply the standard-family comparisons. `canonicalRationalLeviAlternatingOperator` uses the restricted triples and topology inside each standard Levi. |
| Actual relative roots and Weyl data | S08–S10, S12–S13 and S17–S18, with D04 and D06 | `GS.relativeRootSystem`, `GS.relativeWeylCoxeter`, `rationalWeylComparison`, `canonicalCoxeterSystem` and `canonicalAssociatedLeviConjugation`. The groups are `N_G(T₀)/Z_G(T₀)` and `N_{L_I}(T₀)/Z_G(T₀)` on points, with `L_∅ = Z_G(T₀)`. The realization includes root-length, positive simple-reflection, Levi Weyl and associated-subset comparisons, with transport for every specified normalizer lift. |
| Bruhat orbits, compact quotients and orbit subgroup comparisons | S13–S16, D06 and D07 | `GS.rationalBruhat`, `Langlands.BruhatTits.dynamicParabolicQuotientCompact`, `GS.standardParabolicPointsStatement_proof` and `rationalCorrectedOrbitRadicalIntersectionStatement` are proved inputs. The finite orbit order and the actual transition-map comparison use separate proofs in Family 3. |
| Haar normalization | S01, S05–S07 and D07 | Positive induction and inverse Jacquet half-moduli use the actual Haar character. `rationalCorrectedOrbitSquaredModulus` supplies the squared orbit-modulus identity used by the terminal comparison. The GL determinant-ratio realization is a separate theorem in Family 5. |
| Joint compact-open comparisons | S19–S23 | `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` supplies the joint special-compact basis used in the support and length routes. `IsLimitOfCompactSubgroups U` places every compact subset of the actual radical in a compact subgroup. It is the localization input used in the exactness construction. |

The representation prerequisites below have proofs at the exact types in
[`PrerequisiteStatements`](../../Langlands/Representation/Aubert/General/PrerequisiteStatements.lean).
All names in this table are under `Langlands.Aubert.General`.

| Proposition | Proof | Main input of the implemented route |
| --- | --- | --- |
| `DynamicInductionFiniteLengthStatement` | [`dynamicInductionFiniteLength`](../../Langlands/Representation/Aubert/General/DynamicInductionFiniteLength.md) | Irreducible cuspidal embedding in the inducing Levi, induction in stages and `R.rationalSupercuspidalInductionFiniteLength` (Renard VI.5.4) give the irreducible case. Exactness and induction on length extend it. |
| `DynamicJacquetFiniteLengthStatement` | [`dynamicJacquetFiniteLength`](../../Langlands/Representation/Aubert/General/DynamicJacquetFiniteLengthProof.md) | Admissibility and finite generation, using the contraction basis and `Langlands.SmoothRep.rationalHoweJointAssembly`. |
| `RationalPointsFiniteLengthAdmissibleStatement` | [`rationalPointsFiniteLengthAdmissible`](../../Langlands/Representation/Aubert/General/RationalFiniteLengthAdmissibleProof.md) | Jacquet–Cartan admissibility for irreducibles and extension along finite-length series. |
| `DynamicLeviFiniteLengthAdmissibleStatement` | [`dynamicLeviFiniteLengthAdmissible`](../../Langlands/Representation/Aubert/General/DynamicLeviFiniteLengthAdmissibleProof.md) | Transport of the admissibility argument to the dynamic Levi. |
| `RationalPointsContragredientFiniteLengthStatement` | [`rationalPointsContragredientFiniteLength`](../../Langlands/Representation/Aubert/General/RationalContragredientFiniteLengthProof.md) | Admissibility, exactness and irreducibility of the smooth dual on admissible irreducibles. |
| `DynamicLeviContragredientFiniteLengthStatement` | [`dynamicLeviContragredientFiniteLength`](../../Langlands/Representation/Aubert/General/DynamicLeviContragredientFiniteLengthProof.md) | The same smooth-dual construction on the actual dynamic Levi. |

In the VI.5.4 proof, `exists_pointInducedJacquetGeometricFiltration` supplies
the geometric filtration from the rational-point data. The joint basis
supplies the special-vertex input to proper-standard induction exclusion.
The Jacquet-length proof's seven reached constants in classification modules
are generic length and subquotient lemmas. The paired length inventories
identify them by name. [Supercuspidal induction proof](../../Langlands/Representation/Aubert/General/RationalSupercuspidalInductionFiniteLengthProof.md),
[Jacquet length proof](../../Langlands/Representation/Aubert/General/DynamicJacquetFiniteLengthProof.md),
[Sharp length dependency ledger](../../Langlands/Representation/Aubert/General/RationalSharpFiniteLength.md).

## Families 1 and 2, actual operator and formal identities

The operator of Definition 1.5, p. 2181, is
\(D_G=\sum_{J\subseteq S}(-1)^{|J|}i_Jr_J\). Its group is
`Langlands.SmoothRep.FiniteLengthGrothendieckGroup` with all actual
short-exact-sequence relations. The finite-length and exactness data descend
the normalized functors to integer-linear maps. The rational constructions
are `standardParabolicFiniteLength`, `rationalAlternatingOperator` and
`rationalLeviAlternatingOperator`. The corresponding canonical constructors
supply the structural portion of their inputs, including the endpoint at
empty roots. Both ambient and Levi operators take the two dynamic
finite-length proofs at `.{u, max (u + 1) v}`. The class formulas
`rationalAlternatingOperator_ofRepresentation` and
`canonicalRationalAlternatingOperator_ofRepresentation` evaluate the
actual signed sum. [Exact Grothendieck group and functor map](../../Langlands/Representation/Smooth/FiniteLengthGrothendieckFunctor.md),
[rational operator](../../Langlands/Representation/Aubert/General/RationalAlternatingOperator.md),
[canonical operator](../../Langlands/Representation/Aubert/General/CanonicalRationalOperator.md),
[canonical Levi and Coxeter constructions](../../Langlands/Representation/Aubert/General/CanonicalRationalStructure.md).

Theorem 1.7 is on pp. 2181–2183 and Corollary 1.10 is on p. 2183.
`canonicalRationalTargetBridges` gives the rational-to-canonical implications.
The exact rational and canonical propositions are catalogued in the
[rational formal-target map](rational-formal-target-map.md) and
[`CanonicalRationalTheorem17Targets`](../../Langlands/Representation/Aubert/General/CanonicalRationalTheorem17Targets.lean).

| Proposition or pair | Exact proof or checked application | Representation input and proof route |
| --- | --- | --- |
| `RationalGeometricK0ExpansionStatement` | `rationalGeometricK0Expansion` | The geometric-lemma class sum is realized using `GS.standardParabolicPointsStatement_proof`. |
| `RationalInducedK0WeylConjugacyStatement` and `CanonicalRationalInducedK0WeylConjugacyStatement` | `rationalInducedK0WeylConjugacy` and `canonicalRationalInducedK0WeylConjugacy_of_rational` applied to that proof | Generic same-Levi induction isomorphisms, ambient and Levi admissibility, and distribution-character injectivity. |
| `RationalJacquetCompatibilityStatement` and `CanonicalRationalJacquetCompatibilityStatement` | `rationalJacquetCompatibility`, `canonicalRationalJacquetCompatibility` | The actual geometric expansion and signed Weyl cancellation. The Jacquet formula transports the associated Levi along the chosen lift of the longest representative. |
| `RationalCuspidalEigenvalueStatement` and `CanonicalRationalCuspidalEigenvalueStatement` | `rationalCuspidalEigenvalue`, `canonicalRationalCuspidalEigenvalue` | Proper Jacquet terms vanish and the top term gives `(-1)^\|S\|`. |
| `RationalInductionCompatibilityStatement` and `CanonicalRationalInductionCompatibilityStatement` | `rationalInductionCompatibility` and `canonicalRationalInductionCompatibility_of_rational` applied to that proof | The proof applies `rationalInductionCompatibility_of_expansion_and_inducedWeyl` to the proved geometric expansion and induced K0 Weyl conjugacy. |
| `RationalInvolutivityStatement` and `CanonicalRationalInvolutivityStatement` | [`rationalInvolutivity`](../../Langlands/Representation/Aubert/General/RationalInvolutivityProof.md) and `canonicalRationalInvolutivity_of_rational` applied to that proof | The proof is `rationalInvolutivityStatement_of_inducedK0WeylConjugacy rationalInducedK0WeylConjugacy`. It derives induction compatibility from `rationalGeometricK0Expansion` and the Weyl input, then uses `rationalTermTransitivity`, `rationalTopTerm`, Levi intersections and signed subset cancellation. |
| `RationalContragredientCommutationStatement` and `CanonicalRationalContragredientCommutationStatement` | [`rationalContragredientCommutation`](../../Langlands/Representation/Aubert/General/RationalContragredientCommutationProof.md) and `canonicalRationalContragredientCommutation_of_rational` applied to that proof | `rationalNaturalInductionDuality`, `rationalNaturalJacquetDuality`, opposite transport and induced-class Weyl conjugacy. |
| `RationalCorollary110aStatement` and `CanonicalRationalCorollary110aStatement` | `rationalCorollary110aStatement_proof` and `canonicalRationalCorollary110a_of_rational` applied to that proof | The geometric expansion and supercuspidal induction association give `(-1)^\|J\|` on an irreducible cuspidal induction from `L_J`. |
| `RationalCorollary110bStatement` and `CanonicalRationalCorollary110bStatement` | [`rationalCorollary110b`](../../Langlands/Representation/Aubert/General/RationalCorollary110bProof.md) and `canonicalRationalCorollary110b_of_rational` applied to that proof | The proof is `rationalCorollary110bFromRankOneInputs rationalRankOneSelfAssociation rationalRankOneJacquetModules rationalInducedK0WeylConjugacy`. The Jacquet proof supplies the actual length-two constituent sequence and its Jacquet pattern. The other inputs are self-association and general induced K0 Weyl conjugacy. |

The proof `rationalContragredientCommutation` applies
`rationalContragredientCommutation_of_admissibility_and_inducedWeyl` to
`rationalPointsFiniteLengthAdmissible`, `dynamicLeviFiniteLengthAdmissible`
and `rationalInducedClassWeylConjugacy_of_inducedK0WeylConjugacy rationalInducedK0WeylConjugacy`.
It compares the signed sum using the natural duality of induction and the
natural duality with the opposite normalized Jacquet module.
[Contragredient proof](../../Langlands/Representation/Aubert/General/RationalContragredientCommutationProof.md),
[contragredient assembly](../../Langlands/Representation/Aubert/General/RationalContragredientAssembly.md),
[induction compatibility proof](../../Langlands/Representation/Aubert/General/RationalInductionCompatibilityProof.md).

For Corollary 1.10(a), the proof treats the full Jacquet term using
`Langlands.CuspidalSupport.inductionK0_conjugationK0_of_isLeviCuspidal`.
It applies Renard VI.5.4,
`Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation`,
to the Jordan–Hölder factors. The proper Jacquet terms vanish under the
source hypotheses. Its proof closure uses the geometric lemma and first
adjointness and has no distribution-character injectivity, second
adjointness or smooth Langlands-quotient classification.
[Cuspidal conjugacy lemma](../../Langlands/Representation/Aubert/General/RationalCuspidalInducedWeylConjugacy.md),
[Corollary 1.10(a) proof](../../Langlands/Representation/Aubert/General/RationalCorollary110aProof.md).

For Corollary 1.10(b), `rationalRankOneSelfAssociation` applies
`rationalRankOneSelfAssociation_of_maximalLeviSupercuspidalReducibility`
to `Langlands.Aubert.General.RepresentedParabolic.maximalLeviSupercuspidalReducibility`
(Renard VII.1.3). The proof of VII.1.3 uses unramified twisting,
first adjointness and Jacquet calculations of the induction Hom spaces,
and a unitarizable constituent. The Jacquet proof
`rationalRankOneJacquetModules` applies
`rationalRankOneJacquetModules_of_extraction` to
`rationalCuspidalJacquetFactorExtraction`. That reduction passes the
detector `rationalMaximalCuspidalJacquetDetectionFromExtraction` directly
to `rationalRankOneJacquetModules_of_maximalDetection`. The detector
applies the extraction to the cuspidal factor supplied by
`exists_irreducible_cuspidal_jacquet_subquotient`. The extraction uses
first adjointness for proper induction inside the detected Jacquet Levi.
In `rationalRankOneJacquetModules_of_maximalDetection`,
`rationalRankOneGeometricJacquet` gives the exact Jacquet sequence at
the inducing index and vanishing at the other proper indices. The proof
computes the sum of maximal Jacquet lengths from these calculations,
bounds it by two, and applies `repLength_le_two_of_jacquetFamily` with the
detector to obtain the two constituents and their Jacquet pattern. The
exchange also uses the character and second-adjointness dependencies of
general induced Weyl conjugacy.
[Self-association proof](../../Langlands/Representation/Aubert/General/RationalRankOneSelfAssociationProof.md),
[Renard VII.1.3 proof](../../Langlands/Representation/Exponents/MaximalLeviSupercuspidalReducibilityProof.md),
[rank-one Jacquet proof](../../Langlands/Representation/Aubert/General/RationalRankOneJacquetModulesProof.md).

The separate `rationalRankOneLengthTwo` proof uses
`rationalMaximalCuspidalJacquetBudget` and the maximal Jacquet detection
obtained from cuspidal factor extraction. [Length-two proof](../../Langlands/Representation/Aubert/General/RationalRankOneLengthTwoProof.md).

The Weyl input is Aubert (1.2), printed p. 2181. It asserts equality of
linear maps on the full exact group after actual inverse-conjugation
pullback, for every lift and Levi transport witness. The class and map
versions are equivalent via
`rationalInducedClassWeylConjugacy_of_inducedK0WeylConjugacy` and
`rationalInducedK0WeylConjugacy_of_inducedClassWeylConjugacy`.
`canonicalRationalInducedK0WeylConjugacy_of_rational` gives the canonical
version. The rational proof supplies the following terms.

| Proof | Assembly and witnesses |
| --- | --- |
| `rationalSameLeviGenericInductionIrreducibility` | `rationalSameLeviGenericInductionIrreducibility_of_inputs` uses `Langlands.Renard.AlgebraicFamily.inducedIrreducibilityOpen` (Renard VI.8.4) and `Langlands.Renard.AlgebraicFamily.irreducibleInducedTwistExistence` (the existence consequence of Konno, Theorem 4.2). The two induced families are identified with the represented same-Levi situation. |
| `rationalSameLeviGenericInductionIso` | `rationalSameLeviGenericInductionIso_of_irreducibility` combines the generic irreducibility proof with `rationalSameLeviGenericNonzeroIntertwiner` on the common principal open and applies Schur's lemma. |
| `rationalInducedK0WeylConjugacy` | `rationalInducedK0WeylConjugacy_of_genericIso` applies the same-Levi isomorphism and the ambient and Levi admissibility proofs at the enlarged carrier universe. |

In `rationalInducedK0WeylConjugacy_of_genericIso`, the generic
isomorphisms give equality of the two distribution characters on a
nonzero principal open for each irreducible inducing object.
`exists_principalOpen_subset_comparisonLocus_of_genericIso` uses the
Jordan–Hölder comparison and products of the nonzero polynomials to
obtain an open for each finite-length inducing object.
`inductionK0_comp_conjugationK0_of_rationalPrincipalOpen` transports the
comparison to the common Levi and applies
`rationalLeviInductionK0_eq_of_principalOpen`. The resulting class
comparison uses `normalizedInductionClass_eq_of_dense` to extend the
distribution equalities by density and continuity and evaluate at the
trivial character. `Langlands.Character.exactK0CharacterRealization`
gives the exact character map using
`Langlands.Character.distributionShortExactAdditivity`.
`Langlands.Character.exactK0CharacterInjectivity` uses
`Langlands.Character.finiteFamilyLinearIndependence` for the
Bernstein–Zelevinsky character theorem (1976, Proposition 2.19) and the
actual Jordan–Hölder comparison to recover equality in exact K0.
[Conjugate induction comparison](../../Langlands/Representation/Aubert/General/RationalConjugateInductionK0Comparison.md),
[same-Levi character comparison](../../Langlands/Representation/Aubert/General/RationalLeviInductionK0Comparison.md),
[finite-family character independence](../../Langlands/Representation/Character/FiniteFamilyProof.md).

The generic comparison uses the actual represented geometric lemma,
`Langlands.Aubert.General.RepresentedParabolic.representedGeometricLemma`,
and the first- and second-adjointness equivalences `leviFrobeniusReciprocity`
and `leviSecondAdjointness` in that namespace. The latter depends on
`uniformCompressionStabilization`. Its proof uses the finite induced
cuspidal embedding and `Langlands.CuspidalSupport.rationalCuspidalInertiaDecomposition`
and `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`.
The inertia decomposition reaches
`Langlands.Aubert.General.rationalCuspidalCompactRestriction`.
The whole category decomposition also reaches `rationalCompactRestrictionCuspidal`.
These two implications of Renard VI.2.1(a),(c), printed pp. 137–139,
relate proper-standard Jacquet vanishing to compact restriction of
smooth-dual matrix coefficients on the actual common norm kernel.
[Weyl proof](../../Langlands/Representation/Aubert/General/RationalInducedWeylConjugacyProof.md),
[whole cuspidal decomposition](../../Langlands/Representation/CuspidalSupport/RationalWholeCuspidalDecompositionProof.md).

Ban–Jantzen's proof in Proposition 4.1(3) uses classification by
Langlands quotients. The implemented Weyl proof reaches smooth
`Representation.LanglandsClassification` declarations for auxiliary
unramified-character, chamber, intertwiner, Jacquet, transport and
nonzero induction facts. Those include
`RepresentedParabolic.GeometricLemmaIntersectionDatum.exists_untwisted_sourceJacquetExponent_of_twisted_piece`
and `RepresentedParabolic.nontrivial_leviInduction` in
`Langlands.Aubert.General`. Its transitive closure contains no
classification by Langlands quotients. This account applies also to the
induction compatibility, contragredient commutation, involutivity and
Corollary 1.10(b) proofs in the table. The structural branches use
`GS.localRankOneClassification` for affine, simply connected, absolutely
almost-simple group schemes of split rank one over nonarchimedean local
fields. They use `GS.splitHighestWeightClassification` for finite-dimensional
algebraic representations of split pinned group schemes. The two Jacquet
compatibility proofs reach the geometric lemma via `rationalGeometricK0Expansion`
with no smooth Langlands classification or representation-character
independence. The two cuspidal eigenvalue proofs use proper Jacquet
vanishing and the top term. [Weyl proof dependencies](../../Langlands/Representation/Aubert/General/RationalInducedWeylConjugacyProof.md#representation-theoretic-dependencies),
[Jacquet compatibility proof](../../Langlands/Representation/Aubert/General/RationalJacquetCompatibilityProof.md),
[cuspidal sign proof](../../Langlands/Representation/Aubert/General/RationalCuspidalEigenvalueProof.md).

## Family 3, corrected smooth complex and terminal comparison

The actual terms, signed quotient-induced maps, square-zero law and cokernel
are in `RationalStandardComplex`, `RationalCorrectedTheorem36` and
`CanonicalRationalComplex`. `canonicalRationalSharpUnivIso` identifies the
full-root degree-zero endpoint with the input through the actual projection.
For general support type `{I}`, degree counts removed roots. The terminal
degree is `|S| - |I|`, where the quotient `E#` survives. Every smooth member of
`Alg({I})` is eligible, with support defined through all irreducible
subquotients. Exactness is strictly before the terminal term. [Complex source map](smooth-complex-construction-source-map.md),
[canonical endpoints](../../Langlands/Representation/Aubert/General/CanonicalRationalComplexEndpoints.md).

| Proposition pair | Exact proof declarations | Direct proof dependencies |
| --- | --- | --- |
| `RationalCorrectedTheorem36Statement` and `CanonicalRationalCorrectedTheorem36Statement` | [`rationalCorrectedTheorem36`](../../Langlands/Representation/Aubert/General/RationalCorrectedTheorem36Proof.md), [`canonicalRationalCorrectedTheorem36`](../../Langlands/Representation/Aubert/General/CanonicalRationalCorrectedTheorem36Proof.md) | The rational assembly uses `GS.rationalBruhat`, `rationalCorrectedGradedVanishing`, `rationalCorrectedGradedTransitionStatement`, `rationalSupportCategoryInductionJacquet` and `rationalSupportCategoryExactnessDetection`. The canonical proof applies its reduction to `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition` and `rationalCorrectedGradedVanishing`. |
| `RationalFixedLeviComparisonStatement` and `CanonicalRationalFixedLeviComparisonStatement` | [`rationalFixedLeviComparison`](../../Langlands/Representation/Aubert/General/RationalFixedLeviComparisonProof.md), [`canonicalRationalFixedLeviComparison`](../../Langlands/Representation/Aubert/General/CanonicalRationalFixedLeviComparisonProof.md) | Actual projection to the cokernel and the inside-Levi computations at the fixed Levi. |
| `RationalAssociatedLeviComparisonStatement` and `CanonicalRationalAssociatedLeviComparisonStatement` | [`rationalAssociatedLeviComparison`](../../Langlands/Representation/Aubert/General/RationalAssociatedLeviComparisonProof.md), [`canonicalRationalAssociatedLeviComparison`](../../Langlands/Representation/Aubert/General/CanonicalRationalAssociatedLeviComparisonProof.md) | The rational proof uses rational Bruhat, dynamic quotient compactness, `rationalCorrectedSurvivingSupport`, `rationalCorrectedOrbitRadicalIntersectionStatement`, `rationalCorrectedOrbitSquaredModulus`, graded vanishing and graded transition. The canonical proof applies its reduction to the proved graded vanishing. |

The filtration uses both-sided support
\(\theta^{J,I}=\{x\in\theta\mid W_JxW_I\subseteq\theta\}\).
The length-prefix comparison orders the remaining elements by length at
least that of the removed representative. Double-coset minimality follows
before the geometric-lemma computation. The actual surviving grade maps
are coefficient identities with the exterior signs. This identifies the
Boolean interval complexes used in the contraction and retains the
singleton grade of the associated-Levi comparison. The source of this
argument is the 1996 erratum, pp. 4687–4690, with the two-sided and actual-map
repair in Ban–Jantzen §4, pp. 160–162. The failed homogeneous-space
identification in Proposition 3.2 and its original application supply no
part of this argument. [Corrected support and filtration map](support-filtration-consequences-source-map.md),
[graded transition proof](../../Langlands/Representation/Aubert/General/RationalCorrectedGradedTransitionProof.md),
[graded vanishing proof](../../Langlands/Representation/Aubert/General/RationalCorrectedGradedVanishingProof.md).

The support inputs have actual proofs. The extraction and association route
uses `rationalCuspidalJacquetFactorExtraction`,
`rationalCuspidalSupportAssociation` and `rationalSupportCategoryJacquetVanishing`.
`rationalSupportCategoryIrreducibleJacquetDetection` yields
`rationalSupportCategoryZeroDetection` and `rationalSupportCategoryExactnessDetection`.
The whole smooth decomposition and the stability under `i_K r_K` use
Renard VI.3.5, `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`,
through `rationalSupportCategoryDecomposition` and
`rationalSupportCategoryInductionJacquet`. All four support-category proofs
apply at the smooth scope of their propositions.
[Whole cuspidal decomposition](../../Langlands/Representation/CuspidalSupport/RationalWholeCuspidalDecompositionProof.md),
[induction–Jacquet stability](../../Langlands/Representation/Aubert/General/RationalSupportCategoryInductionJacquetProof.md),
[exactness detection](../../Langlands/Representation/Aubert/General/RationalSupportCategoryExactnessDetection.md).

The corrected exactness and terminal-comparison ledgers above trace the
geometric lemma through actual induced-Jacquet and closed-subgroup Mackey
filtrations, and first adjointness through
`Langlands.Aubert.General.FirstAdjointness.equiv`. Their structural dependencies include
`GS.localRankOneClassification`, `GS.absolutelyAlmostSimpleCartanClassification`,
`Langlands.LinearAlgebra.finiteCartanClassification`,
`GS.RelativeRoot.commutativeVectorClassification` and
`GS.splitHighestWeightClassification`. The last is for finite-dimensional
algebraic representations of a split pinned group scheme.
The rational exactness closure also reaches seven generic subquotient and
morphism constants in `Classification.SupercuspidalSupport`. The ledgers
record no smooth Langlands classification theorem. The canonical exactness
ledger explicitly distinguishes Dedekind independence of monoid characters
from linear independence of characters of smooth representations.

## Family 4, finite length and the terminal module

The source is Corollary 3.9, p. 2189, with the 1996 erratum, p. 4690.
`RationalSharpConsequenceTargets` and `CanonicalRationalComplexTargets`
contain the following rational and canonical proposition pairs. The exact
class formula is for finite-length `E` of support type `{I}` and uses the
sign `(-1)^|I|`. Both forms quantify over exact class-map witnesses
and finite length of the actual `E#`. The dynamic finite-length proofs
supply the per-index class-map witnesses through
`canonicalStandardParabolicFiniteLength`, and the separate Sharp
finite-length proofs supply the terminal witness.

| Proposition stem, prefixed by `Rational` or `CanonicalRational` and suffixed by `Statement` | Exact proof or checked application | Inputs |
| --- | --- | --- |
| `SharpFiniteLength` | [`rationalSharpFiniteLength`](../../Langlands/Representation/Aubert/General/RationalSharpFiniteLength.md), [`canonicalRationalSharpFiniteLength`](../../Langlands/Representation/Aubert/General/CanonicalRationalSharpFiniteLengthProof.md) | Both dynamic finite-length proofs, the finite sum of terms in terminal degree, and closure under quotient. |
| `SharpClassFormula` | [`rationalSharpClassFormula`](../../Langlands/Representation/Aubert/General/RationalSharpClassFormulaProof.md), [`canonicalRationalSharpClassFormula`](../../Langlands/Representation/Aubert/General/CanonicalRationalSharpClassFormulaProof.md) | Rational proof uses graded vanishing, support induction–Jacquet stability, exactness detection and support association. The canonical reduction uses VI.3.5 and graded vanishing. The Euler relation evaluates the actual complex with its terminal cokernel. |
| `SharpSupportRetention` | [`rationalSharpSupportRetention`](../../Langlands/Representation/Aubert/General/RationalSharpSupportRetentionProof.md), [`canonicalRationalSharpSupportRetention`](../../Langlands/Representation/Aubert/General/CanonicalRationalSharpSupportRetentionProof.md) | Support induction–Jacquet stability and quotient closure. The canonical proof takes the VI.3.5 witness. The assertions apply to full smooth `Alg({I})`. |
| `SharpIrreducible` | [`rationalSharpIrreducible`](../../Langlands/Representation/Aubert/General/RationalSharpIrreducibleProof.md) and `canonicalRationalSharpIrreducible_of_rational` applied to that proof | Proved dynamic length, induction compatibility, K0 involutivity and the signed class formula. Nonvanishing and the length calculation apply to the actual terminal cokernel. |
| `SharpCuspidalSeries` | [`rationalSharpCuspidalSeries`](../../Langlands/Representation/Aubert/General/RationalSharpCuspidalSeriesProof.md) and `canonicalRationalSharpCuspidalSeries_of_rational` applied to that proof | The proof applies `rationalSharpCuspidalSeriesReduction`, which proves `RationalSharpCuspidalSeriesReductionStatement` using `rationalSharpCuspidalSeries_of_supportRetention_of_irreducible`, to `rationalSharpSupportRetention` and `rationalSharpIrreducible`. Full-smooth support retention and Sharp irreducibility give retention in the irreducible cuspidal series. |
| `SharpInvolution` | [`rationalSharpInvolution`](../../Langlands/Representation/Aubert/General/RationalSharpInvolutionProof.md) and `canonicalRationalSharpInvolution_of_rational` applied to that proof | Proved dynamic length, the class formula, K0 involutivity and retention in the irreducible cuspidal series. The associated support index has the same cardinality. Equality of the irreducible classes gives an actual isomorphism, with transport of outer cokernels at equal degree. |

The class-formula and support-retention proof ledgers track first
adjointness, the applicable geometric filtrations and support results. They
record no smooth Langlands classification or representation-character
independence. The length ledger records ten constants from classification
modules, all generic length, irreducibility transport or subquotient facts.
The irreducibility, series and involution proofs reach the general Weyl
proof through induction compatibility and K0 involutivity. They inherit
its geometric lemma, first and second adjointness, and distribution-character
injectivity. Their proof closures use the cuspidal embedding and support
theorems, and the same algebraic classifications and auxiliary smooth
`Representation.LanglandsClassification` facts described above. They
contain no classification by Langlands quotients.
[Sharp irreducibility dependencies](../../Langlands/Representation/Aubert/General/RationalSharpIrreducibleProof.md#transitive-representation-theoretic-dependencies),
[Sharp involution dependencies](../../Langlands/Representation/Aubert/General/RationalSharpInvolutionProof.md#transitive-dependencies).

## Family 5, actual GL specialization and the graded ring

The GL source is Aubert, Definition 2.1, Remark 2.2 and Theorem 2.3,
pp. 2184–2185. In arbitrary natural rank `n`, `R.GL.blockRootSubsetEquiv`
identifies actual simple-root subsets with upper block shapes. Its sign is
`(-1)^(n - B.length)`. The zero rank uses the empty shape, the trivial group
and the positive term. The modulus and the natural normalized induction and
Jacquet squares are proved over nonarchimedean local fields of either
characteristic. The input cocharacter is diagonal with strictly decreasing
weights. [Rational indexing](../../Langlands/Representation/Aubert/General/GeneralLinearRationalIndexing.md),
[operator bridges](gl-local-field-operator-bridges.md).

| Target or construction | Published declaration | Dependencies and scope |
| --- | --- | --- |
| All-field Haar modulus and actual normalized functors | `Langlands.Parabolic.localFieldGeneralLinearModulusCompatibility`, `R.GL.localFieldGLRationalFunctors` | The Haar module of conjugation on the full radical is the determinant-ratio character on the Levi after projection. This identifies the positive induction and inverse Jacquet half-moduli. The two natural functor squares apply to actual smooth modules. |
| `R.GL.LocalFieldGLRationalOperatorComparisonStatement` | `R.GL.localFieldGLRationalOperatorComparison` | Exact K0 intertwining from the natural squares and finite sum. Its proposition quantifies over the two dynamic finite-length statements. |
| `R.GL.LocalFieldGLRationalOperatorRealizationStatement` | [`R.GL.localFieldGLRationalOperatorRealization`](../../Langlands/Representation/Aubert/General/LocalFieldGLRationalOperatorRealizationProof.md) | Uses `R.GL.localFieldMatrixParabolicPreservation` and the natural functor squares to supply both sides' finite-length and short-exactness witnesses. Intertwines the unadjusted operators for arbitrary witnesses via exact pullback. Covers all ranks and both field characteristics. |
| Earlier p-adic operator comparison | `R.GL.padicMatrixAlternatingOperatorSpecialization`, `R.GL.rationalAlternatingOperatorComparison` | At `PadicField` scope, the specialization identifies the matrix operator with `A.alternatingOperator` and the rational comparison intertwines it with the actual rational-point operator. |
| P-adic `R.GL.RationalTheorem23Statement` | `R.GL.rationalTheorem23` | The aggregate quantifies over `hx : A.BinaryProductExactnessStatement F T`, `hl : A.GradedInductionRingLawsStatement F T hx` and `hp : A.SegmentPolynomialComparisonStatement F T hx hl` at carrier universe `max (u + 1) v`. It passes those witnesses to `R.GL.rationalWholeGradedTheorem23`, which applies `A.aubertTheorem23`. The aggregate uses `A.segmentSocleHead` for the actual segment formula with sign `(-1)^(n-k)`. |
| P-adic `R.GL.RationalWholeGradedTheorem23Statement` at the canonical witnesses | [`R.GL.rationalWholeGradedTheorem23Canonical`](../../Langlands/Representation/Aubert/General/GeneralLinearRationalTheorem23Proof.md) | Supplies `A.binaryProductExactness`, `A.gradedInductionRingLaws` and `A.segmentPolynomialComparison`. The polynomial comparison uses `Langlands.Classification.multisegmentSocleExhaustion` (Zelevinsky 1980, Theorem 6.1(c)) for surjectivity in Corollary 7.5. |
| All-field graded group and ring | `A.localFieldBinaryProductExactLength`, `A.LocalFieldGraded.GradedGrothendieckGroup`, `localFieldGradedAssociativeUnit`, `localFieldGradedCommutativity`, `inductionRing` | The three unqualified names are in `A.LocalFieldGraded`. The ring uses exact normalized induction of the external tensor product on the actual product Levi. The rank-zero unit is the trivial line. |
| All-field adjusted endomorphism | `A.LocalFieldGraded.gradedAdjustedOperator`, `A.LocalFieldGraded.localFieldGradedAdjustedMultiplicativity`, `A.LocalFieldGraded.localFieldGradedAdjustedInvolutivity` | The support sign uses the number of cuspidal factors counted with multiplicity. The exact proofs supply unital multiplication and involutivity on the full direct sum. The latter uses `R.GL.localFieldMatrixInvolutivity` and commutation of the sign with the operator. |
| `A.LocalFieldGraded.LocalFieldSegmentExchangeStatement` | [`A.LocalFieldGraded.localFieldSegmentExchange`](../../Langlands/Representation/Aubert/LocalFieldSegmentExchangeProof.md) | The unadjusted matrix operator exchanges the actual segment socle and special-head classes with sign `(-1)^(n-k)`. The support-adjusted operator exchanges them with positive sign. |
| `A.LocalFieldGraded.LocalFieldSegmentMonomialTriangularityStatement` | [`A.LocalFieldGraded.localFieldSegmentMonomialTriangularity`](../../Langlands/Representation/Aubert/LocalFieldSegmentMonomialTriangularityProof.md) | In each positive rank, a well-founded relation on irreducible classes and, for each class, a precedence-ordered product of segment socles of finite length containing it with multiplicity one, every other constituent strictly lower (Zelevinsky, Theorem 7.1). The relation is a natural-number weight built from successive highest derivatives. Uses `segmentSocleProductHighestDerivative`, `segmentSocleProductHomogeneity`, `orderedSegmentProductSocle` and `multisegmentSocleExhaustion` in `Langlands.AllFieldBZ.Classification`. |
| `A.LocalFieldGraded.LocalFieldSegmentMonomialSpanningStatement` | [`A.LocalFieldGraded.localFieldSegmentMonomialSpanning`](../../Langlands/Representation/Aubert/LocalFieldSegmentMonomialSpanningProof.md) | Integral spanning by all finite products of segment socle classes, including the empty product (spanning part of Zelevinsky, Corollary 7.5). Applies `localFieldSegmentMonomialSpanning_of_triangularity` to the triangularity theorem by well-founded induction. |
| `A.LocalFieldGraded.LocalFieldZelevinskyComparisonStatement` | [`A.LocalFieldGraded.localFieldZelevinskyComparison`](../../Langlands/Representation/Aubert/LocalFieldZelevinskyComparisonProof.md) | The proposition supplies preservation witnesses and actual heads, spans the group by segment monomials, and characterizes the involutive adjusted operator by unit, product and segment values (Aubert, Theorem 2.3). The proof uses `localFieldGradedAdjustedMultiplicativity`, `localFieldGradedAdjustedInvolutivity`, `localFieldSegmentExchange`, `localFieldSegmentMonomialSpanning` and `Langlands.AllFieldBZ.Classification.segmentHeadExistence`. Uniqueness extends agreement on segment generators to monomials by multiplicativity and to the whole group by spanning. |

The all-field rational operator realization's recorded type-and-value
traversal reaches exactly the 67 classification-module constants of
`localFieldMatrixParabolicPreservation`, listed in its proof companion.
The representation inputs include
`Langlands.AllField.Classification.normalizedInductionFiniteLength`,
`Langlands.AllField.Classification.irreducibleProductFiniteLength`,
`Langlands.AllField.Parabolic.normalizedJacquetFiniteLength` and
`Langlands.AllField.CuspidalSupport.irreducibleLeviAdmissibility`.
The all-field geometric lemma `Langlands.AllField.Geometric.padicGeometricLemma`
enters through `Langlands.AllField.CuspidalSupport.cuspidalInductionLength`.
The traversal distinguishes these length and embedding results from
Langlands-quotient and multisegment classification.
[Operator realization inventory](../../Langlands/Representation/Aubert/General/LocalFieldGLRationalOperatorRealizationProof.md),
[matrix preservation inventory](../../Langlands/Representation/Aubert/General/LocalFieldMatrixParabolicPreservationProof.md).

The all-field graded proofs add supercuspidal support and multiplicity
control through `Langlands.AllFieldBZ.glSupercuspidalEmbedding`. Adjusted
multiplicativity also uses the exact binary refinements of the alternating
sum. [Adjusted involutivity proof](../../Langlands/Representation/Aubert/LocalFieldGradedAdjustedInvolutivityProof.md),
[adjusted multiplicativity proof](../../Langlands/Representation/Aubert/LocalFieldGradedAdjustedMultiplicativityProof.md).

The all-field exchange proof computes both endpoint Jacquet tensors using
`Langlands.AllFieldBZ.Classification.segmentFullJacquet` (Zelevinsky §§3.1
and 9.1) and compares the signed class via
`R.GL.localFieldMatrixQuasicuspidalJacquetExchange`.
`R.GL.localFieldMatrixQuasicuspidalCutConstituentSupport` and
`A.LocalFieldGraded.localFieldSegmentJacquetDetection` recover equality in
exact K0 on the constituents of the increasing product.
`R.GL.localFieldMatrixInvolutivity` gives the reverse exchange and the
support adjustment uses the number of segment members counted with
multiplicity. The proof uses segment-level classification and length
and embedding results. Its closure contains no multisegment exhaustion
or Langlands-quotient classification. The all-field spanning route has
the separate highest-derivative and homogeneity results
`Langlands.AllFieldBZ.Classification.segmentSocleProductHighestDerivative`
and `Langlands.AllFieldBZ.Classification.segmentSocleProductHomogeneity`.
`Langlands.AllFieldBZ.Classification.orderedSegmentProductSocle` applies
`orderedSegmentProductSocle_of_derivatives` to these two results. It proves
Zelevinsky's Theorem 6.1(a) for precedence-ordered products of segment
socles over every nonarchimedean local field, including the empty product.
`Langlands.AllFieldBZ.Classification.multisegmentSocleExhaustion` proves
Theorem 6.1(c) over every nonarchimedean local field. It combines
`segmentSocleProductEmbedding`, the ordered socle theorem,
`unlinkedSegmentSocleProductIrreducible` (the sufficient direction of
Theorem 4.2) and `linkedSegmentSocleEmbeddingReduction`.
`linkedSegmentSocleReverseProductStructure` proves Proposition 4.6 for two
linked segment socles.
[Segment exchange proof](../../Langlands/Representation/Aubert/LocalFieldSegmentExchangeProof.md),
[highest derivative](../../Langlands/AllFieldBZ/Representation/Classification/SegmentSocleProductHighestDerivativeProof.md),
[homogeneity](../../Langlands/AllFieldBZ/Representation/Classification/SegmentSocleProductHomogeneityCheckedClosure.md),
[ordered socle](../../Langlands/AllFieldBZ/Representation/Classification/OrderedSegmentProductSocleProof.md),
[exhaustion](../../Langlands/AllFieldBZ/Representation/Classification/MultisegmentSocleExhaustionProof.md),
[linked reverse product](../../Langlands/AllFieldBZ/Representation/Classification/LinkedSegmentSocleReverseProductStructureProof.md).

The p-adic proof companion traces the two theorem closures separately.
Both reach `Langlands.Classification.twoFactorProductConstituentCommutativity`.
The multisegment exhaustion dependency in the canonical whole-ring proof
enters through the proof that supplies `hp`. The rankwise unadjusted bridge
has its own inventory.
[P-adic unadjusted bridge inventory](gl-rational-comparison-dependencies.md),
[p-adic matrix Theorem 2.3 proof](../../Langlands/Representation/Aubert/AubertTheorem23Proof.md),
[p-adic rational Theorem 2.3 proofs](../../Langlands/Representation/Aubert/General/GeneralLinearRationalTheorem23Proof.md),
[segment polynomial comparison proof](../../Langlands/Representation/Aubert/SegmentPolynomialComparisonProof.md).

## Bottlenecks

This historical list records the open inputs from Library commit
`4bd8ef92a8f330864b325814d41cb38bf51b7794` and the reductions described in
the November 2026 accounts. The matrix above gives the results at the later
inventory pin. [14 November account](general-program-proof-update-2026-11-14.md),
[16 November account](general-program-proof-update-2026-11-16.md).

1. Renard VI.3.5 (`RationalWholeCuspidalCategoryDecompositionStatement`)
   was the retained input for support decomposition, induction–Jacquet stability
   and Sharp support retention. Stability fed corrected Theorem 3.6. The same
   input gave a route to cuspidal Jacquet-factor extraction, support
   association, irreducible Jacquet detection, Jacquet vanishing, Jacquet
   cuspidality, induced cuspidal support and the rank-one Jacquet and length
   results for Corollary 1.10(b).
2. Special-vertex data or `JointSpecialCompactBasisExistenceStatement` gave
   alternate routes to extraction and its consequences. The joint-basis
   route reduced to Bruhat–Tits availability and a simultaneous standard
   basis.
3. `RationalPointsFiniteLengthAdmissibleStatement`,
   `DynamicLeviFiniteLengthAdmissibleStatement` and
   `RationalSameLeviGenericInductionIsoStatement` were inputs to the
   reduction for induced exact-K0 Weyl conjugacy. The identity fed induction compatibility, involutivity,
   both parts of Corollary 1.10, contragredient commutation, Sharp
   irreducibility and Sharp involution. Generic isomorphism reduced to
   generic irreducibility, which in turn used Renard VI.8.4 and existence of
   an irreducible induced twist.
4. `RationalCorrectedGradedVanishingStatement` was the retained input for
   the associated-Levi comparison and one input to corrected Theorem 3.6.
5. Renard VII.1.3 (`MaximalLeviSupercuspidalReducibilityStatement`) was
   the retained input for rank-one self-association.
6. `DynamicInductionFiniteLengthStatement` and
   `DynamicJacquetFiniteLengthStatement` were inputs to both canonical
   operators and the reductions for Sharp irreducibility and involution.
   The matrix GL operator comparison supplied its GL instances.
7. The inventory tracked support zero and exactness detection, Sharp finite
   length, the Sharp class formula and Sharp cuspidal-series retention. The
   November accounts document the subsequent reductions for those five
   targets.
