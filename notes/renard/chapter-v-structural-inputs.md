# Renard Chapter V: structural inputs and retained proof obligations

This is a source ledger for the common reductive-group interface used by the
general Aubert and Plancherel programs. It distinguishes assertions Renard imports
from algebraic-group or Bruhat–Tits theory from objects that must be constructed
and assertions that he proves. The ledger does not supply a Lean realization or
prove any representation-theoretic result.

The audited source is the French edition of Renard dated 9 July 2026, registered
as `renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
The original is the file
`central-library/Renard--Representations des groupes reductifs p-adiques (2026 version)--2026.pdf`.
All of Chapter V, printed pages 103–129 (PDF pages 109–135), and the
bibliography, printed pages 281–283 (PDF pages 287–289), were read.
All PDF page numbers here are one-based. No separate project errata record for
this edition was found in this audit.

The bracketed reference numbers below are **Renard's bibliography numbers**.
They report his citations, including their granularity; this note does not claim
an independent reading or verification of those cited originals. A consumer
needing a sharper external theorem statement must check that original.

## Scope and conventions

Let \(F\) be a nonarchimedean local field and \(\mathbf G\) a connected reductive
algebraic group over \(F\), with actual rational-point group \(G=\mathbf G(F)\).
The scope includes positive characteristic, nonsplit and nonquasisplit groups.
The characteristic-zero restriction in V.2.1 concerns finiteness of rational
conjugacy classes of maximal tori; it must not become a hypothesis on the whole
framework.

Fix a maximal \(F\)-split torus \(A_0\), a minimal parabolic \(P_0=M_0N_0\)
with \(M_0=Z_G(A_0)\), and a positive system with simple roots \(\Delta_0\).
Renard denotes these by subscripts \(\varnothing\). His relative Weyl group is

\[
 W_G=N_G(A_0)/Z_G(A_0)=N_G(A_0)/M_0.
\]

For a standard Levi \(M\), \(W_M=N_M(A_0)/Z_M(A_0)\), with its canonical
embedding in \(W_G\). The denominator is the centralizer. Replacing it by
\(A_0\) changes the object in general. The empty set \(\Delta_0\) is allowed;
finite indexing and subsequent constructions must cover that case.

For a nonminimal Levi with split component \(A_M\), V.3.14 explicitly warns
that \(\Delta(P)\) need not be a simple system of a root system. The root-system
assertion in V.3.7 is for a **minimal** parabolic.

## Finite ledger of externally sourced structural assertions

Each row is a source boundary, not a proposed Lean declaration or a free choice
of abstract data. Even when a cited assertion is used as an external structural
input, its groups, maps, topologies and indexing sets must be the actual objects.
The row identifiers are stable handles for consumer matrices.

| Row | Renard locator, printed / PDF pages | Structural assertion and reported external citation |
| --- | --- | --- |
| S01 | V.1, 103–104 / 109–110 | Local-field facts: normalized discrete valuation, uniformizer decomposition, finite residue field, absolute-value topology, compact open ideals and additive Haar scaling. Renard refers to [21] for the section. Choose the field, valuation and uniformizer explicitly; their defining formulas and intrinsic laws retain construction/proof obligations. |
| S02 | V.2.1, 104 / 110 | Algebraic-group structure: radicals and unipotent radicals; rationality and reductivity properties of the derived group and center; the finite central intersection and generation assertions. Section-level reference: [42]. Definitions of radical, reductive group, center and derived group are not assertions to assume in place of constructions. |
| S03 | V.2.1, 104 / 110 | Maximal tori: existence over \(F\), self-centralizing property in a reductive group, conjugacy of maximal \(F\)-split tori. Only the additional finiteness assertion for rational conjugacy classes of maximal tori is stated under characteristic zero. Section-level reference: [42]. |
| S04 | V.2.1, 104 / 110 | Rational linear embedding and independence of the induced totally disconnected rational-point topology from the embedding. Section-level reference: [42]. A Lean adapter must produce the actual topology and its required local compactness and nonarchimedean instances. The unimodularity assertion printed here has a proof later in V.5.4; see D07. |
| S05 | V.2.2, 105 / 111 | Recalled torus facts: character lattice, cocharacters and exponent pairing, coordinate group algebra, and almost-direct split/anisotropic decomposition. These occur within the algebraic-group recall boundary of V.2.1; V.2.2 gives no more precise external theorem locator. Definitions, restriction maps, dual identifications and the displayed abelianization/full-rank deductions must still be implemented and proved. |
| S06 | V.3.1, 110 / 116 | Rational Levi existence \(P=MN\), centralizer description using a split component, and transitivity of \(N\)-conjugation on Levi factors and split components. V.3's opening refers to [7] or [42], without an individual theorem number here. The semidirect notation requires actual inclusions, normalization, trivial intersection and product. |
| S07 | V.3.1–V.3.2, 110 / 116 | Finiteness of the parabolics with fixed Levi; unique opposite with intersection \(M\); characterization and conjugacy of minimal parabolics and maximal split tori. Same section-level references [7] or [42]. |
| S08 | V.3.5, 110–111 / 116–117 | \(N_G(A_M)/Z_G(A_M)=N_G(A_M)/M=N_G(M)/M\), with faithful action on the character/cocharacter lattices. Same section-level references [7] or [42]. The quotients, actions and induced identifications require actual constructions. |
| S09 | V.3.7, 111 / 117 | For a minimal parabolic, the reduced relative roots form a root system and its Weyl group identifies with the normalizer quotient: [7], Corollary 5.8 and 5.3 respectively. The root and coroot spanning assertions are also stated here; their implementation must retain the central summand described in V.3.6. |
| S10 | V.3.8–V.3.9, 111–112 / 117–118 | A semistandard parabolic has a unique Levi containing \(A_0\); all parabolics are conjugate to standard ones. Definitions of standard and semistandard are separate. The assertions use the section-level [7] or [42] boundary. |
| S11 | V.3.10–V.3.11, 112 / 118 | Semistandard intersection decompositions and the bijection between parabolics of a Levi and parabolics of \(G\) contained in the chosen parabolic, with its displayed intersection inverse. Same section-level references. Actual subgroup intersections, products and inverse laws must be exposed. |
| S12 | V.3.12, 112 / 118 | Simple roots and coroots are bases of the corresponding relative vector spaces. Same section-level references, with the root-system input of S09. Fundamental weights and coweights are constructed as dual bases, rather than supplied as unrelated data. |
| S13 | V.4.1, 118 / 124 | The Tits system and Bruhat decomposition for \(G,P_0,N_G(A_0)\) and the simple reflections. Proposition cites [7], without a narrower locator. |
| S14 | V.4.2, 118 / 124 | Part (i) concerns two individually convex subsets of the reduced roots. The corrected part (ii) concerns a closed subset and a unipotent subset in the full relative root set. Renard cites [7], 3.22. Closed, convex and unipotent subsets and the generated groups have their displayed definitions. |
| S15 | V.4.2, 118 / 124 | Standard parabolics, their Levi factors and radicals correspond to subsets of \(\Delta_0\), with uniqueness and the asserted convexity: [7], 5.12–5.18. |
| S16 | V.4.5, 119–120 / 125–126 | The bijection from the right-\(Q\) orbit set \((P\backslash G)/Q\) to \(W_M\backslash W_G/W_L\) for the stated semistandard parabolics with standard Levis. Renard refers to [7], 5.15–5.20. The arbitrary-parabolic finite-orbit corollary is then proved by conjugation. |
| S17 | Proof of V.4.6(i), 120–121 / 126–127 | Three root/length facts: length is the number of positive roots made negative; a Levi Weyl group preserves complementary positive roots; and, for \(\gamma\in\Delta_0\), \(\ell(ws_\gamma)>\ell(w)\) iff \(w\gamma\) is positive. Renard cites [43], Appendices I and II. |
| S18 | Proof of V.4.6(i), 121 / 127 | The Coxeter result giving the minimal representatives of double cosets from the length inequalities. Renard cites [9], Chapter IV, §1, Exercise 3, and also [19], Proposition 2.7.3. Renard's conversion between the subgroup and root conditions, and the remaining parts of V.4.6, are separate deductions. |
| S19 | V.5.1, 122 / 128 | Existence of a compact open maximal \(K_0\) adapted to \(A_0\), with the five stated properties: Iwasawa decomposition; Weyl representatives in \(K_0\); \(K_0\cap P=(K_0\cap M)(K_0\cap N)\); Cartan decomposition with the specified \(\widetilde C_0^+\); and the corresponding properties inside every standard Levi. V.5's opening cites [14]; no narrower locator is supplied for this theorem. |
| S20 | V.5.2(i), 123 / 129 | A basis of identity neighborhoods consisting of compact open subgroups \(K\) normal in the same \(K_0\). The theorem explicitly cites [24], §2.1. |
| S21 | V.5.2(ii), 123 / 129 | Simultaneously for all standard \(P=MN\), \(K=K_{\bar N}K_MK_N\); \(C_A\) normalizes \(K_M\), \(C_A^+\) contracts \(K_N\), and \(C_A^-=(C_A^+)^{-1}\) contracts \(K_{\bar N}\). Same [24], §2.1. The named intersections are actual subgroups. |
| S22 | V.5.2(iii), 123 / 129 | For \(m\in C_A^{++}\), \(N=\bigcup_n m^{-n}K_Nm^n\) and \(\bar N=\bigcup_n m^nK_{\bar N}m^{-n}\), together with the stated uniform containment of every compact subset for all sufficiently contracting chamber elements. Same [24], §2.1. This is a structural compact-containment input, not localization exactness. |
| S23 | V.5.2(iv), 123 / 129 | The contracting powers \(m^iK_Nm^{-i}\) and \(m^{-i}K_{\bar N}m^i\) form neighborhood bases, with the stronger uniform cofinality statement for every compact open subgroup. Same [24], §2.1. |

Here \(C_A,C_A^+,C_A^{++}\) and \(\widetilde C_0^+\) retain Renard's
definitions from V.2.5 and V.3.21–V.3.23. Their construction and comparison with
the actual character lattice are not hidden inside S19–S23.

## Library theorems for S01–S04

The S01–S04 inventory at Library `ed928d2c6d0e541ed6e61d13d9de1593cd7d84ef`
had two exceptions. The S01 row records the later proof at Library
`b7ed1d3c8234cf385ca81604276d1bf47e947877` that the matrix levels of V.1
form a neighborhood basis of \(GL_n(F)\). The S03 row records the proof at
Library `7b880ea08e242e38562403bc808a85816e61a319` of finiteness of rational
conjugacy classes of maximal tori in characteristic zero.

Unqualified names are in `Langlands.GroupScheme`. A separate check module
restated each general theorem in the original inventory
at its published statement, applied the two radical theorems over an
algebraic closure as in the S02 row, and applied the general theorems to the
standard general linear group `GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)`. A Lake build
compiled it without errors or warnings, and its point-topology theorem
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Row | Library theorems | Standard \(GL_n\) |
| --- | --- | --- |
| S01 | `Langlands.LocalField.finite_residueField` (finite residue field); `Langlands.FML.ord_surjective_nonzero` (every finite normalized order occurs at a nonzero element); `Langlands.LocalField.uniformizerUnitDecomposition`, `Langlands.LocalField.residueNormalizedMetric`, `Langlands.LocalField.maximalIdealNeighborhoodBasis` and `Langlands.HarmonicAnalysis.localFieldScalarHaarIntegral`, for either characteristic | For a positive depth \(a\), Renard's \(K_a=\mathrm{Id}_n+\mathfrak p_F^aM_n(\mathcal O_F)\), with the matrix size \(n\) and the depth kept apart. For the standard integral model `GeneralLinear.standardIntegralModel 𝒪[F] F (Fin n)`, `GeneralLinear.mem_standardIntegralModel_congruenceKernelAt_iff` characterizes the reduction kernel at depth \(a\) by the entries of the integral matrix alone. `GeneralLinear.standardCongruencePoint` and `GeneralLinear.standardCongruencePoint_matrix` send each invertible integral matrix congruent to the identity modulo \(\mathfrak p_F^a\) to a point of the congruence subgroup at depth \(a\) whose matrix is its image over \(F\). An integral matrix congruent to the identity modulo a positive power of \(\mathfrak p_F\) is invertible over \(\mathcal O_F\), since its determinant reduces to \(1\) and is therefore a unit. `LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof`, applied to this model, makes every positive level of the tower compact, open and normal in the integral points, and these levels are cofinal among identity neighborhoods. `Langlands.Conductor.principalCongruenceBasis` and `Langlands.Conductor.isCompact_principalLevelOpenSubgroup` treat the matrix levels in sizes \(n+1\), defined by entry conditions on both the matrix and its inverse. Over an ultrametric normed field, `Langlands.GeneralLinear.normCongruenceSubgroup` and `Langlands.GeneralLinear.isOpen_normCongruence` give open subgroups defined by the one-sided entry condition in the supplied norm, for radii in \((0,1)\); `Langlands.GeneralLinear.isCompact_normCongruence` gives compactness when the normed field is proper. At Library `ed928d2c6d0e541ed6e61d13d9de1593cd7d84ef` no theorem stated directly that the sets \(\mathrm{Id}_n+\mathfrak p_F^aM_n(\mathcal O_F)\) form a basis of identity neighborhoods of \(GL_n(F)\). At Library `b7ed1d3c8234cf385ca81604276d1bf47e947877`, `Langlands.GeneralLinear.matrixCongruenceNeighborhoodBasis` proves `Langlands.GeneralLinear.MatrixCongruenceNeighborhoodBasisStatement`: for every \(a\ge 1\), \(K_a\) is the carrier of a compact open subgroup of `Langlands.GeneralLinear n F`, and the \(K_a\) form a basis of identity neighborhoods. Its proof transports the congruence tower of the standard model along `GeneralLinear.rationalPointsContinuousMulEquiv`, identifying the levels with the \(K_a\) by `GeneralLinear.standardCongruenceMatrixEntry` |
| S02 | Renard identifies \(\mathbf G\) with its points over an algebraic closure and defines \(R(\mathbf G)\) and \(R_u(\mathbf G)\) there. For a smooth connected affine group over any field, its base change to an algebraic closure is smooth, affine and connected (`connectedSpace_baseChange_of_smooth_affine`), so `unipotentRadicalExistence` and `solvableRadicalExistence`, applied over the algebraic closure, give both radicals of the base change; the greatest-subgroup clauses of `IsUnipotentRadical` and `IsSolvableRadical` determine their ranges. `IsConnectedReductive` is triviality of the unipotent radical of that base change, Renard's definition of reductive. The first equivalence of `SemisimpleRadicalCharacterizationStatement` (`semisimpleRadicalCharacterization`) identifies `IsSemisimple` with triviality of the solvable radical of the base change, Renard's definition of semisimple. Separately, the same two theorems over the original field give the ground-field radicals, and `reductiveGeometricSolvableRadicalExists` gives, for a connected reductive group, a ground-field subgroup whose base change is the solvable radical over the algebraic closure, so \(R(\mathbf G)\) is defined over \(F\). `derivedSubgroupStructure` represents the derived subgroup by a closed subgroup over the field, compatible with field extension and smooth and connected when the group is; `derivedSubgroupSemisimple` makes it semisimple for connected reductive groups. `schemeTheoreticCenterExistence` and `schemeTheoreticCenterBaseChangeStatement` give the closed scheme-theoretic centre and its compatibility with field extension. `reductiveRadicalCenter` and `reductiveRadicalDerivedProduct` are the centrality, generation and finite-intersection assertions | `GeneralLinear.isConnectedReductiveStatement`; `generalLinearCenterDerived` (the centre consists of the scalar points on every test scheme, and \(SL_n\) is the derived subgroup); `generalLinearSolvableRadical` (the scalar torus in positive size and the trivial torus in size zero). The check derives that \(GL_n\) has trivial ground-field unipotent radical, that \(SL_n\) is semisimple, and that multiplication from the scalar torus and \(SL_{n+1}\) to \(GL_{n+1}\) is surjective with finite scheme-theoretic intersection |
| S03 | `maximalTorusExistence` gives a maximal torus over the original field of every smooth affine group. `maximalTorusCentralizer` gives self-centralization in a connected reductive group. `maximalSplitTorusConjugacy` gives conjugacy of maximal split tori by a rational point. [`maximalTorusRationalConjugacyFiniteness`](../../Langlands/GroupScheme/Rational/MaximalTorusRationalConjugacyFinitenessProof.md) proves `MaximalTorusRationalConjugacyFinitenessStatement` for every connected reductive group over a characteristic-zero nonarchimedean local field \(F\). A finite family of embedded maximal \(F\)-tori meets every \(G(F)\)-conjugacy class, including for nonsplit groups and tori. | The first three theorems apply to \(GL_n\) over any field. Over a characteristic-zero nonarchimedean local field, the fourth applies by `GeneralLinear.isConnectedReductiveStatement`. The separate proof [`generalLinearMaximalTorusConjugacyFiniteness`](../../Langlands/GroupScheme/Rational/GeneralLinearMaximalTorusConjugacyFinitenessProof.md) gives the same specialization. |
| S04 | `localFieldLinearTopology` gives a closed linear embedding, the agreement of the induced topology with `Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology` for every such embedding, and the Hausdorff, locally compact, totally disconnected topological group structure. `Langlands.Aubert.General.RationalPointFamily.affineRationalPoint_nonarchimedeanGroup` gives the nonarchimedean group structure. `Langlands.Aubert.General.RationalPointFamily.pointTopology` is definitionally `Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology`, so the check derives local compactness and nonarchimedeanness at that topology for every affine group locally of finite type | `GeneralLinear.rationalPointsContinuousMulEquiv` is an isomorphism of topological groups from the rational points with the canonical topology to the invertible matrices with Mathlib's topology on units, and it agrees with the algebraic equivalence `GeneralLinear.rationalPointsEquiv` |

Over an imperfect field the base change of the ground-field unipotent radical
can differ from the unipotent radical of the base change; the S02 row keeps
the two apart. The unimodularity assertion of V.2.1 stays with
D07.

## Library theorems for S05–S18

The table gives exported theorems on the actual objects for S05–S18 at
Library `ed928d2c6d0e541ed6e61d13d9de1593cd7d84ef`. Unqualified names are in `Langlands.GroupScheme`. The
[Chapter V item ledger](item-ledger-v.md) gives the scopes and source
corrections.

| Row | Statements and theorems |
| --- | --- |
| S05 | `RationalCharacterLatticeStatement` (`rationalCharacterLattice`), `GeometricRadicalCharacterRestrictionStatement` (`geometricRadicalCharacterRestriction`), `ReductiveCocenterRadicalQuotientStatement` (`reductiveCocenterRadicalQuotient`); for every torus over any field, `TorusAnisotropicPartStatement` (`torusAnisotropicPart`) and `GeometricTorusCoordinateAlgebraStatement` (`geometricTorusCoordinateAlgebra`) |
| S06 | `ParabolicRadicalTorusLeviStatement` (`parabolicRadicalTorusLevi`), `ParabolicRadicalTorusCentralizerLeviStatement` (`parabolicRadicalTorusCentralizerLevi`), `RationalLeviConjugacyStatement` (`rationalLeviConjugacy`), `ParabolicRootPresentationExistenceStatement` (`parabolicRootPresentationExistence`), `ParabolicSplitComponentLeviStatement` (`parabolicSplitComponentLevi`), `LeviSplitComponentRadicalStatement` (`leviSplitComponentRadical`), `ParabolicSplitComponentConjugacyStatement` (`parabolicSplitComponentConjugacy`), `LeviCentralizerCharacterizationStatement` (`leviCentralizerCharacterization`) |
| S07 | `LeviParabolicFiniteStatement` (`leviParabolicFinite`), `OppositeDynamicParabolicUniquenessStatement` (`oppositeDynamicParabolicUniqueness`), `MinimalParabolicSplitComponentStatement` (`minimalParabolicSplitComponent`), `MinimalParabolicLeviCentralizerStatement` (`minimalParabolicLeviCentralizer`), `MaximalSplitTorusConjugacyStatement` (`maximalSplitTorusConjugacy`), `MinimalParabolicConjugacyStatement` (`minimalParabolicConjugacy`) |
| S08 | `LeviSplitComponentCentralizerStatement` (`leviSplitComponentCentralizer`, as subgroup functors), `LeviSplitComponentNormalizerStatement` (`leviSplitComponentNormalizer`, on rational points), their conjunction with S07's finiteness `LeviSplitComponentRecallStatements` (`leviSplitComponentRecall`); over a nonarchimedean local field, `Langlands.Aubert.General.RepresentedParabolic.LeviNormalizerWeylGroupStatements` (`Langlands.Aubert.General.RepresentedParabolic.leviNormalizerWeylGroupStatements`), finiteness of \(N_G(M)/M\) and faithfulness through the norms on the centre |
| S09 | `RelativeRootSystemStatement` (`relativeRootSystem`), `RelativeWeylCoxeterStatement` (`relativeWeylCoxeter`), `RelativeRealCorootStatement` (`relativeRealCoroot`) |
| S10 | For a parabolic containing the fixed maximal split torus, `SemistandardSpectralCoverageStatement` (`semistandardSpectralCoverage`) gives a distinguished Levi factor containing the torus and `SemistandardSpectralUniquenessStatement` (`semistandardSpectralUniqueness`) its uniqueness. For the standard parabolics, `StandardParabolicEndpointsStatement` (`standardParabolicEndpoints`) and `StandardLeviSplitComponentStatement` (`standardLeviSplitComponentStatement`); conjugacy to a standard parabolic, `StandardParabolicClassificationStatement` (`standardParabolicClassification`) |
| S11 | `DynamicSemistandardIntersectionStatement` (`dynamicSemistandardIntersection`), `StandardLeviIntersectionStatement` (`standardLeviIntersection`), `RepresentedParabolicLeviIntersectionStatement` (`representedParabolicLeviIntersection`), `DynamicLeviParabolicCorrespondenceStatement` (`dynamicLeviParabolicCorrespondence`), `DynamicNestedParabolicDecompositionStatement` (`dynamicNestedParabolicDecomposition`) |
| S12 | `RelativeSimpleRootBasisStatement` (`relativeSimpleRootBasis`), `RelativeRankIdentityStatement` (`relativeRankIdentity`) and their conjunction `RelativeRankStatement` (`relativeRank`), `RelativeRealSimpleRootBasisStatement` (`relativeRealSimpleRootBasis`), `RelativeFundamentalWeightStatement` (`relativeFundamentalWeight`) |
| S13 | `RelativeTitsSystemStatement` (`relativeTitsSystem`), `TitsStandardParabolicStatement` (`titsStandardParabolic`) |
| S14 | The eight-component `RenardClosedRootSubsetStatements` is proved by `renardClosedRootSubsets`. Its intersection clauses use reduced test schemes. For V.4.2(i), `convexRootSubsetGroupIntersection` takes two individually convex subsets of the indivisible relative roots. For corrected V.4.2(ii), `unipotentRootSubsetGroupIntersection` takes a closed subset and a unipotent subset of all relative roots, with a generic cocharacter. The separate `ClosedRootSubsetGroupIntersectionStatement` encodes the closed-subset restriction of Borel–Tits §3.22(b), printed pp. 83–84 (PDF pp. 30–31), whose printed hypotheses are quasi-closedness and convex intersection. The restriction has a split \(D_4\) paper counterexample. [Chapter V issue I5](item-ledger-v.md#remarks-and-source-issues), [Borel–Tits erratum](../errata/borel-tits-1965-closed-root-intersection.md) |
| S15 | `StandardParabolicClassificationStatement`, `StandardCocharacterStatement` (`standardCocharacter`), `StandardParabolicPointsStatement` (`standardParabolicPointsStatement_proof`), `StandardParabolicRootTripleStatement` (`standardParabolicRootTriple`), `StandardParabolicRootSubsetGroupStatement` (`standardParabolicRootSubsetGroup`) |
| S16 | `SemistandardParabolicDoubleCosetStatement` (`semistandardParabolicDoubleCoset`): for two parabolics containing the fixed maximal split torus, the rational double cosets correspond to the relative Weyl double cosets of their distinguished Levi factors, through the same normalizer point on both sides. `StandardParabolicPointsStatement` gives the standard case. The arbitrary-parabolic finiteness corollary is the separate `RepresentedParabolicDoubleCosetStatement` (`representedParabolicDoubleCoset`) |
| S17 | `RelativeWeylCoxeterStatement` (`relativeWeylCoxeter`) gives a Coxeter system on the relative Weyl group whose length counts the reduced positive relative roots made negative and satisfies \(\ell(ws_a)>\ell(w)\) exactly when \(wa\) is positive. `LeviWeylPositiveRootComplementStatement` (`leviWeylPositiveRootComplement`) shows that a standard Levi Weyl subgroup preserves the positive roots outside its Levi subsystem, in the full and in the indivisible relative roots |
| S18 | For every Coxeter system and finite sets of simple indices, `Langlands.Group.RelativeWeylIndexing.minimalityLengthCriterion` characterizes the minimal elements of a double coset of standard parabolic subgroups by the simple length inequalities; `Langlands.Group.RelativeWeylIndexing.minimalityLengthCriterion_proof` proves it. The V.4.6 Lemma `StandardWeylMinimalRepresentativesStatement` is proved by `standardWeylMinimalRepresentatives`, which applies the criterion to the Coxeter system of `relativeWeylCoxeter` together with the Tits system of `relativeTitsSystem` |

A second check module restated the proved entries of the table, including the
eight-component Renard conjunction and the criterion for every Coxeter system,
with their theorems. A Lake build compiled it without
errors or warnings, and the conjunction of the listed statements depends only
on the axioms `propext`, `Classical.choice` and `Quot.sound`. The module
also applies each listed statement that quantifies first over a field, a group
and its connected reductivity to
`GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)`, with
`GeneralLinear.isConnectedReductiveStatement`. The two radical statements of S05
take the scalar torus from `generalLinearSolvableRadical` and \(SL_{n+1}\) from
`generalLinearCenterDerived`. Over a nonarchimedean local field it applies the
V.4.6 Lemma, both components of `LeviNormalizerWeylGroupStatements` and
`Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
(S19–S23). The remaining data of these statements (maximal split tori,
parabolics, Levi factors, cocharacters) stay universally quantified, so each
application holds for every such choice in \(GL_n\).

## The common special compact and basis for S19–S23

`Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
proves `JointSpecialCompactBasisExistenceStatement` for every nonarchimedean
local field of either characteristic, connected reductive group, maximal split
torus and generic cocharacter. One apartment and one special vertex give the
subgroup \(K_0=G(F)^1\cap\operatorname{Stab}(x)\) in both V.5.1 and V.5.2,
with the stabilizer taken in the building at the image of the apartment
vertex (printed pp. 122–123, PDF pp. 128–129). The proof constructs the
actual represented torus centralizer and its character comparison and
shares these between the ambient and Levi Cartan clauses.
[Statement](../../Langlands/BruhatTits/SpecialCompact/JointBasisStatement.md)
[Proof](../../Langlands/BruhatTits/SpecialCompact/JointBasisProof.md)

| Row | Conclusion at the common vertex |
| --- | --- |
| S19 | `SpecialCompactProperties` gives compact-open maximality, actual Weyl representatives and the parabolic factorization. `Iwasawa.ParabolicPointProductFamily` gives both product orders for actual parabolics. `SpecialCompactRenardComparison` identifies the double cosets with the dominant lattice image in the centralizer norm quotient. It gives finite positive product covers and uses the chamber-compatible-transversal hypothesis for the rectangular section. `SpecialLeviInheritance`, the Levi Iwasawa family and `SpecialCompactStandardLeviCompatibility` give the corresponding properties for the preimage of this same \(K_0\) in each actual standard Levi. |
| S20 | `SimultaneousStandardBasisAt` gives a single identity-neighborhood basis of compact open subgroups contained in and normal under this \(K_0\). |
| S21 | Each basis member has the three-factor Iwahori decomposition for every standard parabolic, with the Levi normalization and both weak-chamber contractions for the compatible split component. |
| S22 | Each strict-chamber element gives the two expanding unions. For a compact subset of either radical, the corresponding expanding containments hold uniformly in a sufficiently small epsilon chamber. |
| S23 | The contracting powers give bases in both radicals, with the uniform compact-open cofinality clauses for the epsilon chambers. |

`Langlands.Geometry.Building.bruhatTitsAvailability` supplies the valid
corrected Kaletha–Prasad assignment. At any special vertex of valid
assigned data, `availableSimultaneousStandardBasis` gives the compact
properties, Levi inheritance and basis for each generic cocharacter.
These declarations let consumers use either the existential common
witness or a supplied valid assignment with a specified vertex.
[Availability proof](../../Langlands/Geometry/Building/BruhatTitsAvailabilityProof.md)
[Basis proof](../../Langlands/BruhatTits/SpecialCompact/AvailableBasisProof.md)

## Definitions and deductions proved in the book

These entries prevent the external ledger from absorbing the book's arguments.
They do not assert that every elementary subfact used in an argument has already
been justified.

| Row | Source location | Retained obligation |
| --- | --- | --- |
| D01 | V.2.1–V.2.2, 104–105 / 110–111 | Construct the split component, characters, cocharacter lattices and restrictions; prove the displayed uniqueness, abelianization, finite-index/rank and duality deductions. |
| D02 | V.2.3–V.2.6, 105–108 / 111–114 | Construct \(H_G\) by valuation of actual rational characters, its kernel \({}^0G\), image \(\Lambda(G)\), exact sequence, unramified-character torus and evaluation algebra. Prove the homomorphism, openness/closedness/normality, compact/derived containment, split-torus section, lattice-index and finite-quotient conclusions. Compactness and cocompactness subfacts invoked in these arguments without an individual citation must be identified and justified separately. Unimodularity of \({}^0G\) uses that of \(G\), proved in V.5.4. |
| D03 | V.2.7, 108–109 / 114–115 | Finite unramified-twist stabilizers use Schur's lemma for representations; the orbit-torus conclusion is derived. These are representation-theoretic obligations. |
| D04 | V.3.3–V.3.6 and V.3.12–V.3.17, 110–114 / 116–120 | Construct the real vector spaces, pairings, central/relative decompositions, projections, restricted-root notation, dual bases, chambers and cones, and prove their stated comparisons and decompositions. V.3.17 includes its own proof. A general root-system premise does not supply every one of these maps or laws. |
| D05 | V.3.18–V.3.25, 114–117 / 120–123; V.5.5, 127–129 / 133–135 | The combinatorial Langlands lemma is proved at the end of the chapter, adapted from [18]. The smooth real-character, exponential and unitary unramified-torus, cone and section arguments are also retained. The nonnegative monoid quotient of V.3.24 is finitely generated. The assertion of freeness has a counterexample for \(SL_3\) (issue I2 in the item ledger). |
| D06 | V.4.3–V.4.8, 119–122 / 125–128 | Construct the Levi Weyl embedding and lift-independent conjugation, prove \(W(M,M)/W_M\simeq N_G(M)/M\), define the sets in V.4.4, and derive the arbitrary-parabolic orbit result. Implement V.4.6's equivalence with length-minimal representatives, intersection/parabolic decompositions and quotient identification, and V.4.7–V.4.8's conjugation and maximal-Levi arguments. S17–S18 cover only the cited inputs used in the proof. |
| D07 | V.5.1 corollary, 123 / 129; V.5.3–V.5.4, 123–127 / 129–133 | Prove compactness of \(G/P\) and the \(K_0\)-conjugacy corollary; the Hecke-algebra product, commutativity, generation and decomposition results; unimodularity of \(G\); and the modular-function comparisons and root-product formula. In particular unimodularity is not an additional external premise merely because it is announced in V.2.1. |
| D08 | V.5.5, 127–129 / 133–135 | Supply the finite-dimensional Euclidean projection and cone arguments, including equivalences left to the reader. Existing projection theorems can be reused with their exact closedness, convexity and nonemptiness hypotheses; this analytic step is not part of the algebraic-group or Bruhat–Tits exception. |

### Library theorems for D01–D08

The table lists selected exported proofs for D01–D08 at the same commit,
including corrected formulations and theorems that use an in-book deduction.
Unqualified names are in `Langlands.GroupScheme`. A third check module
restated the propositions named in the table with their theorems. A Lake
build compiled it without errors or warnings, and the conjunction of those
propositions depends only on `propext`, `Classical.choice` and `Quot.sound`.
The general characteristic-zero finiteness of rational maximal-torus
conjugacy classes in V.2.1 is an external input in S03. At the original
inventory commit, `generalLinearMaximalTorusConjugacyFiniteness` proved the
\(GL_n\) specialization and the general statement lacked an exact exported
proof. The S03 row records the subsequent general theorem
`maximalTorusRationalConjugacyFiniteness`.

| Row | Statements and theorems |
| --- | --- |
| D01 | `SplitComponentStatement` (`splitComponentStatement`), `RationalCharacterLatticeStatement` (`rationalCharacterLattice`), `ReductiveCocenterRadicalQuotientStatement` (`reductiveCocenterRadicalQuotient`), `GeometricRadicalCharacterRestrictionStatement` (`geometricRadicalCharacterRestriction`) |
| D02 | `Langlands.Plancherel.CommonNormKernelTopologyStatement` (`Langlands.Plancherel.commonNormKernelTopology`), `Langlands.Plancherel.RationalNormKernelUnimodularStatement` (`Langlands.Plancherel.rationalNormKernelUnimodular`), `CocharacterUniformizer.SplitTorusUniformizerSectionStatement` (`CocharacterUniformizer.splitTorusUniformizerSection`), `Langlands.Plancherel.TorusNormKernelCompactnessStatement` (`Langlands.Plancherel.torusNormKernelCompactness`), `Langlands.Plancherel.RationalNormKernelRestrictionStatement` (`Langlands.Plancherel.rationalNormKernelRestriction`), `Langlands.Plancherel.RenardCartan.SplitComponentKernelStatement` (`Langlands.Plancherel.RenardCartan.splitComponentKernel`), `Langlands.Plancherel.RenardCartan.SplitComponentLatticeStatement` (`Langlands.Plancherel.RenardCartan.splitComponentLattice`), `CharacterRestrictionStatement` (`characterRestriction`), `Langlands.Plancherel.RationalNormKernelCompactCenterStatement` (`Langlands.Plancherel.rationalNormKernelCompactCenter`) |
| D03 | `Langlands.CuspidalSupport.RationalTwistStabilizerFiniteStatement` (`Langlands.CuspidalSupport.rationalTwistStabilizerFinite`), `Langlands.CuspidalSupport.RationalInertiaOrbitTorusStatement` (`Langlands.CuspidalSupport.rationalInertiaOrbitTorus`) |
| D04 | `RenardRootConventionStatement` (`renardRootConvention`), `Langlands.Aubert.General.RepresentedParabolic.LeviNormalizerWeylGroupStatements` (`Langlands.Aubert.General.RepresentedParabolic.leviNormalizerWeylGroupStatements`), `LeviSplitComponentCentralizerStatement` (`leviSplitComponentCentralizer`), `LeviSplitComponentNormalizerStatement` (`leviSplitComponentNormalizer`), `LeviSplitComponentRecallStatements` (`leviSplitComponentRecall`), `RelativeCentralDirectionsStatement` (`relativeCentralDirections`), `RelativeCharacterRootComplementStatement` (`relativeCharacterRootComplement`), `RelativeSplitCentralDirectionsStatement` (`relativeSplitCentralDirections`), `RenardLeviCentralDecompositionStatement` (`renardLeviCentralDecomposition`), `LeviSplitComponentInclusionStatement` (`leviSplitComponentInclusion`), `LeviCentralCompatibilityStatements` (`leviCentralCompatibility`), `RelativeRankStatement` (`relativeRank`), `RelativeSimpleRootBasisStatement` (`relativeSimpleRootBasis`), `RelativeRankIdentityStatement` (`relativeRankIdentity`), `RelativeRealSimpleRootBasisStatement` (`relativeRealSimpleRootBasis`), `RelativeFundamentalWeightStatement` (`relativeFundamentalWeight`), `StandardLeviCentralDirectionsStatement` (`standardLeviCentralDirections`), `StandardLeviRealDecompositionStatement` (`standardLeviRealDecomposition`), `StandardLeviCharacterAnnihilatorStatement` (`standardLeviCharacterAnnihilator`), `ParabolicChamberLinearAlgebraStatement` (`parabolicChamberLinearAlgebra`), `ParabolicSplitComponentChamberStatement` (`parabolicSplitComponentChamber`), `ParabolicChamberStatement` (`parabolicChamber`), `CorootChamberUnipotentRootsStatement` (`corootChamberUnipotentRoots`), `Langlands.BruhatTits.Cartan.RenardLeviCones.LeviChamberTopologyStatement` (`Langlands.BruhatTits.Cartan.RenardLeviCones.leviChamberTopology`) |
| D05 | `LanglandsCombinatorialDecompositionStatement` (`langlandsCombinatorialDecomposition`), `Langlands.Renard.ConeProjectionStatements` (`Langlands.Renard.coneProjectionStatements`), `Langlands.Plancherel.RationalSmoothRealDescentStatement` (`Langlands.Plancherel.rationalSmoothRealDescent`), `Langlands.Plancherel.RationalComplexParameterStatement` (`Langlands.Plancherel.rationalComplexParameter`), `Langlands.Plancherel.RationalCharacterTensorParameterStatement` (`Langlands.Plancherel.rationalCharacterTensorParameterBijective`), `Langlands.Plancherel.RationalImaginaryParameterQuotientStatement` (`Langlands.Plancherel.rationalImaginaryParameterQuotient`), `Langlands.Plancherel.RationalUnramifiedBasisChartIndependenceStatement` (`Langlands.Plancherel.rationalUnramifiedBasisChartIndependence`), `Langlands.Plancherel.RationalUnramifiedComplexLieGroupStatement` (`Langlands.Plancherel.rationalUnramifiedComplexLieGroup`), `Langlands.Plancherel.RationalUnramifiedComplexExponentialStatement` (`Langlands.Plancherel.rationalUnramifiedComplexExponential`), `Langlands.Plancherel.RationalUnitaryUnramifiedSubmanifoldStatement` (`Langlands.Plancherel.rationalUnitaryUnramifiedSubmanifold`), `Langlands.Plancherel.RationalUnramifiedComplexTorusStatement` (`Langlands.Plancherel.rationalUnramifiedComplexTorus`), `Langlands.BruhatTits.Cartan.RenardLeviCones.LeviConePartitionStatement` (`Langlands.BruhatTits.Cartan.RenardLeviCones.leviConePartition`), `Langlands.Aubert.General.RepresentedParabolic.GeneralizedJacquetContractingRangeStatement` (`Langlands.Aubert.General.RepresentedParabolic.generalizedJacquetContractingRange`), `Langlands.Plancherel.RenardCartan.FullLatticeRepresentativeStatement` (`Langlands.Plancherel.RenardCartan.fullLatticeRepresentative`), `Langlands.Plancherel.RenardCartan.RenardDominantComparisonStatement` (`Langlands.Plancherel.RenardCartan.renardDominantComparison`), `SimpleRootSplitCentralImageStatement` (`simpleRootSplitCentralImage`), `CocharacterUniformizer.QuotientComparisonStatement` (`CocharacterUniformizer.quotientComparison`), `CocharacterConeFiniteGenerationStatement` (`cocharacterConeFiniteGeneration`), `CocharacterUniformizer.ConeQuotientComparisonStatement` (`CocharacterUniformizer.coneQuotientComparison`), `CocharacterUniformizer.StandardLeviStrictImageStatement` (`CocharacterUniformizer.standardLeviStrictImage`), `CocharacterUniformizer.StandardLeviStrictQuotientPartitionStatement` (`CocharacterUniformizer.standardLeviStrictQuotientPartition`), `CocharacterUniformizer.ConeQuotientFiniteGenerationStatement` (`CocharacterUniformizer.coneQuotientFiniteGeneration`), `CocharacterUniformizer.LeviUniformizerNormKernelStatement` (`CocharacterUniformizer.leviUniformizerNormKernel`), `Langlands.Aubert.General.RationalPointFamily.RationalCompactRestrictionCuspidalStatement` (`Langlands.Aubert.General.RationalPointFamily.rationalCompactRestrictionCuspidal`) |
| D06 | `StandardLeviConjugationStatement` (`standardLeviConjugation`), `StandardLeviNormalizerQuotientStatement` (`standardLeviNormalizerQuotient`), `Langlands.Aubert.General.RepresentedParabolic.LeviNormalizerFiniteQuotientStatement` (`Langlands.Aubert.General.RepresentedParabolic.leviNormalizerFiniteQuotient`), `StandardWeylElementaryChainStatement` (`standardWeylElementaryChain`), `StandardMaximalLeviWeylStatement` (`standardMaximalLeviWeyl`), `SemistandardParabolicDoubleCosetStatement` (`semistandardParabolicDoubleCoset`), `StandardParabolicPointsStatement` (`standardParabolicPointsStatement_proof`), `RepresentedParabolicDoubleCosetStatement` (`representedParabolicDoubleCoset`), `StandardWeylMinimalRepresentativesStatement` (`standardWeylMinimalRepresentatives`), `Langlands.Aubert.General.RepresentedParabolic.RepresentedGeometricLemmaGeometryStatement` (`Langlands.Aubert.General.RepresentedParabolic.representedGeometricLemmaGeometry`), `MaximalLeviParabolicCountStatement` (`maximalLeviParabolicCount`), `MaximalLeviParabolicFamilyStatement` (`maximalLeviParabolicFamily`), `MaximalLeviContainmentStatement` (`maximalLeviContainment`) |
| D07 | `Langlands.Aubert.General.RepresentedParabolic.ArbitraryParabolicQuotientCompactStatement` (`Langlands.Aubert.General.RationalPointFamily.arbitraryParabolicQuotientCompact_of_dynamicTheorems`), `Langlands.BruhatTits.SpecialCompactParabolicConjugacyStatement` (`Langlands.BruhatTits.specialCompactParabolicConjugacy`), `Langlands.Hecke.IwahoriHeckeDecompositionStatement` (`Langlands.Hecke.iwahoriHeckeDecomposition`), `Langlands.Hecke.IwahoriHeckeSubalgebraFinitenessStatement` (`Langlands.Hecke.iwahoriHeckeSubalgebraFiniteness`), `Langlands.Aubert.General.RationalPointFamily.RationalReductiveUnimodularityStatement` (`Langlands.Aubert.General.RationalPointFamily.rationalReductiveUnimodularity`), `Langlands.Aubert.General.RationalPointFamily.RationalParabolicModulusStatement` (`Langlands.Aubert.General.RationalPointFamily.rationalParabolicModulus`), `Langlands.Aubert.General.RationalPointFamily.RationalOppositeHaarReciprocityStatement` (`Langlands.Aubert.General.RationalPointFamily.rationalOppositeHaarReciprocity`), `Langlands.Aubert.General.RationalPointFamily.DynamicUnipotentHaarDeterminantStatement` (`Langlands.Aubert.General.RationalPointFamily.dynamicUnipotentHaarDeterminant`), `DynamicAdjointDeterminantFormulaStatement` (`dynamicAdjointDeterminantFormula`), `Dynamic.AdjointDeterminantTorusRestrictionStatement` (`Dynamic.adjointDeterminantTorusRestriction`) |
| D08 | `Langlands.Renard.ConeProjectionStatements` (`Langlands.Renard.coneProjectionStatements`) |

The item ledger records the following scope and source comparisons for the
proofs in the table.

- **D04, V.3.13 (I4).** The Levi real decomposition uses the roots projected
  into the annihilator of the Levi coroots, equivalently restricted to the
  Levi split component. The ambient roots in the printed formula need not
  belong to that annihilator.
- **D05, V.3.21.1 and V.3.23–V.3.25 (I1–I2).**
  `leviConePartition` partitions the image of the nonnegative split-component
  cone modulo its common norm kernel. The formula as an equality in the
  original group fails for \(\operatorname{diag}(1,u)\) in the upper
  Borel of \(GL_2\), with \(u\) a unit different from \(1\).
  `renardDominantComparison` gives a finite positive product cover that may
  have repetitions. The rectangular dominant section with nonrepeating
  products requires `IsChamberCompatibleTransversal`.
  `cocharacterConeFiniteGeneration` and
  `CocharacterUniformizer.coneQuotientFiniteGeneration` give finite
  generation in V.3.24. For \(SL_3\), the nonnegative simple-root coordinates
  are \(\{(p,q)\in\mathbb N^2:p\equiv q\pmod 3\}\), whose atoms
  \((3,0),(0,3),(1,1)\) satisfy \((3,0)+(0,3)=3(1,1)\).
  In V.3.25, `CocharacterUniformizer.leviUniformizerNormKernel` identifies
  the kernel of the map from the Levi uniformizer subgroup into
  \(G/{}^0G A_G\), embeds \(C_A/(C_{A_G}(C_A\cap{}^0G))\) in that finite
  quotient, and produces a point of \(C_A^{++}\cap{}^0G\). It takes a
  power of a strict uniformizer point using the finite quotient index and
  removes the central uniformizer factor, which has zero order on the
  complementary simple characters. Renard uses V.3.25 in VI.2.1(c)
  implies (a) to choose a contracting point. The Lean proof
  `rationalCompactRestrictionCuspidal` chooses a standard cocharacter,
  corrects it into the ambient norm kernel by `normKernelCocharacter`,
  and evaluates it at a field unit whose powers tend to zero.
- **D07, V.5.3 (I6).** `iwahoriHeckeDecomposition` proves the seven-clause
  module form. The separate `iwahoriHeckeSubalgebraFiniteness` assumes
  (P) for every dominant representative. Conjugation contracts the
  positive radical intersection, inverse conjugation contracts the
  opposite intersection, and conjugation normalizes the Levi intersection.
  The printed subalgebra Lemma without (P) has the paper counterexample
  recorded in the item ledger. Its support step is proved in general by
  `Langlands.Hecke.HeckeAlgebra.Corner.finiteGenerationObstruction`
  (item ledger, issue I6).
- **D08, V.5.5 (I3).** The cone projection Proposition uses a nonempty,
  convex, open cone in a finite-dimensional real inner product space.
  Its equivalence with (iii) requires \(C\ne E\), since for \(C=E\)
  the presence of zero forces the strict dual cone to be empty.
  The Lean Corollary constructs the projection onto the closure of the
  primal cone. The angle inequality at \(v_0+\omega_j\) shows that the
  coefficient of \(\alpha_j\) in \(v_0-v\) is nonnegative.
  Testing at zero and \(2v_0\) gives orthogonality. This proof includes
  the empty basis, where \(C=E=\{0\}\). For the comparison with the
  printed dual-cone display in positive dimension, the strict dual has
  nonnegative coefficients with at least one positive coefficient. Its
  closure permits all coefficients to vanish.

Choosing actual quotients, subgroup inclusions, conjugation maps, orderings,
representatives and sections also entails their well-definedness and intrinsic
laws. A finite orbit bijection alone does not construct a total ordering
compatible with orbit closure. Such ordering and closure properties must be
stated and proved where the support filtration consumes them.

Exactness, finite-length preservation, adjunctions, the geometric lemma,
cuspidal support, Weyl invariance on representation Grothendieck groups and
Langlands classification are representation-theoretic results. None is an
external structural field authorized by S01–S23. The standalone Aubert program's
permission to use classification does not identify classification with one of
these structural rows.

## Modulus orientation and available generic constructions

Renard V.5.4 proves unimodularity and then
\(\delta_{P\backslash G}(m)=\delta_G(m)/\delta_P(m)=\delta_P(m)^{-1}\).
For the minimal parabolic \(P_\varnothing\) and \(a\in A_\varnothing\), the
quotient modulus is the product

\[
 \delta_{P\backslash G}(a)
 =\prod_{\gamma\in\Sigma(P_\varnothing)}
   |\gamma(a)|_F^{\,m_\gamma+2m_{2\gamma}}.
\]

The rendered lemma on printed pp. 126–127 (PDF pp. 132–133) gives
\(\delta_P(m)^{-1}=\delta_N(m)^{-1}=\delta_{\bar N}(m)\).
The overbar is on the final radical.

For an arbitrary standard parabolic, the determinant of conjugation on the
Lie algebra of \(N\), restricted to its split component \(A_M\), uses every
weight \(\alpha\) in \(\Sigma'(P)\) with multiplicity \(\dim\operatorname{Lie}(N)_\alpha\).
The two-term exponent collects the weights \(\gamma\) and \(2\gamma\) on a
minimal-parabolic ray. A nonminimal example in split \(G_2\) has a third
weight \(3\gamma\), which contributes its own factor to the determinant.
The weight formula and the example are in
[AdjointDeterminantTorusRestrictionStatement](../../Langlands/GroupScheme/Dynamic/AdjointDeterminantTorusRestrictionStatement.md).

The following current Library constructions can be reused by their Lean names.
Their companion Markdown was inspected for this note. This table records
declaration scope, rather than a new acceptance or publication audit.

| Module / declarations | Actual construction and limits |
| --- | --- |
| [`Langlands.Group.HaarModulus`](../../Langlands/Group/HaarModulus.md): `Langlands.HaarModulus.normalizerConj`, `normalizerCharacter`, `normalizerCharacter_smul_map`, `integral_normalizerConj_symm` | For an actual subgroup \(U\) of a topological group and locally compact \(U\), constructs conjugation and its positive character. With \(c\) its value and \(\alpha(u)=gug^{-1}\), the convention is \(c\,\alpha_*\mu=\mu\) and \(\int f(\alpha^{-1}u)\,d\mu=c\int f(u)\,d\mu\). It requires no Hausdorff assumption. Identification with Renard's quotient/root modulus remains a bridge to prove. |
| Same module: `restrictCharacter`, `halfCharacter`, `inverseHalfCharacter`, and the `closed…` wrappers | Restricts the actual normalizer character along a normalizing subgroup; constructs canonical positive half and inverse half characters and proves square laws. Nonarchimedeanness gives the proved open-kernel and smooth-twist results. Closed-subgroup wrappers use ambient local compactness and subgroup closedness. Positive half is the generic induction normalization and inverse half the localization normalization; the reductive specialization still needs the modulus bridge. |
| [`Langlands.Representation.Geometric.GeneralIntersections`](../../Langlands/Representation/Geometric/GeneralIntersections.md): `Langlands.Geometric.General.intersectionIn`, `intersectionEquivContinuous`, `SixDecomposable` | Constructs actual subgroup intersections and continuous conjugation equivalences. `SixDecomposable` is a predicate expressing six product equalities, not a proof that reductive parabolics satisfy them. |
| [`Langlands.Representation.Geometric.GeneralCorrectionCharacters`](../../Langlands/Representation/Geometric/GeneralCorrectionCharacters.md): `Langlands.Geometric.General.haarCorrectionCharacter` | Constructs correction characters from the actual Haar moduli of closed subgroups and intersections, with square and open-kernel laws. Supplies no orbit-piece comparison or geometric-lemma proof. |
| [`Langlands.Representation.Jacquet.Localization`](../../Langlands/Representation/Jacquet/Localization.md): `Langlands.Jacquet.Localization.relations`, `Coinvariants`, `mk`, `action`, `map`, `smoothFunctor` | Constructs the actual quotient by the span of \(\rho(u)v-\theta(u)v\), the normalizing-subgroup action, maps and smoothness descent over a commutative ring, with independent group and carrier universes. This is not an exactness proof. |
| [`Langlands.Topology.CompactOpen.NeighborhoodBasis`](../../Langlands/Topology/CompactOpen/NeighborhoodBasis.md) and [`Langlands.Topology.Nonarchimedean.Subgroup`](../../Langlands/Topology/Nonarchimedean/Subgroup.md): `Langlands.compactOpenSubgroupBasis`, `Langlands.subgroupNonarchimedean` | Generic topology tools. The common special-vertex theorem above gives the stronger S20–S23 package on connected reductive rational points. |

`Langlands.RootWeightConeDecompositionStatement` is a proposition target, not
a proof. The block-permutation constructions `Langlands.Geometric.blockWeyl`
and `MinimalRepresentatives` do not provide the general relative Weyl group.
This note does not establish a general reductive realization or any closing
proof.

## Use by the Aubert and Plancherel consumers

Use one common actual-group interface. For every structural field a consumer
uses, record the ledger row, exact source hypothesis, actual Lean declaration
and realization, and the proof/publication status of the required bridge.
If no declaration exists, record that missing construction explicitly.
Consumer-specific normalizations require their own comparison theorems.
This note supplies the common source column; it is not the completed consumer
matrix or the final theorem-classification matrix of either program.

The Aubert adapter and the relative-Weyl modules can implement one shared
realization without duplicating the generic subgroup constructions. The Aubert
notes are in `notes/aubert/`, the Plancherel notes in `notes/plancherel/`.

This focused Chapter V ledger refines the preliminary V.1–opening-V.2.3
classifications in [the initial passage audit](initial-passages.md), especially
the treatment of unimodularity, and supplements the navigation in
[the Renard coverage note](coverage.md). Those notes' historical reading extents
are not a claim that the present audit was already available.

## Renard bibliography keys used here

These are bibliographic identifications transcribed from the audited Renard
edition, rather than independently audited source registrations:

- [7] Borel–Tits, *Groupes réductifs*, IHÉS Publications Mathématiques 27
  (1965), 55–150.
- [9] Bourbaki, *Groupes et algèbres de Lie*, Chapters IV–VI, Hermann, 1968.
- [14] Bruhat–Tits, *Groupes réductifs sur un corps local*, IHÉS Publications
  Mathématiques 41 (1972), 5–251.
- [18] Carmona, *Sur la classification des modules admissibles irréductibles*,
  Lecture Notes in Mathematics 1020 (1983), 11–34.
- [19] Carter, *Finite Groups of Lie Type*, 1993 reprint of the 1985 original.
- [21] Cassels–Fröhlich, editors, *Algebraic Number Theory*, 1986 reprint of 1967.
- [24] Deligne, *Le “centre” de Bernstein*, in *Representations of Reductive
  Groups over a Local Field*, 1984, 1–32.
- [42] Springer, *Linear Algebraic Groups*, second edition, 1998.
- [43] Steinberg, *Lectures on Chevalley Groups*, Yale, 1968, notes by
  Faulkner and Wilson.
