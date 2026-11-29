# Group-scheme ledger: milestones and algebraic interfaces

This note, dated 10 November 2026, is the index of the source-to-declaration ledger of the algebraic and reductive
group-scheme program. The eight family ledgers listed below cover the
thematic families. This note records:

- the evidence for the contract's first milestone (`GL_n`, and the non-split torus
  `Res_{ℂ/ℝ} 𝔾_m` with finite separable Weil restriction);
- the evidence for the field layer that follows it (the rational structure theorems and the
  noncommutative non-split unitary example `U(1,1)`);
- the algebraic interfaces that the contract asks the program to export;
- the status changes since the family ledgers' commits, and the remaining limitations.

The original snapshot used Library commit `86ea837f8bbc2362833af96e434e544dd1a892bd`. "Field group" means a group scheme
over `Spec k` for a field `k : Type u`. The unitary relative-root update uses Library
commit `7ae0d83b7cb2ad9aaca52ada487b3a5d3314323a`. The field and integral proof update
uses Library commit `5704217a2667191d63b37f0e85a2da41c15b21d2`. The rational and
Galois comparisons use Library commit `2f86a99eb5616254ac5b9c399603c9bbbea15f7a`.

**Names and modules.** Each table is written in a namespace `N`, which is
`Langlands.GroupScheme` unless the section states another one. A Lean name `X` in a table
denotes the declaration that Lean's name resolution finds for `X` inside `namespace N`: `N.X`
if it exists, otherwise `X` in the nearest enclosing namespace of `N` that has it, and finally
the root name `X` (this is how Mathlib names such as `CommRingCat.of` or `AlgEquiv.refl` are
meant). A projection such as `GeneralLinear.reductiveStatement.1` is the first component of the
theorem so resolved. Mathematical notation such as `GL_n`, `X^*(T_E)` or `det(Ad on Lie U)` is
also set in code font; it is not a Lean name. Module paths are relative to `Langlands/GroupScheme/` unless
they start with `Langlands/` or the section states another base directory. The section "How
the names were checked" describes the mechanical check of these conventions.

## The family ledgers

Each family ledger describes the Library commit shown here. The section "Status changes
since the family ledgers" lists every row whose status differs at `86ea837f`.

| Family | Ledger note | Commit described |
| --- | --- | --- |
| 1. Group-scheme and affine foundations | [ledger-family-1-foundations.md](ledger-family-1-foundations.md) | `f2c5495` |
| 2. Tori and multiplicative type | [ledger-family-2-tori.md](ledger-family-2-tori.md) | `e449cde` |
| 3. Unipotent structure and geometric reductivity | [ledger-family-3-unipotent-reductive.md](ledger-family-3-unipotent-reductive.md) | `f2c5495` |
| 4. Absolute structure over fields | [ledger-family-4-absolute.md](ledger-family-4-absolute.md) | `e449cde` |
| 5. Rational structure | [ledger-family-5-rational.md](ledger-family-5-rational.md) | `f2c5495` |
| 6. Galois and central structure | [ledger-family-6-galois-central.md](ledger-family-6-galois-central.md) | `e748734` |
| 7. Split realization and classification | [ledger-family-7-split-classification.md](ledger-family-7-split-classification.md) | `18a1f10` |
| 8. Relative structure over general bases | [ledger-family-8-relative.md](ledger-family-8-relative.md) | `f2c5495` |

A row reference such as "fam5 D7" means row D7 of the family-5 ledger.

## Status codes and evidence

This note uses its own codes. They are defined here and do not depend on any other note.

- **D (definition or internal result).** A published construction, or a published theorem
  that is not a proposition declaration (it has binders and no `…Statement` names it). The
  row lists its hypotheses. The evidence is the declaration and its module.
- **P (published proof).** The Library contains a theorem whose type is exactly the named
  proposition declaration `S`. The evidence is that theorem and its module.
- **I (instance).** No proposition declaration states the assertion. A published theorem with
  binders, applied to published data, gives a term whose type is the assertion. The row gives
  that term.
- **C (composite, not published).** A proposition declaration `S` states the assertion and no
  published theorem has type `S`. A term built only from published theorems has type `S`. The
  composite is not itself in the Library.
- **O (open).** A proposition declaration states the assertion, and no published proof and no
  composite from published results is known. A proof outside the Library does not change this
  status.
- **M (missing).** No Lean declaration states the assertion.

The original snapshot's P rows, I terms and C terms were type-checked
(`example : S := proof`, or the displayed term) at Library commit `86ea837f`.
The last run had no errors or warnings.
Its 64 `#print axioms` lines show only `propext`, `Classical.choice` and `Quot.sound`.
The last section describes the separate name and module checks for that snapshot.
The dated updates give the evidence for the changed rows. The published theorem
itself is the public evidence for each P row.

"Published" means: in the Library.

Source locators use these registered sources, cited by source id:

- `milne-2017-algebraic-groups`: J. S. Milne, *Algebraic Groups* (2017). PDF page = printed
  page + 16.
- `milne-2022-algebraic-groups`: the 2022 corrected reprint. PDF page = printed page + 11.
- `conrad-2014-reductive-group-schemes`: B. Conrad, *Reductive group schemes* (2014). Printed
  page = PDF page.
- `conrad-gabber-prasad-2015-pseudo-reductive`: Conrad, Gabber and Prasad, *Pseudo-reductive
  groups*, 2nd edition (2015). PDF page = printed page + 26.
- `kaletha-prasad-2023-bruhat-tits-new-approach`: Kaletha and Prasad, *Bruhat–Tits theory: a
  new approach* (2023). PDF page = printed page + 31.
- `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`: the Clay Mathematics Proceedings
  volume 4 (2005), containing Milne's *Introduction to Shimura varieties*. PDF page = printed
  page + 12.
- `mumford-fogarty-kirwan-1994-git-3rd`: Mumford, Fogarty and Kirwan, *Geometric invariant
  theory*, 3rd edition (1994). PDF page = printed page + 12.
- `borel-tits-1965-groupes-reductifs`: Borel and Tits, *Groupes réductifs* (1965).

## Milestone 1(a): `GL_n`, its dynamic subgroups and base change

In this section `N = Langlands.GroupScheme.GeneralLinear`; so `blockLimitHom` means
`Langlands.GroupScheme.GeneralLinear.blockLimitHom`, while `dynamicGeometricUnipotentRadical`,
which has no `GeneralLinear` version, means `Langlands.GroupScheme.dynamicGeometricUnipotentRadical`.

The construction is `GeneralLinear.groupScheme n R` (`GeneralLinear`), the
matrix-coordinate group scheme over `Spec R` for every `R : CommRingCat.{u}` and every finite
type `n : Type` with decidable equality. In universe `0` this includes `R = ℤ`, and every
`GL_n` over a ring in universe `0` is a base change of it by the row on base change. No
general integral-model theory is used. `GeneralLinear.pointsEquiv n R T` is a group
isomorphism between the points `T ⟶ GL_n` on a test scheme `T` over `Spec R` and the
invertible `n × n` matrices over `Γ(T, ⊤)`.

The dynamic subgroups are taken for the diagonal cocharacter `GeneralLinear.diagonalCocharacter`
(`Dynamic/GeneralLinear`) given by a weight function `e : n → ℤ`. The block parabolic, block
Levi and block unipotent subgroups are the closed subgroups of matrices of the block shape
determined by `e`.

| Assertion | Lean declaration (module) | Status and evidence |
| --- | --- | --- |
| `GL_n` is smooth over every base ring | `GeneralLinear.SmoothStatement` (`GeneralLinearSmoothStatement`) | P: `GeneralLinear.smoothStatement` (`GeneralLinearSmoothProof`). fam1 B6 |
| `GL_n` over every field is connected reductive (Milne 2017, Lemma 19.16 and Example 19.19, printed p.401, PDF 417), and `GL_n` over every ring is reductive in Conrad's sense (Conrad 2014, Definition 3.1.1, p.81) | `GeneralLinear.ReductiveStatement` = `IsConnectedReductiveStatement ∧ IsReductiveStatement` (`Reductive/GeneralLinearStatement`) | P: `GeneralLinear.reductiveStatement` (`Reductive/GeneralLinearProof`). Both components are P. `GeneralLinear.isConnectedReductiveStatement` (`Reductive/GeneralLinearIsConnectedReductiveProof`) and `GeneralLinear.isReductiveStatement` (`Reductive/GeneralLinearIsReductiveProof`) |
| Geometric reductivity in Haboush's sense: over an algebraically closed field `k`, for every matrix representation `ρ` of `GL_n` on `k^m` and every nonzero fixed vector `v`, there is a homogeneous invariant polynomial `F` of positive degree with `F(v) ≠ 0` (Mumford–Fogarty–Kirwan, appendix to Chapter 1, §A, definition (iii), printed p.191, PDF 203; Theorem A.1.0, printed p.192, PDF 204) | the conclusion of `ReductiveGeometricReductivityStatement` (`Reductive/GeometricReductivityStatement`, fam3 F9) for `GeneralLinear.groupScheme n (CommRingCat.of k)` | I: `reductiveGeometricReductivity k _ (GeneralLinear.reductiveStatement.1 k n).isPseudoReductive m ρ v hv hfix`, with `reductiveGeometricReductivity` from `Reductive/GeometricReductivityProof` |
| Dynamic subgroups: `P(λ)`, `Z(λ)`, `U(λ)` of the diagonal cocharacter and of block shapes, described by matrix entries on points over every test `T`; the limit map on points; the Levi decomposition of `P(λ)` on points (CGP Example 2.1.1, pp.45–47, PDF 71–73; Lemma 2.1.5, pp.50–51; Proposition 2.1.8(2), p.53) | `GeneralLinear.DynamicStatement` (`Dynamic/GeneralLinearStatement`), the conjunction of `DiagonalCocharacterDynamicStatement`, `BlockShapeDynamicStatement`, `DiagonalCocharacterLimitStatement`, `DiagonalCocharacterLeviDecompositionStatement`, `BlockShapeLimitStatement` | P: `GeneralLinear.dynamicStatement` (`Dynamic/GeneralLinearProof`). fam4 C12, fam8 F2. All five components are P. In order, `diagonalCocharacterDynamic` (`Dynamic/GeneralLinearDiagonalCocharacterDynamicProof`), `blockShapeDynamic` (`Dynamic/GeneralLinearBlockShapeDynamicProof`), `diagonalCocharacterLimit` (`Dynamic/GeneralLinearDiagonalCocharacterLimitProof`), `diagonalCocharacterLeviDecomposition` (`Dynamic/GeneralLinearDiagonalCocharacterLeviDecompositionProof`) and `blockShapeLimit` (`Dynamic/GeneralLinearBlockShapeLimitProof`) |
| Inclusions: `P(λ)`, `Z(λ)`, `U(λ)` are represented by the closed subgroups `blockParabolicHom`, `blockLeviHom`, `blockUnipotentHom` | `GeneralLinear.isRepresentedBy_parabolic_diagonalCocharacter`, `isRepresentedBy_centralizer_diagonalCocharacter`, `isRepresentedBy_unipotent_diagonalCocharacter`, `exists_isClosedSubgroup_isRepresentedBy_diagonalCocharacter` (`Dynamic/GeneralLinearRepresentability`) | D, over every `R : CommRingCat` and every `e : n → ℤ` |
| Limit map, Levi section, kernel and semidirect product: `blockLimitHom : P → Z` agrees with the dynamic limit on every test (`pointsEquiv_blockLimitHom`); `blockLeviToParabolic` is a section of it; `blockUnipotentIsoKernel : U ≅ ker(blockLimitHom)`; `blockMultiplicationIso : U ×_R Z ≅ P` is matrix multiplication on points | `GeneralLinear.blockLimitHom`, `blockLeviToParabolic`, `blockLeviToParabolic_comp_blockLimitHom`, `blockUnipotentIsoKernel`, `blockUnipotentIsoKernel_hom_comp`, `blockMultiplicationIso` (`Dynamic/GeneralLinearDecomposition`) | D, over every `R : CommRingCat`. These instantiate the general maps of `Dynamic/SchemeDecomposition` (fam8 F2) |
| Over a field, the block unipotent subgroup is the geometric unipotent radical of the block parabolic | `IsGeometricUnipotentRadical ((GeneralLinear.blockUnipotentIsoKernel n (CommRingCat.of k) e).hom ≫ kernelι (GeneralLinear.blockLimitHom n (CommRingCat.of k) e))` | I: `dynamicGeometricUnipotentRadical` (proof of `DynamicGeometricUnipotentRadicalStatement`, `Dynamic/GeometricUnipotentRadicalProof`, fam4 C6) applied to `GeneralLinear.reductiveStatement.1 k n` and the parabolic and unipotent representability theorems above |
| Base change: `(GL_{n,R})_{R'} ≅ GL_{n,R'}` for every morphism `b : Spec R' ⟶ Spec R`, and the formation of `P(λ)`, `Z(λ)`, `U(λ)` and of the block subgroups commutes with it (Conrad 2014, paragraph after Example 4.1.9, p.114) | `GeneralLinear.baseChangeIso n b` (`Reductive/GeneralLinear`); `GeneralLinear.parabolic_diagonalCocharacter_baseChange`, `centralizer_diagonalCocharacter_baseChange`, `unipotent_diagonalCocharacter_baseChange`, `blockParabolic_baseChange`, `blockLevi_baseChange`, `blockUnipotent_baseChange` (`Dynamic/GeneralLinearBaseChange`) | D. Each theorem says that the object over `R` base-changes to the object over `R'` pulled back along `(baseChangeIso n b).hom` |
| Borel subgroups (Milne 2017, Example 17.7, p.354) | `GeneralLinearBorelStatement` (`Absolute/BorelStatement`) | P: `generalLinearBorel` (`Absolute/GeneralLinearBorelProof`). fam4 A14 |
| Root datum and Weyl group (Milne 2017, 17.88, p.380; 21.6, p.426; 21.40, p.436) | `GeneralLinearRootDatumStatement` (`Reductive/RootDatumStatement`) | P: `generalLinearRootDatum` (`Reductive/GeneralLinearRootDatumProof`). fam4 B12 |
| Rational structure and standard parabolics of `GL_n` | `GeneralLinearRationalStatement` (`Rational/GeneralLinearStatement`), `GeneralLinearStandardParabolicStatement` (`Rational/GeneralLinearStandardParabolicStatement`) | P: `generalLinearRationalStatement` (`Rational/GeneralLinearProof`), `generalLinearStandardParabolic` (`Rational/GeneralLinearStandardParabolicProof`). fam5 E5 |
| Rational characters of `GL_n` | `GeneralLinearCharactersStatement` (`Rational/CharactersStatement`) | P: `generalLinearCharacters` (`Rational/CharactersProof`). fam5 E5 |

The block comparisons are isomorphisms in `Grp (Over (Spec R'))`.
`blockParabolicBaseChangeIso`, `blockLeviBaseChangeIso` and
`blockUnipotentBaseChangeIso` commute with the ambient maps, the block
diagonal limit, the Levi section and the unipotent inclusion through
the kernel. `blockSemidirectMultiplicationIso` equips block multiplication
with the semidirect group law for Levi conjugation.
`blockSemidirectBaseChangeIso` carries the pulled-back product group
to the corresponding group over \(R'\). It preserves multiplication
via the block parabolic comparison and applies the two factor comparisons
on the underlying product coordinates. All comparisons keep the same
diagonal weights along an arbitrary morphism \(\operatorname{Spec}R'\to
\operatorname{Spec}R\) and apply on nonreduced tests.
The source is CGP 2015, Example 2.1.1, printed pp.45–47 (PDF pp.71–73),
and Conrad 2014, Theorem 4.1.7(3) and the paragraph after Example 4.1.9,
printed and PDF pp.113–114.
[Block subgroup base change](../../Langlands/GroupScheme/Dynamic/GeneralLinearDecompositionBaseChange.md)
[Semidirect base change](../../Langlands/GroupScheme/Dynamic/GeneralLinearSemidirectBaseChange.md)

## Milestone 1(b): the non-split torus `Res_{ℂ/ℝ} 𝔾_m` and finite separable Weil restriction

The Deligne torus `𝕊` is `Langlands.Shimura.DeligneTorus.groupScheme` (`Langlands/Shimura/Unitary/DeligneGroupScheme`), in universe `0`. In the
first table of this section `N = Langlands.Shimura.DeligneTorus` and module paths are relative
to `Langlands/Shimura/Unitary/`; the second table uses the defaults. The first table's rows are fam2 E4. Sources: Milne,
*Introduction to Shimura varieties* (in `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`),
§2, paragraph "Hodge structures as representations of S", printed p.282, PDF 294; Milne 2017,
Definition 12.14, printed p.236, PDF 252.

| Assertion | Lean declaration (module) | Status and evidence |
| --- | --- | --- |
| `𝕊` is smooth, its base change to `ℂ` is a split torus, and `𝕊` is not a split torus over `ℝ` | `NonSplitTorusStatement` (`DeligneNonSplitStatement`) | P: `nonSplitTorusStatement` (`DeligneNonSplitProof`). Non-splitting is the proved theorem `not_isSplitTorus_groupScheme`, not an input |
| `𝕊` is connected reductive and reductive | `ReductiveStatement` (`DeligneReductiveStatement`) | P: `reductiveStatement` (`DeligneReductiveProof`) |
| `𝕊 ≅ Res_{ℂ/ℝ} 𝔾_m` as group schemes | `weilRestrictionIso : Langlands.GroupScheme.WeilGm.groupScheme ℝ ℂ ≅ groupScheme` (`DeligneWeilRestriction`) | D |
| `X^*(𝕊_ℂ) ≅ ℤ × ℤ` and `X_*(𝕊_ℂ) ≅ ℤ × ℤ`; complex conjugation acts by the swap; the action is nontrivial | `characterEquiv`, `cocharacterEquiv`, `characterEquiv_galoisRepresentation_conj`, `cocharacterEquiv_galoisRepresentation_conj`, `characterLattice_galoisRepresentation_conj_ne_one` (`DeligneLattices`) | D. The action is the Library's `Langlands.GroupScheme.characterLattice.galoisRepresentation` (and `Langlands.GroupScheme.cocharacterLattice.galoisRepresentation`) on the lattices of the base-changed torus |

The surrounding general theory (fam2 E1–E3, D3):

| Assertion | Lean declaration (module) | Status and evidence |
| --- | --- | --- |
| Weil restriction of `𝔾_m` along a finite projective algebra `A → B`, smooth, with base change `A → A'` and splitting comparisons (Milne 2017, 2.55, printed p.57, PDF 73) | `WeilGm.groupScheme A B` and `WeilGm.smooth` (`Torus/WeilRestriction`), `WeilGm.baseChangeIso` (`Torus/WeilRestrictionBaseChange`), `WeilGm.splitIso` (`Torus/WeilRestrictionSplit`), `WeilGm.decompositionIso` (`Torus/WeilRestrictionDecomposition`) | D. fam2 E1 |
| For a finite separable field extension `K/k`: `Res_{K/k} 𝔾_m` is a torus; over a field `Ω` in which every `minpoly k x` (`x : K`) splits, it becomes the split torus on the `k`-embeddings `K → Ω`; its lattices are `(K →ₐ[k] Ω) → ℤ` with Galois acting by permuting embeddings, continuously for the discrete topology (Milne 2017, 2.61, printed p.59, PDF 75) | `WeilGm.isTorus_of_finite_separable`, `WeilGm.separableEmbeddingIso`, `WeilGm.separableEmbeddingCharacterEquiv_galoisRepresentation`, `WeilGm.separableEmbeddingCharacterContinuousAction` and the cocharacter analogues (`Torus/WeilRestrictionSeparable`) | D. fam2 E2. Finite separable only; purely inseparable restriction is not used |
| Induced tori are Weil restrictions `Res_{(∏ E_i)/k} 𝔾_m` (Kaletha–Prasad, §2.5(a), Definition 2.5.1, printed p.86, PDF 117) | `InducedTorusWeilDecompositionStatement` (`Torus/InducedWeilDecompositionStatement`) | P: `inducedTorusWeilDecomposition` (`Torus/InducedWeilDecompositionProof`). fam2 E3 |
| For a torus split by an algebraic extension `E/k`, the Galois action on `X^*(T_E)` and `X_*(T_E)` is continuous (Milne 2022, §12.g, printed p.239, PDF 250) | `TorusLatticeGaloisContinuityStatement` (`Torus/LatticeGaloisContinuityStatement`) | P: `torusLatticeGaloisContinuity` (`Torus/LatticeGaloisContinuityProof`). fam2 D3 |

## Field layer: the noncommutative non-split unitary group `U(1,1)`

Sources: Milne 2017, Definition 19.20, printed p.401, PDF 417; Definition 19.22, printed p.402,
PDF 418; the unitary groups of 24.40–24.44, printed pp.523–525, PDF 539–541 (fam5 H5). The
formulation in Lean is the program's own.

**Hypotheses.** In this section `N = Langlands.GroupScheme.QuasiSplitUnitary`, and module paths
in the table are relative to `Langlands/GroupScheme/Examples/`. Every proposition declaration
(`…Statement`) in this section quantifies over:

- fields `F E : Type u` with `[Algebra F E]` and `[Algebra.IsQuadraticExtension F E]`;
- a type `κ : Type u` with `[Fintype κ]` and an `F`-basis `b : Module.Basis κ F (Matrix (Fin 2) (Fin 2) E)`;
- `c : E ≃ₐ[F] E` with `hc : c ≠ AlgEquiv.refl`.

So `E/F` is a quadratic extension with a nontrivial `F`-automorphism `c`. The construction
`groupScheme b c` (`Examples/QuasiSplitUnitary`) needs the quadratic instance but not `hc`; it
is defined for every `c`, including `c = id`. It is the full unitary group (no determinant
condition) of the hermitian form `h(v, w) = v₁ c(w₂) + v₂ c(w₁)` on `E²`, in every
characteristic. The two D rows below state their own hypotheses.

| Assertion | Lean declaration (module) | Status and evidence |
| --- | --- | --- |
| `U(1,1)` is connected reductive | `IsConnectedReductiveStatement` (`QuasiSplitUnitaryReductiveStatement`) | P: `isConnectedReductive` (`QuasiSplitUnitaryReductiveProof`) |
| The group of `F`-points is not commutative | `NonCommutativeStatement` (`QuasiSplitUnitaryNonCommutativeStatement`) | P: `nonCommutative` (`QuasiSplitUnitaryNonCommutativeProof`) |
| `U(1,1)` has no split maximal torus over `F`, that is `¬ Langlands.GroupScheme.HasSplitMaximalTorus` (predicate in `Langlands/GroupScheme/Torus/FiniteGaloisSplitMaximal`) | `NotSplitStatement` (`QuasiSplitUnitaryNotSplitStatement`) | P: `notSplit` (`QuasiSplitUnitaryNotSplitProof`) |
| Rank: the image of the diagonal cocharacter `λ` is a closed subgroup, every closed split torus over `F` has dimension at most one, and over `E` there is a closed split torus of dimension two | `RankStatement` (`QuasiSplitUnitaryRankStatement`) | P: `rankStatement` (`QuasiSplitUnitaryRankProof`) |
| Weight-two conjugation (CGP Example 2.1.1, formula (2.1.1), printed p.46, PDF 72): for fields `F E` with `[Algebra F E]` and `[Algebra.IsQuadraticExtension F E]`, every commutative `F`-algebra `R : Type u`, every `c : E ≃ₐ[F] E` (`hc` is not assumed), `t : Rˣ` and `x` in the trace-zero submodule `traceZero R c` of `E ⊗[F] R` (`x + c(x) = 0`): in the unitary matrix group `matrixPoints R c`, `diagonalUnitary R c 1 t * upperRoot R c (Multiplicative.ofAdd x) * (diagonalUnitary R c 1 t)⁻¹ = upperRoot R c (Multiplicative.ofAdd (scaleTraceZero R c t 2 x))`, where `diagonalUnitary R c 1 t = diag(t, t⁻¹)` and `scaleTraceZero R c t m x = t^m • x`; for `lowerRoot` the exponent is `-2` | `diagonalUnitary_upperRoot`, `diagonalUnitary_lowerRoot` (`QuasiSplitUnitaryDynamic`) | D |
| Dynamic subgroups of the diagonal cocharacter `λ = cocharacter b c` and of `λ⁻¹ = inverseCocharacter b c`: `P(λ)`, `Z(λ)`, `U(λ)` are the upper triangular, diagonal and upper unipotent subgroups, `P(λ⁻¹)`, `Z(λ⁻¹)`, `U(λ⁻¹)` the lower triangular, diagonal and lower unipotent subgroups, and on every test scheme `T` over `Spec F` the points of `U(λ)` and `U(λ⁻¹)` are the ranges of the upper and lower root points `upperRootPoints b c T`, `lowerRootPoints b c T` | `DynamicStatement` (`QuasiSplitUnitaryDynamicStatement`) | P: `dynamicStatement` (`QuasiSplitUnitaryDynamicProof`). The statement contains no conjugation formula; that formula is the D row above |
| `Z(λ)` is represented by an explicit closed Levi subgroup | `LeviRepresentedStatement` (`QuasiSplitUnitaryLeviRepresentedStatement`) | P: `leviRepresentedStatement` (`QuasiSplitUnitaryLeviRepresentedProof`) |
| `P(λ) = Z(λ) ⋉ U(λ)`, `P(λ) ∩ P(λ⁻¹) = Z(λ)` and `U(λ⁻¹) ∩ P(λ) = 1` | `LeviDecompositionStatement` (`QuasiSplitUnitaryLeviDecompositionStatement`) | P: `leviDecompositionStatement` (`QuasiSplitUnitaryLeviDecompositionProof`) |
| Over `E`, `U(1,1)` becomes `GL₂` | `splittingIso b c hc : baseChangeGroupScheme b c ≅ GeneralLinear.groupScheme (Fin 2) (CommRingCat.of E)` (`QuasiSplitUnitarySplitting`) | D, under all hypotheses above, including `hc` |
| `λ` is a maximal split torus of `U(1,1)` and its relative roots are the characters `t ↦ t²` and `t ↦ t⁻²`. The identity cocharacter is generic. Every generic cocharacter gives a minimal rational parabolic subgroup functor with dynamic Levi subgroup equal to the centralizer of `λ` | `RelativeRootsStatement` (`QuasiSplitUnitaryRelativeRootsStatement`) | P. `relativeRootsStatement` (`QuasiSplitUnitaryRelativeRootsProof`), verified in the dated update below |

### Unitary relative-root update, 20 November 2026

The existing closed embedding and split-rank bound make `λ` a maximal
split torus. The proof base changes the adjoint weights to `E`, where the
published splitting carries `λ` to `t ↦ diag(t,t⁻¹)` in `GL₂`. It restricts
the two off-diagonal roots to that torus and transports their nonzero
weight spaces back over `F`. The two characters are distinguished by
their integer exponents, including in characteristic two. The general minimal parabolic
theorem applies to each generic cocharacter. The matrix block comparison
identifies the dynamic Levi subgroup on all test schemes. The root
computation specializes Milne 2017, 25.13, printed p. 548 (PDF p. 564),
and the minimality uses the rational structure in Borel–Tits 4.15(a)
and 4.16, printed pp. 90–91 (PDF pp. 37–38).
[Unitary statement](../../Langlands/GroupScheme/Examples/QuasiSplitUnitaryRelativeRootsStatement.md),
[unitary proof](../../Langlands/GroupScheme/Examples/QuasiSplitUnitaryRelativeRootsProof.md)

## Field layer: general rational structure

All rows are in family 5; the source locators and exact hypotheses are in its rows. The
statements are in `Rational/<Name>Statement` and the proofs in `Rational/<Name>Proof` unless
another module is shown.

| Assertion (fam5 row title) | Lean statement | Status and evidence |
| --- | --- | --- |
| Parabolics defined over `k` are dynamic | `ParabolicDynamicStatement` (fam5 B1, `Absolute/BorelStatement`) | P: `parabolicDynamic` (`Absolute/ParabolicDynamicProof`) |
| Conjugacy of maximal split tori in smooth connected affine groups; reductive groups: conjugacy and the rank | `SmoothMaximalSplitTorusConjugacyStatement` (fam5 A2, `Rational/MaximalSplitTorusStatement`), `MaximalSplitTorusConjugacyStatement` (fam5 A4, `Rational/ConjugacyStatement`) | P: `smoothMaximalSplitTorusConjugacy`, `maximalSplitTorusConjugacy` |
| Levi subgroups of a minimal parabolic; rational Levi subgroups of a parabolic are conjugate | `MinimalParabolicLeviCentralizerStatement` (fam5 B11), `RationalLeviConjugacyStatement` (fam5 B12) | P: `minimalParabolicLeviCentralizer`, `rationalLeviConjugacy` |
| The relative root system; simple roots and rank identities | `RelativeRootSystemStatement` (fam5 C1, `Rational/Statement`), `RelativeSimpleRootBasisStatement` (fam5 C5, `Rational/RelativeRankStatement`) | P: `relativeRootSystem`, `relativeSimpleRootBasis` |
| Normalizer and centralizer of a split torus; the relative Weyl group as a constant group; the relative Weyl group is a finite Coxeter group | `TorusNormalizerRepresentableStatement` (fam5 C6), `RelativeWeylGroupRestrictStatement` (fam5 C7), both in `Rational/TorusNormalizerStatement`; `RelativeWeylCoxeterStatement` (fam5 C9) | P: `torusNormalizerRepresentable` (`Rational/TorusNormalizerProof`), `relativeWeylGroupRestrict_bijective`, `relativeWeylCoxeter` |
| Rational Bruhat decomposition; the relative Tits system; `B W_J B = P_J(k)` | `RationalBruhatStatement` (fam5 D1, `Rational/Statement`), `RelativeTitsSystemStatement` (fam5 D2), `TitsStandardParabolicStatement` (fam5 D7) | P: `rationalBruhat`, `relativeTitsSystem`, `titsStandardParabolic` |
| Classification of parabolics by standard ones; root presentations of a parabolic | `StandardParabolicClassificationStatement` (fam5 D4), `ParabolicRootPresentationStatement` (fam5 D11) | P: `standardParabolicClassification`, `parabolicRootPresentation` |
| Finite parabolic double cosets with torus-adapted representatives | `RepresentedParabolicDoubleCosetStatement` (fam5 D8, `Rational/ParabolicDoubleCosetStatement`) | P. `representedParabolicDoubleCoset` (`Rational/ParabolicDoubleCosetProof`) |
| Steinberg's theorem (Kaletha–Prasad, Theorem 2.3.3(2), printed p.79, PDF 110) | `DimensionLEOneQuasiSplitStatement` (fam5 H3, `Rational/DimensionLEOneQuasiSplitStatement`) | P. `dimensionLEOneQuasiSplit` (`Rational/DimensionLEOneQuasiSplitProof`). The field satisfies `Langlands.FieldTheory.HasDimensionLEOne`, the finite-separable/Galois unit-norm criterion |

The relative-root vocabulary is in `Rational/RelativeRoots` (`relativeRoots`,
`IsGenericCocharacter`, `relativeWeylAction`, `relativeRootSpan`) and
`Rational/StandardParabolic` (`simpleRelativeRoots`, `standardParabolic`, `standardLevi`,
`standardUnipotent`).

Further field results give the group and flag Bruhat morphisms, the
comparisons between relative and absolute structure and the descent results
on the actual lattices. [Rational and Galois comparisons](#rational-and-galois-comparisons-27-november-2026)

## Algebraic interfaces for later programs

The contract asks for the following exports. Each row lists the Lean exports, their
hypotheses and conventions, and the remaining limitation.

| Interface | Lean exports | Status, conventions and limitation |
| --- | --- | --- |
| Field-valued group functors and homomorphisms | `rationalPoints G` and `rationalPoints.map f : rationalPoints H →* rationalPoints G` (`Rational/Characters`), for groups over `Spec k` with `k` a commutative ring; `Lie.AffinePoints G A` (`AffinePoints`) for points over an `R`-algebra `A`; `GeneralLinear.pointsEquiv` | D. Points are morphisms from `Spec` of the field or algebra |
| Parabolic, Levi and unipotent inclusions and decompositions | `Dynamic.parabolic`, `Dynamic.centralizer`, `Dynamic.unipotent` (subgroup functors of a cocharacter, `Dynamic/Basic`); `Dynamic.Affine.parabolicHom`, `Dynamic.Affine.centralizerHom`, `Dynamic.Affine.unipotentHom` with `Dynamic.Affine.isRepresentedBy_parabolicHom`, `Dynamic.Affine.isRepresentedBy_centralizerHom`, `Dynamic.Affine.isRepresentedBy_unipotentHom` and `Dynamic.Affine.isClosedSubgroup_parabolicHom`, `Dynamic.Affine.isClosedSubgroup_centralizerHom`, `Dynamic.Affine.isClosedSubgroup_unipotentHom` (`Dynamic/AffineRepresentability`), for `R : CommRingCat` and `G` over `Spec R` with `[AlgebraicGeometry.IsAffine G.X.left]`; `Dynamic.limitGroupHom`, `Dynamic.centralizerToParabolic`, `Dynamic.unipotentIsoKernel`, `Dynamic.multiplicationIso` (`Dynamic/SchemeDecomposition`), for every base `S` and separated `G` (`Dynamic.centralizerToParabolic` needs no separatedness), given closed subgroups representing `P(χ)`, `Z(χ)`, `U(χ)` | D (fam8 F2). Geometric unipotent radical of `P(λ)`: `DynamicGeometricUnipotentRadicalStatement` (`Dynamic/GeometricUnipotentRadicalStatement`), P by `dynamicGeometricUnipotentRadical` (`Dynamic/GeometricUnipotentRadicalProof`, fam4 C6). Parabolics are dynamic: P (fam5 B1) |
| Normalizer, Weyl and Bruhat data | Absolute Weyl groups and root data (family 4, hypotheses in its rows); `TorusNormalizerRepresentableStatement`, `RelativeWeylGroupRestrictStatement`, `RelativeWeylCoxeterStatement`, `RationalBruhatStatement`, `RelativeTitsSystemStatement`, `TitsStandardParabolicStatement`. Each of these six statements assumes a connected reductive `G` over an arbitrary field `k` and a maximal split torus `T ⟶ G` (a split subtorus for `TorusNormalizerRepresentableStatement`); the last four also take a generic cocharacter of `T` | P (rational structure table above). Double cosets with represented parabolics are P by `representedParabolicDoubleCoset` (`Rational/ParabolicDoubleCosetProof`). Its hypotheses on the parabolic and Levi maps are in the dated field proof update |
| Rational character and cocharacter lattices | Constructions: `rationalCharacters G := HomAdd G (Gm S)` (`Rational/Characters`), defined for every group `G` over any base `S`; `characterLattice`, `cocharacterLattice` (`Torus/Lattice`) with `characterLattice.galoisRepresentation` and `cocharacterLattice.galoisRepresentation` (`Torus/LatticeGalois`). Structural statements, all four in `Rational/CharactersStatement` and each only for a connected reductive `G` (`IsConnectedReductive G`) over an arbitrary field `k`: `RationalCharacterLatticeStatement` (`X^*(G)_k` is free of finite rank), `CharacterRestrictionStatement` (for a split component `A ⟶ G`, restriction `X^*(G)_k → X^*(A)` is injective with finite-index image), `SplitComponentStatement` (a split component exists and is unique up to isomorphism over `G`), `LeviSplitComponentStatement` (for a maximal split torus `T ⟶ G`, a cocharacter `μ` of `T` and a closed subgroup `M ⟶ G` representing the centralizer of the image of `μ` in `G`: `M` is connected reductive, and every split component of `G` factors through a split component of `M` that factors through `T`, compatibly with restriction of characters) | The lattices and their Galois representations: D (fam6 A1). P: `rationalCharacterLattice` (`Rational/CharacterLatticeProof`) and `characterRestriction` (`Rational/CharacterRestrictionProof`) (fam5 E2), `splitComponentStatement` (`Rational/SplitComponentProof`, fam5 E1), `leviSplitComponentStatement` (`Rational/LeviSplitComponentProof`, fam5 E3). Lattice continuity: P (fam2 D3) |
| Relative roots and positivity data | `relativeRoots`, `simpleRelativeRoots`, standard parabolics (above); `RelativeRootSystemStatement`, `RelativeSimpleRootBasisStatement`, `StandardParabolicClassificationStatement`, `ParabolicRootPresentationStatement`. Each assumes a connected reductive `G` over an arbitrary field `k`. The first three take a maximal split torus `T ⟶ G`, and the second and third also a generic cocharacter of `T`; `ParabolicRootPresentationStatement` takes morphisms `P ⟶ G`, `M ⟶ P` and `A ⟶ M`, and its existence part assumes that they are a parabolic subgroup, a rational Levi subgroup of it and a split component of that Levi | P. Positivity is given by a generic cocharacter (`IsGenericCocharacter`). For `U(1,1)` the published proof gives the two roots with exponents `±2` on the maximal split torus `λ` |
| The character `det(Ad on Lie U)` where defined | `DynamicAdjointDeterminantStructureStatement` (`Dynamic/AdjointDeterminantStructureStatement`) and `DynamicAdjointDeterminantExistenceStatement` (`Dynamic/AdjointDeterminantExistenceStatement`). Both assume a connected reductive `G` (`IsConnectedReductive G`) over an arbitrary field `k`, a cocharacter `χ` of `G`, and morphisms `P ⟶ G`, `M ⟶ G`, `U ⟶ G` representing `P(χ)`, `Z(χ)`, `U(χ)`. The structure statement concludes that `P`, `M`, `U` are affine, closed subgroups, smooth and locally of finite type, that `Lie U` is finite-dimensional over `k`, and that `U` has finite coordinates. The existence statement gives finite coordinates on `Lie U` and characters `δ_P` of `P` and `δ_M` of `M`: on points over every `k`-algebra, `δ_P` is the determinant of the adjoint action of `P` on `Lie U`, and `δ_M` is the restriction of `δ_P` to `M` and the determinant of the adjoint action of `M` | P: `dynamicAdjointDeterminantExistence` (`Dynamic/AdjointDeterminantExistenceProof`, fam4 E2) and `dynamicAdjointDeterminantStructure` (`Dynamic/AdjointDeterminantStructureProof`, fam4 E1). Convention: the determinant itself, not its inverse or square root. The Levi reciprocity statement `Dynamic.LeviAdjointDeterminantReciprocityStatement` (`Dynamic/LeviAdjointDeterminantReciprocityStatement`, fam4 E3) is P by `Dynamic.leviAdjointDeterminantReciprocity` (`Dynamic/LeviAdjointDeterminantReciprocityProof`) for the supplied models and maximal split torus cocharacter described in the dated update |
| Central and derived/adjoint comparisons | `SchemeTheoreticCenterExistenceStatement` (`Reductive/CenterStructureStatement`, fam6 C1), `AdjointQuotientExistenceStatement` (`Adjoint/ExistenceStatement`, C4), `DerivedSubgroupRepresentabilityStatement` (`Derived/StructureStatement`, D1, affine and locally of finite type `G`), `CocenterQuotientExistenceStatement` (`Derived/CocenterQuotientStatement`, D8), `SimplyConnectedFieldExtensionStatement` (`SimplyConnected/FieldExtensionStatement`, F3), `SimplyConnectedCoverExistenceStatement` (`SimplyConnected/CoverExistenceStatement`, F4, semisimple `G`). All six are over an arbitrary field `k`. The centre and the adjoint quotient are for connected reductive `G`, the cocentre for connected reductive `G` with a derived subgroup `D ⟶ G`; the field-extension statement says that semisimplicity, simple connectedness and simply connected covers are preserved by base change along every field extension | P: `schemeTheoreticCenterExistence` (`Reductive/CenterExistenceProof`), `adjointQuotientExistence` (`Adjoint/ExistenceProof`), `derivedSubgroupRepresentability` (`Derived/RepresentabilityProof`), `cocenterQuotientExistence` (`Derived/CocenterQuotientProof`), `simplyConnected_fieldExtension` (`SimplyConnected/FieldExtensionPackageProof`), `simplyConnectedCoverExistence` (`SimplyConnected/CoverExistenceProof`). `DerivedAnnihilationStatement` (`Derived/AnnihilationStatement`, fam6 D9) is P by `derivedAnnihilation` (`Derived/AnnihilationProof`) after base change to every commutative `k`-algebra |
| Galois-equivariant absolute based root datum | `GaloisPinningData` with `GaloisPinningData.galoisAction` and the Weyl-corrected `GaloisPinningData.starAction` (`Reductive/StarAction`), and the lemmas `GaloisPinningData.exists_weyl_mul_galoisAction_eq_starAction`, `GaloisPinningData.starAction_eq_galoisAction` (when the Galois action of `σ` preserves the base) and `GaloisPinningData.starAction_eq_one_iff` (the star action of `σ` is trivial iff its Galois action is in the Weyl group); `GaloisPinningData.exists_finiteGalois`, `GaloisPinningData.ofSeparableClosure` and `absoluteStarAction` (`Reductive/AbsoluteStarAction`) for connected reductive `G` with `[AlgebraicGeometry.IsAffineHom G.X.hom]` (and `[AlgebraicGeometry.LocallyOfFiniteType G.X.hom]` for `absoluteStarAction`, over `SeparableClosure k`) | D (fam6 A1, A3). `StarActionIndependenceStatement` (any two data are conjugate by a `G(E)`-point compatibly with the star actions) and `StarActionContinuityStatement` (`Reductive/StarActionStatement`, fam6 A4, A5), both for `G` affine and locally of finite type over `k` and Galois pinning data over a field extension `E` of `k` (algebraic over `k` in the continuity statement): P, `StarActionIndependence.starActionIndependence` (`Reductive/StarActionIndependenceProof`), `starActionContinuity` (`Reductive/StarActionContinuityProof`). `StarActionQuasiSplitStatement` (`Reductive/StarActionQuasiSplitStatement`, fam6 A6) is P by `starActionQuasiSplit` (`Reductive/StarActionQuasiSplitProof`) for a quasi-split `G` with affine and locally finite type structure map |
| Base-change-compatible integral models (later work) | `IntegralModel R K G` (`IntegralModel`): an affine flat group of finite type over a domain `R` with fraction field `K`, with an isomorphism of its generic fibre to `G`; `IntegralModel.baseChange` and `IntegralModel.isSmooth_baseChange` (`IntegralModel/BaseChange`) for a domain `A` with fraction field `L` and compatible towers `R → A → L`, `R → K → L` | D; these constructions have no row in a family ledger. Spreading of a connected reductive group with a parabolic over a number field to a finite set of places: `IntegralModel.ReductiveParabolicSpreading.ExistenceStatement` (`IntegralModel/ReductiveParabolicSpreadingStatement`), P by `IntegralModel.ReductiveParabolicSpreading.existence` (`IntegralModel/ReductiveParabolicSpreadingProof`, fam7 G2). `ChevalleyIntegralExistenceStatement` (`Reductive/ChevalleyIntegralExistenceStatement`, fam7 G1) is P by `chevalleyIntegralExistence` (`ChevalleyIntegral/Existence`). It gives one integral reductive group, one closed coordinate split torus and one common full root datum for all field fibres |

Two further statements about integral models are recorded in fam7 G3 but are not exports of
this program. Both concern a connected reductive `G` over a nonarchimedean local field `F` and
an integral model of `G` over the valuation ring of `F` whose special fibre is connected
reductive. `IntegralModel.MaximalCompactStatement` (`IntegralModel/MaximalCompactStatement`)
says that the integral points of the model form a compact subgroup of `G(F)`, maximal among
compact subgroups, for the topology of the rational points.
`IntegralModel.BuildingComparisonStatement` (`IntegralModel/BuildingComparison`) asserts that
there exist a reduced root-valuation building of `G` with a complete nonpositively curved
metric and a continuous isometric action of `G(F)`, and a special vertex whose compact
stabilizer is the group of integral points and which is the only point fixed by that group. The
program excludes topologies on `G(F)` and Bruhat–Tits buildings from its
obligations, so these two statements are consumers of the algebraic exports, not
obligations of the program. At `86ea837f` both are O. The Library now proves the first, as
`maximalCompactStatement` (`IntegralModel/MaximalCompact.lean`); for the second it has the
conditional `buildingComparisonStatement_of_unramified`
(`IntegralModel/BuildingComparisonUnramifiedReduction.lean`).

## Status changes since the family ledgers

Changes at `86ea837f` compared with the commit each ledger describes:

- fam5 D7 `TitsStandardParabolicStatement`: C → P, `titsStandardParabolic`
  (`Rational/TitsStandardParabolicProof`).
- fam5 D8 `RepresentedParabolicDoubleCosetStatement` was C at `86ea837f`; its proof was not yet
  in the Library. The dated update below records the published proof.
- fam7 (commit `18a1f10`), C → P:
  - B2 `splitSemisimpleRootSpan` (`Reductive/SplitSemisimpleRootSpanProof`) and
    `splitSemisimpleOfFiniteRootIndex` (`Reductive/SplitSemisimpleFiniteRootIndexProof`);
  - E2 `splitPinningExistence` (`Reductive/SplitPinningExistenceProof`);
  - F1–F3 `steinbergBigCell`, `steinbergCovariantExhaustion`, `steinbergTensorEmbedding`
    (`Reductive/SteinbergBigCellProof`, `Reductive/SteinbergCovariantExhaustionProof`,
    `Reductive/SteinbergTensorEmbeddingProof`), and the consumers listed under F:
    `simplyConnectedPositiveCharConjugationMap` (`Reductive/PositiveCharConjugationMapProof`),
    `reductiveGeometricReductivity` (`Reductive/GeometricReductivityProof`),
    `simplyConnectedDerivedCoverExistence` (`SimplyConnected/DerivedCoverProof`);
  - G2 `IntegralModel.ReductiveParabolicSpreading.existence`
    (`IntegralModel/ReductiveParabolicSpreadingProof`).
- fam7 G1 (Chevalley groups over `ℤ`) was O in that ledger and M in this note's original
  snapshot. The dated update below records the later integral existence result.
- Families 1, 2, 3, 4, 6 and 8 had no status changes at that snapshot.

### Field and integral proof update, 20 November 2026

At `5704217a2667191d63b37f0e85a2da41c15b21d2`, Lean checked the 13 published
proofs covered in this update against their exact proposition types at arbitrary universe `u`,
with zero errors and warnings.

- The seven `GL_n` component declarations of Milestone 1(a) move from C to P.
  The two reductivity proofs cover every field and every commutative ring,
  respectively. The five dynamic proofs cover arbitrary commutative base rings.
  They identify the subgroup functors for diagonal and ordered block-shape
  cocharacters, compute both limit maps and give the pointwise Levi decomposition
  for diagonal cocharacters on every test scheme.
- The represented double-coset result (fam5 D8) moves from C to P. For a
  connected reductive group over any field, it takes supplied rational parabolics
  with rational Levi maps. Their point-image double quotient is finite and each
  class admits a representative such that a maximal split torus factors through
  the first Levi and the conjugate of the second. Steinberg's theorem (fam5 H3)
  moves from O to P. The unit-norm criterion covers every finite separable `E/K`
  and every finite Galois `L/E`. Under that criterion every connected reductive
  `K`-group has a Borel over `K` that remains Borel over the algebraic closure.
  [Family 5 proof coverage](rational-structure-coverage-2026-11-13.md)
- The quasi-split star-action result (fam6 A6) moves from O to P. It produces a
  choice of Galois pinning data over the separable closure for which the star
  action agrees with the given Galois action. Derived annihilation (fam6 D9)
  moves from C to P. For an affine, locally finite type group over a field with
  a supplied derived subgroup, every homomorphism to an affine, locally finite
  type commutative target and every character kills the derived subgroup after
  base change to an arbitrary commutative algebra over the field.
  [Family 6 proof coverage](galois-derived-coverage-2026-11-13.md)
- Opposite determinant reciprocity (fam4 E3) moves from C to P. It applies to a
  cocharacter of a specified maximal split torus in a connected reductive group
  over any field. It takes represented opposite unipotent subgroups with finite
  Lie coordinates and a common affine model of the two centralizers. On that
  common Levi the two determinant characters add to zero.
  [Family 4 proof coverage](absolute-coverage-2026-11-13.md)
- Integral existence (fam7 G1) moves from M to P for the field-fibre target.
  For a finite reduced root datum with finitely generated character group,
  `chevalleyIntegralExistence` chooses one reductive group over `ULift ℤ`,
  one closed coordinate split torus and one equivalent full coordinate datum.
  The torus is maximal on every field fibre and the same coordinate datum
  realizes the actual root data on all those fibres.
  [Integral statement](../../Langlands/GroupScheme/Reductive/ChevalleyIntegralExistenceStatement.md),
  [integral proof](../../Langlands/GroupScheme/ChevalleyIntegral/Existence.md)

### Rational and Galois comparisons, 27 November 2026

Lean checked the twelve published theorems in this section at their exact
proposition types at arbitrary universe `u`.

- `splitBruhatRationalPoints` (fam4 D9) sends each Weyl class \([n]\) to
  \(B(k)nB(k)\) for a Borel pair \((B,T)\) with \(T\) split in a connected
  reductive group over any field. This is a bijection with the rational
  double-coset set. `IsBorelPair.bruhatRationalPoints_of_isSepClosed` gives
  the same result for every Borel pair over a separably closed field.
  Milne 2017, Proposition 21.1, §21.h and Remark 21.74, printed pp. 424
  and 446–447 (PDF pp. 440 and 462–463).
  [Statement](../../Langlands/GroupScheme/Absolute/SplitBruhatRationalPointsStatement.md),
  [proof](../../Langlands/GroupScheme/Absolute/SplitBruhatRationalPointsProof.md)
- `rationalBruhatCell` and `rationalBruhatFactorization` (fam5 D12 and
  D13) use a generic cocharacter of a maximal split torus in a connected
  reductive group over any field and a rational normalizer point \(n\).
  With supplied representatives \(P\), \(U\) and \(V\) for the dynamic
  parabolic, its identity-limit subgroup and the opposite identity-limit
  subgroup, and with \(U\to G\) closed, multiplication \((a,b)\mapsto anb\)
  from \((U\cap nVn^{-1})\times P\) is a locally closed immersion with
  rational image \(P(k)nP(k)\). With the canonical affine representatives,
  multiplication from \((U\cap nVn^{-1})\times(U\cap nUn^{-1})\) to \(U\)
  is a scheme isomorphism. All intersections are scheme-theoretic.
  Milne 2017, §25.27, printed p. 551 (PDF p. 567), and Borel–Tits 1965,
  §§5.13 and 5.15, printed pp. 99–101 (PDF pp. 46–48).
  [Group cell statement](../../Langlands/GroupScheme/Rational/BruhatCellStatement.md),
  [group cell proof](../../Langlands/GroupScheme/Rational/BruhatCellProof.md),
  [factorization statement](../../Langlands/GroupScheme/Rational/BruhatFactorizationStatement.md),
  [factorization proof](../../Langlands/GroupScheme/Rational/BruhatFactorizationProof.md)
- `rationalBruhatFlagCell` uses the same group, torus and cocharacter with
  a smooth, surjective and quasi-compact quotient \(q:G\to Q\). On every
  scheme test \(X\), \(q(g)=q(h)\) exactly when \(g^{-1}h\) is in the
  image of \(P(X)\) in \(G(X)\).
  The maps \(a\mapsto q(an)\) from \(U\cap nVn^{-1}\) are locally closed
  immersions. Their images on \(k\)-points are the sets \(q(P(k)n)\)
  and partition \(Q(k)\) by relative Weyl classes. The composition of
  `smoothSubgroupQuotientExistence` and `parabolicSubgroupQuotientProper`
  for the canonical affine parabolic supplies a proper \(Q\) with these
  quotient properties. Milne 2017, 25.9(b) and §25.27 with its Chapter 25
  erratum, printed pp. 546 and 551 (PDF pp. 562 and 567).
  [Flag cell statement](../../Langlands/GroupScheme/Rational/BruhatFlagCellStatement.md),
  [flag cell proof](../../Langlands/GroupScheme/Rational/BruhatFlagCellProof.md),
  [dynamic flag quotient](../../Langlands/GroupScheme/Dynamic/FlagQuotientProof.md),
  [family 5 D14](ledger-family-5-rational.md#d-rational-bruhat-decomposition-tits-system-and-standard-parabolics)
- `infiniteFieldCenterComparison` (fam5 E7) identifies the rational
  points of the full scheme centre with the centre of the group of
  rational points for a connected reductive group over an infinite
  field. Density of the rational points in \(G\) suffices and the
  statement allows a nonsmooth centre. Milne 2017, Propositions
  1.92–1.93 and Theorem 17.93(b), printed pp. 33–34 and 382
  (PDF pp. 49–50 and 398).
  [Statement](../../Langlands/GroupScheme/Rational/InfiniteFieldCenterComparisonStatement.md),
  [proof](../../Langlands/GroupScheme/Rational/InfiniteFieldCenterComparisonProof.md)
- `relativeRootAbsoluteRestriction` (fam5 I1) identifies the relative
  roots of a maximal split torus \(S\) in a connected reductive group with
  the nonzero restrictions of absolute roots. The comparison uses a
  maximal torus \(T\) over \(k\) containing \(S\) and any extension
  \(K/k\) splitting \(T\). It compares the base change of a character
  of \(S\) with the restriction of an absolute root to \(S_K\).
  Milne 2017, 25.13 footnote 2
  and 25.19, printed pp. 548–549 (PDF pp. 564–565).
  [Statement](../../Langlands/GroupScheme/Rational/RelativeRootAbsoluteRestrictionStatement.md),
  [proof](../../Langlands/GroupScheme/Rational/RelativeRootAbsoluteRestrictionProof.md)
- `relativeWeylQuotient` (fam5 I2) uses a maximal \(K\)-split torus \(T\)
  of \(G_K\) containing \(S_K\). The image of their simultaneous normalizer
  on \(K\)-points in the point Weyl group of \(T\) surjects onto the
  relative Weyl group of \(S\) over \(k\). The homomorphism agrees with
  restriction on simultaneous normalizer points under the point quotient
  comparisons. Borel–Tits 1965, Corollary 5.5, printed p. 97 (PDF p. 44).
  [Statement](../../Langlands/GroupScheme/Rational/RelativeWeylQuotientStatement.md),
  [proof](../../Langlands/GroupScheme/Rational/RelativeWeylQuotientProof.md)
- `relativeRootGroupAbsoluteGeneration` and
  `relativeRootGroupExactGeneration` (fam5 I3) use the tori and splitting
  extension of the root restriction theorem. The base change of the
  relative root group of \(a\) is the smallest closed subgroup containing
  the absolute root groups whose roots restrict to positive integral
  multiples of \(a_K\), as subgroup functors on all scheme tests over
  \(K\). When \(2a\) is absent, generators restricting exactly to \(a_K\)
  suffice. Borel–Tits 1965, §§3.8(ii), 3.13(b) and 5.2, printed
  pp. 76, 79 and 96 (PDF pp. 23, 26 and 43), and Milne 2017, §25.19,
  printed p. 549 (PDF p. 565).
  [Positive-multiple statement](../../Langlands/GroupScheme/Rational/RelativeRootGroupAbsoluteGenerationStatement.md),
  [positive-multiple proof](../../Langlands/GroupScheme/Rational/RelativeRootGroupAbsoluteGenerationProof.md),
  [exact-restriction statement](../../Langlands/GroupScheme/Rational/RelativeRootGroupExactGenerationStatement.md),
  [exact-restriction proof](../../Langlands/GroupScheme/Rational/RelativeRootGroupExactGenerationProof.md)
- `quasiSplitStarCriterion` (fam6 B6) applies to a quasi-split field
  group with affine, locally finite type structure map. For every choice
  of Galois pinning data over the separable closure, a split maximal torus
  exists over the ground field exactly when the star action on the full
  based root datum is trivial, including its action on the central
  character directions. Milne 2017, Definition 19.22, Proposition
  25.28(a), Example 25.37 and Theorem 12.23, printed pp. 402, 552, 557 and
  240 (PDF pp. 418, 568, 573 and 256).
  [Statement](../../Langlands/GroupScheme/Reductive/QuasiSplitStarCriterionStatement.md),
  [proof](../../Langlands/GroupScheme/Reductive/QuasiSplitStarCriterionProof.md)
- `titsIndexSplitCocharacters` takes Tits index data of a semisimple
  group over any field with affine, locally finite type structure
  map. A cocharacter of the maximal torus over the separable closure
  comes by base change from a unique cocharacter of the chosen maximal
  split torus if and only if its pairings vanish on simple roots that
  restrict to zero on that torus and are constant on star orbits. Tits
  1966, §2.5.1, equations (1), printed p. 40 (PDF p. 45).
  [Statement](../../Langlands/GroupScheme/Reductive/TitsIndexSplitCocharactersStatement.md),
  [proof](../../Langlands/GroupScheme/Reductive/TitsIndexSplitCocharactersProof.md),
  [family 6 A12](ledger-family-6-galois-central.md#a-galois-actions-and-the-star-action)
- `torusAbsoluteCharacterEquivalence` (fam2 D7) identifies the opposite
  category of tori over any field with finite free integral modules with
  continuous absolute Galois action for the discrete topology. The
  functor takes the actual character lattice over the separable closure
  and maps a homomorphism by pullback. Milne 2017, §12.g and Theorem
  12.23, printed pp. 239–240 (PDF pp. 255–256).
  [Statement](../../Langlands/GroupScheme/Torus/AbsoluteCharacterEquivalenceStatement.md),
  [proof](../../Langlands/GroupScheme/Torus/AbsoluteCharacterEquivalenceProof.md)

- For a connected reductive group over any field \(k\),
  `GaloisPinningData.ofSeparableClosure` uses a maximal torus of the
  group and a pinning of its pullback to the separable closure. The split
  pinning gives an actual geometric Borel inclusion whose group contains
  the split torus by the factorization in `SplitPinning.isBorelPair_negativeBorelHom`.
  `starActionContinuity` applied to this pinning gives a finite intermediate
  extension whose pointwise fixer acts trivially on the torus lattice
  and on the full based root datum through the star action.
  [Absolute star action](../../Langlands/GroupScheme/Reductive/AbsoluteStarAction.md),
  [Borel pair](../../Langlands/GroupScheme/Reductive/PinnedGeometricBorel.md),
  [continuity](../../Langlands/GroupScheme/Reductive/StarActionContinuityProof.md),
  [family 4 A5](ledger-family-4-absolute.md#a-maximal-tori-and-borel-subgroups)

### Scheme geometry and the central split factors

- `splitRootSubgroup` (fam4 B7) constructs a closed additive line for each
  root of a split maximal torus in a connected reductive group over any
  field. Its image is the intrinsic root subgroup on all tests and its
  differential gives the root weight space. The theorem also gives the
  containment criterion by Lie image for smooth closed torus-stable
  subgroups. Milne 2017, Definition 21.10, Theorem 21.11(c) and §21.19,
  printed pp.428–429 and 431 (PDF pp.444–445 and 447).
  [Root subgroup proof](../../Langlands/GroupScheme/Absolute/SplitRootSubgroupProof.md)
- `splitBruhatDecomposition` (fam4 D10) gives the geometric group and flag
  partitions for a Borel pair with split maximal torus. It uses the same
  ground-field Weyl representatives for all field tests. Each group cell
  and each flag cell is a locally closed immersion. For the given Borel
  the quotient existence and properness theorems supply a proper flag
  quotient with the required smooth surjective presentation. Milne 2017,
  Theorem 21.73(a), Remark 21.74 and Proposition 21.79(b), printed
  pp.447–449 (PDF pp.463–465).
  [Split Bruhat proof](../../Langlands/GroupScheme/Absolute/SplitBruhatDecompositionProof.md)
- `rationalBruhatCellAffineSpace` and `rationalBruhatCellDimension`
  (fam5 D15) give the geometry of the same unipotent intersection for a
  rational normalizer point and a generic cocharacter of a maximal split
  torus. A split series gives the affine-space isomorphism. The Lie
  dimension of the same smooth affine group identifies the series
  length with the sum of the Lie weight dimensions for positive
  relative roots that the inverse Weyl element sends negative. The
  formula includes each occurring root multiple. Borel–Tits 1965,
  §§5.12–5.15, printed
  pp.99–101 (PDF pp.46–48), and Milne 2017, §§14.66 and 25.13, printed
  pp.299 and 548 (PDF pp.315 and 564).
  [Affine-space proof](../../Langlands/GroupScheme/Rational/BruhatCellAffineSpaceProof.md),
  [dimension proof](../../Langlands/GroupScheme/Rational/BruhatCellDimensionProof.md),
  [family 5 D15](ledger-family-5-rational.md#d-rational-bruhat-decomposition-tits-system-and-standard-parabolics)
- `derivedCentralSplitTorusProduct` (fam6 D7) gives the central isogeny
  to a chosen maximal split torus by multiplying the split torus in the
  derived group and the central split component. The derived subgroup,
  its compatible maximal split torus and the central split component
  with its factorization into the chosen torus are supplied by the field
  theorems listed in D7. The isogeny includes the full scheme-theoretic
  kernel. CGP 2015, Theorem C.2.15 and its proof, printed pp.603–605
  (PDF pp.629–631).
  [Product isogeny](../../Langlands/GroupScheme/Derived/CentralSplitTorusProductProof.md),
  [factor construction](field-tori-central-progress.md#derived-and-central-split-torus-product),
  [family 6 D7](ledger-family-6-galois-central.md#d-derived-groups-and-cocentres)

For the general-base dynamic group law,
`Dynamic.semidirectProductIso` uses the represented kernel and the actual
section of the limit. `Dynamic.semidirectProductBaseChangeIso` identifies the
semidirect product of the new representatives with the pullback of the old
one. Its underlying map is the canonical pullback product comparison, and
the limit and both inclusions have corresponding base-change equations.
These constructions use a separated ambient group and supplied
representatives. `dynamicBaseRepresentability` supplies those
representatives for an affine locally finitely presented group over
an arbitrary base scheme.
[Dynamic semidirect product](../../Langlands/GroupScheme/Dynamic/SemidirectDecomposition.md),
[arbitrary base change](../../Langlands/GroupScheme/Dynamic/SemidirectBaseChange.md),
[family 8 F2](ledger-family-8-relative.md#f-general-base-dynamic-subgroups-and-relative-levi-subgroups)

## Remaining limitations

- The stronger relative split-group assertions concern rank-one root spaces
  over the base, integral pinnings and integral isomorphism classification.
  [Integral statement](../../Langlands/GroupScheme/Reductive/ChevalleyIntegralExistenceStatement.md),
  [integral proof](../../Langlands/GroupScheme/ChevalleyIntegral/Existence.md)
- The end of "Algebraic interfaces for later programs" records the scope of the
  two model-point and building targets of fam7 G3. The family ledgers and their
  dated coverage updates record the other thematic obligations.

## How the names were checked

The author generated a private Lean module from the original snapshot of this note and
compiled it in the original environment at Library commit `86ea837f`. The module imports every
Lean module cited in that snapshot (129 modules) together with the imports of the private check
module described under "Status codes and evidence" (144 imports in all). It defines a command
`#resolve X` that resolves `X`
with `Lean.resolveGlobalConstNoOverload` and prints the full name found and the module that
declares it. For every occurrence of a Lean name in code font in that snapshot, the
module runs `#resolve X` inside `namespace N … end N`, where `N` is the namespace of that
line's section (see "Names and modules" at the top). The three section namespaces
`Langlands.GroupScheme.GeneralLinear`, `Langlands.Shimura.DeligneTorus` and
`Langlands.GroupScheme.QuasiSplitUnitary` are checked by opening them, which fails for a
namespace that no imported module declares. These open commands come before every namespace
command of the module. Variables such as `G` or `k`, mathematical notation, commit hashes and
source ids are not Lean names and were skipped.

The last run had no errors or warnings. All
343 name occurrences resolved, and the six occurrences of the three namespaces opened.

Three scripts then compared that snapshot with the Library files and with this output:

- **Module paths.** Each of the 138 module paths in code font, read with its section's base
  directory, is an existing `.lean` file at `86ea837f`. The other code spans with a slash are
  the base directories themselves, field extensions such as `E/F`, and the patterns
  `Rational/<Name>Statement` and `Rational/<Name>Proof`.
- **Names with modules.** Wherever names are followed by a module in parentheses, as in `X`
  (`M`), the module that declares the resolved name is `M`. There are 147 such name
  occurrences, and no mismatch.
- **Row references.** Each of the 63 references "famN XY" names an existing row of the
  published family-N ledger. The author read the row titles and compared them with the
  assertions.
