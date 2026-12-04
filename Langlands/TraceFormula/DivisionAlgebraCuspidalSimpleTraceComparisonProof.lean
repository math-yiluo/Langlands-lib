import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.TraceFormula.DivisionAlgebraCanonicalTraceExpansionProof
import Langlands.TraceFormula.DivisionAlgebraCuspidalSimpleTraceComparisonStatement
import Langlands.TraceFormula.DivisionAlgebraTraceMatching
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank

/-! # Proof of the simple trace comparison with a cuspidal factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.BaseChange
open Langlands.JacquetLanglands Langlands.CentralSimple Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] divisionAlgebraComparisonIsAffine divisionAlgebraComparisonSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

/-- The group scheme of a reductivity hypothesis. Writing the unit group scheme of the
division algebra as `reductiveGroupScheme hD` reuses the term of the statement's hypothesis
`hD` instead of elaborating `FiniteAlgebraUnits.groupScheme (Module.finBasis F A)` anew. -/
private abbrev reductiveGroupScheme {k : Type*} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (_ : IsConnectedReductive G) :
    GroupScheme (Spec (CommRingCat.of k)) :=
  G

set_option hygiene false in
local notation "Gₐ" => reductiveGroupScheme hD

private theorem exists_rationalGeneralLinear_of_regularDivisionUnit (F A : Type)
    [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [FiniteDimensional F A]
    [Algebra.IsCentral F A] {n : ℕ} (hn : reducedDegree F A = n) (a : Aˣ)
    (ha : IsRegular F A a) :
    ∃ r : RationalGroupPoints F GLₙ,
      IsRegularElliptic (GeneralLinearGroupPoints.rationalEquiv F n r) ∧
      (GeneralLinearGroupPoints.rationalEquiv F n r).val.charpoly =
        reducedCharpoly F A (a : A) := by
  subst n
  obtain ⟨g, hg⟩ := exists_corresponds F A a ha
  let e := GeneralLinearGroupPoints.rationalEquiv F (reducedDegree F A)
  exact ⟨e.symm g, by rw [e.apply_symm_apply]; exact ⟨hg.1, hg.2.2⟩⟩

private theorem traceClass_trace_of_intertwines
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) (B : E →L[ℂ] E) (R : F →L[ℂ] F)
    (hU : ∀ φ, U (B φ) = R (U φ)) (hB : IsTraceClass B) :
    IsTraceClass R ∧ operatorTrace R = operatorTrace B := by
  let C := U.toLinearIsometry.toContinuousLinearMap
  let D := U.symm.toLinearIsometry.toContinuousLinearMap
  have hL : (C.comp B).comp D = R := ContinuousLinearMap.ext fun φ => by
    change U (B (U.symm φ)) = R φ
    rw [hU, U.apply_symm_apply]
  have hR : B.comp (D.comp C) = B := ContinuousLinearMap.ext fun φ => by
    change B (U.symm (U φ)) = B φ
    rw [U.symm_apply_apply]
  obtain ⟨htc, -, htr⟩ := operatorTraceCyclicity E F B C D hB
  rw [hL] at htc
  rw [hL, hR] at htr
  exact ⟨htc, htr⟩

private theorem conjugate_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {x y z : G} (h : z⁻¹ * x * z = y) : (e z)⁻¹ * e x * e z = e y := by
  simpa only [map_mul, map_inv] using congrArg e h

private theorem conj_of_equiv_conj {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {x y : G} (z : H) (h : z⁻¹ * e x * z = e y) :
    (e.symm z)⁻¹ * x * e.symm z = y := by
  simpa only [MulEquiv.symm_apply_apply] using conjugate_map e.symm h

/-- A geometric expansion indexed by a family equal to `q` evaluates on bundled measures for
the family itself. -/
private theorem trace_eq_sum_of_expansion_eq {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] {R : Subgroup H} {θ : H →* H}
    {μH : Measure H} {f : H → ℂ} {t : ℂ} {m : ℕ} {q : Fin m → R}
    (h : SimpleTraceGeometricExpansion R θ μH f t q) (r : Fin m → R) (hr : r = q)
    (d : ∀ j, TwistedGeometricMeasures R θ (r j : H) μH) : t = ∑ j, (d j).term f := by
  subst hr
  exact (bundledGeometricTraceSum R θ μH f t r h d).2

private theorem term_eq_orbitalIntegral_of_covolume_one {H : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} {g : H} {ambient : Measure H}
    (d : TwistedGeometricMeasures Γ (MonoidHom.id H) g ambient)
    (h : d.rational Set.univ = 1) (f : H → ℂ) : d.term f = orbitalIntegral g d.orbital f := by
  simp only [TwistedGeometricMeasures.term, h, ENNReal.toReal_one, Complex.ofReal_one, one_mul]

private theorem division_element_ne_zero_of_charpoly_eq (F A : Type) [Field F]
    [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
    {n : ℕ} (g : GL (Fin n) F) (a : A) (ha : reducedCharpoly F A a = g.val.charpoly) :
    a ≠ 0 := by
  intro hz
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have hroot := CentralDivision.aeval_reducedCharpoly F A a
  rw [ha, hz, ← Polynomial.coeff_zero_eq_aeval_zero'] at hroot
  have hc : g.val.charpoly.coeff 0 = 0 :=
    FaithfulSMul.algebraMap_injective F A (hroot.trans (map_zero _).symm)
  exact hdet (by rw [Matrix.det_eq_sign_charpoly_coeff, hc, mul_zero])

attribute [local irreducible] normOneSubgroup rationalNormOneSubgroup twistedCentralizer
  Global.AdelicGroupPoints.topologicalSpace haarQuotientL2IntegratedAction operatorTrace
  canonicalNormOneAverage reducedCharpoly

set_option maxHeartbeats 400000 in
/-- The full canonical trace comparison for a split tensor test with a cuspidal factor. -/
theorem divisionAlgebraCuspidalSimpleTraceComparison :
    DivisionAlgebraCuspidalSimpleTraceComparisonStatement := by
  classical
  intro F _ _ A _ _ _ _ n hdim hD hG s a b w hloc ellPlace hell f' hf' f f'One fOne P P'
    hsing hmatch hzero
  have hn : reducedDegree F A = n := by
    rw [reducedDegree, hdim, pow_two, Nat.sqrt_eq]
  have hnpos : 0 < n := hn ▸ reducedDegree_pos F A
  let H := normOneSubgroup F GLₙ
  let H' := normOneSubgroup F Gₐ
  let Γ := rationalNormOneSubgroup F GLₙ
  let Γ' := rationalNormOneSubgroup F Gₐ
  let μH : Measure H := Measure.haar
  let μH' : Measure H' := Measure.haar
  let : μH.IsMulRightInvariant := normOneHaarRightInvariant F GLₙ hG.smooth hG.connectedSpace
  let : μH'.IsMulRightInvariant := normOneHaarRightInvariant F Gₐ hD.smooth hD.connectedSpace
  let : DiscreteTopology Γ := rationalNormOneSubgroup_discreteTopology F GLₙ
  let : DiscreteTopology Γ' := rationalNormOneSubgroup_discreteTopology F Gₐ
  let : CompactSpace (LeftQuotient Γ') := by
    with_reducible_and_instances exact compactSpace_divisionAlgebraNormOneRationalQuotient F A hD
  have hf'I : Integrable f' (Measure.haar : Measure (AdelicGroupPoints F Gₐ)) :=
    hf'.1.1.integrable_of_hasCompactSupport hf'.2.1
  have hExpansion := divisionAlgebraCanonicalTraceExpansion F A
  have hDivision := by
    with_reducible_and_instances exact hExpansion hD f' hf' hf'I
  have htc' : IsTraceClass (canonicalIntegratedAction F Gₐ hD f' hf'I) := by
    with_reducible_and_instances exact hDivision.1
  have hDivisionOrbits : ∃ (m' : ℕ) (q' : Fin m' → Γ'),
      (∀ i j, IsTwistedConjugate Γ' (MonoidHom.id H') (q' i : H') (q' j : H') → i = j) ∧
      (∀ j, ∃ x : H', f'One (x⁻¹ * (q' j : H') * x) ≠ 0) ∧
      (∀ z : Γ', (∃ x : H', f'One (x⁻¹ * (z : H') * x) ≠ 0) →
        ∃ j, IsTwistedConjugate Γ' (MonoidHom.id H') (q' j : H') (z : H')) ∧
      SimpleTraceGeometricExpansion Γ' (MonoidHom.id H') μH' f'One
        (operatorTrace (canonicalIntegratedAction F Gₐ hD f' hf'I)) q' := by
    with_reducible_and_instances exact hDivision.2
  obtain ⟨m', q', hdistinct', hnonzero', hcover', hexp'⟩ := hDivisionOrbits
  let T := canonicalTorus F GLₙ
  let i := canonicalComponent F GLₙ
  have hi := canonical_characterRestrict_injective F GLₙ centralSplitTorusCharacter hG
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F GLₙ hG
  have hs := isSplitComponent_canonicalComponent F GLₙ
  have hj := isSplitComponent_canonicalRestrictionComponent F GLₙ
  obtain ⟨I, hI, ⟨eT⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨hfI, hsplit⟩ := generalLinearTensorSimpleTraceFormula_of_simpleTraceFormula
    generalLinearSimpleTraceFormula generalLinearRadicalIntegralVanishing
    F n parabolicDynamic hG T i hi I eT hs.1.2
    (generalLinearTensorCuspidalHilbertSchmidt_of_pos F n hnpos parabolicDynamic hG
      T i hi I eT hs.1.2) s a b w hloc ellPlace hell
  have htB := hsplit.1
  obtain ⟨m, hSplitFamily⟩ := hsplit.2
  obtain ⟨q, hSplitOrbits⟩ := hSplitFamily
  have hdistinct := hSplitOrbits.1
  have hlocal := hSplitOrbits.2.1
  have hcover := hSplitOrbits.2.2.1
  have hsumB := @hSplitOrbits.2.2.2
  let B := haarQuotientL2IntegratedAction F GLₙ T i hi I eT hs.1.2 Measure.haar f hfI
  let Rf := canonicalIntegratedAction F GLₙ hG f hfI
  let U := splitComponentL2Equiv F GLₙ hj hs
  have hU (φ) : U (B φ) = Rf (U φ) :=
    splitComponentL2Equiv_integratedAction F GLₙ hi hj hs Measure.haar f hfI I eT φ
  obtain ⟨htc, htraceB⟩ := traceClass_trace_of_intertwines U B Rf hU htB
  let fPositive : H → ℂ := fun x =>
    ∫ a, f (positivePointMap F GLₙ T i a * x)
      ∂normalizedPositiveHaarMeasure F GLₙ T i hi I eT hs.1.2
  have hfOne : fOne = fPositive := by
    funext x
    unfold fOne canonicalNormOneAverage fPositive
    rw [intrinsicPositiveHaarMeasure_eq F GLₙ T i hi I eT hs.1.2 hs.1.1.1]
  have hexp : SimpleTraceGeometricExpansion Γ (MonoidHom.id H) μH fPositive
      (operatorTrace B) q := by
    exact @hsumB
  rw [← hfOne, ← htraceB] at hexp
  have hcoverOne (z : Γ) (hz : ∃ x : H, fOne (x⁻¹ * (z : H) * x) ≠ 0) :
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id H) (q j : H) (z : H) := by
    rw [hfOne] at hz
    exact hcover z z.property hz
  let u := rationalNormOneEquiv F GLₙ
  let u' := rationalNormOneEquiv F Gₐ
  let e := GeneralLinearGroupPoints.rationalEquiv F n
  let e' : RationalGroupPoints F Gₐ ≃* Aˣ := finiteAlgebraRationalUnitEquiv F A
  let Q' : RationalGroupPoints F Gₐ → Polynomial F := fun a => reducedCharpoly F A (e' a : A)
  have hPQ (a : RationalGroupPoints F Gₐ) : P' a = Q' a :=
    congrArg (fun x : Aˣ => reducedCharpoly F A (x : A))
      (finiteAlgebraRationalUnitEquiv_apply a).symm
  let r : Fin m → RationalGroupPoints F GLₙ := fun j => u.symm (q j)
  have hr (j : Fin m) : rationalNormOne F GLₙ (r j) = (q j : H) :=
    congrArg Subtype.val (u.apply_symm_apply (q j))
  have hregular (j : Fin m) : IsRegularElliptic (e (r j)) := by
    have hj := hlocal j
    rw [← hr j, rationalNormOne_val, GeneralLinearGroupPoints.adelicHomeomorph_rational] at hj
    let completionMap := algebraMap F (FiniteCompletion F ellPlace)
    change ((e (r j)).val.map completionMap).charpoly.Separable ∧
      Irreducible ((e (r j)).val.map completionMap).charpoly at hj
    rw [Matrix.charpoly_map] at hj
    exact ⟨(Polynomial.separable_map completionMap).mp hj.1,
      Polynomial.Monic.irreducible_of_irreducible_map completionMap _
        (e (r j)).val.charpoly_monic hj.2⟩
  let r' : Fin m' → RationalGroupPoints F Gₐ := fun j => u'.symm (q' j)
  have hr' (j : Fin m') : rationalNormOne F Gₐ (r' j) = (q' j : H') :=
    congrArg Subtype.val (u'.apply_symm_apply (q' j))
  have hsep' (j : Fin m') : (Q' (r' j)).Separable := by
    by_contra hj
    have h0 := hnonzero' j
    obtain ⟨x, hx⟩ := h0
    apply hx
    have h1 := hsing (r' j) (fun h => hj ((congrArg Polynomial.Separable (hPQ (r' j))).mp h)) x
    rwa [hr' j] at h1
  have hinj : Function.Injective (P ∘ r) := by
    intro i j hij
    obtain ⟨z, hz⟩ := exists_generalLinear_conj_of_charpoly_eq (hregular i).1 hij
    apply hdistinct i j
    rw [← hr i, ← hr j]
    apply (rationalNormOne_conjugate_iff F GLₙ (r i) (r j)).2
    exact ⟨e.symm z, conj_of_equiv_conj e z hz⟩
  have hinj' : Function.Injective (Q' ∘ r') := by
    intro i j hij
    obtain ⟨z, hz⟩ := exists_divisionUnit_conj_of_reducedCharpoly_eq F A
      (x := e' (r' i)) (y := e' (r' j)) (hsep' i) hij
    have hc := (rationalNormOne_conjugate_iff F Gₐ (r' i) (r' j)).2
      ⟨e'.symm z, conj_of_equiv_conj e' z hz⟩
    rw [hr' i, hr' j] at hc
    exact hdistinct' i j hc
  have hpoly_conj {g g' : RationalGroupPoints F GLₙ}
      (h : IsTwistedConjugate Γ (MonoidHom.id H)
        (rationalNormOne F GLₙ g) (rationalNormOne F GLₙ g')) : P g = P g' := by
    obtain ⟨z, hz⟩ := (rationalNormOne_conjugate_iff F GLₙ g g').1 h
    have he := conjugate_map e hz
    change (e g).val.charpoly = (e g').val.charpoly
    rw [← he]
    simpa only [Units.val_mul, Matrix.coe_units_inv] using
      (Matrix.charpoly_units_conj' (e z) (e g).val).symm
  have hpoly'_conj {a a' : RationalGroupPoints F Gₐ}
      (h : IsTwistedConjugate Γ' (MonoidHom.id H')
        (rationalNormOne F Gₐ a) (rationalNormOne F Gₐ a')) : Q' a = Q' a' := by
    obtain ⟨z, hz⟩ := (rationalNormOne_conjugate_iff F Gₐ a a').1 h
    have he := conjugate_map e' hz
    change reducedCharpoly F A (e' a).val = reducedCharpoly F A (e' a').val
    rw [← he]
    exact (reducedCharpoly_units_conj F A (e' a) (e' z)).symm
  have hmeas (g : RationalGroupPoints F GLₙ)
      (hg : IsRegularElliptic (e g)) :
      ∃ d : TwistedGeometricMeasures Γ (MonoidHom.id H) (rationalNormOne F GLₙ g) μH,
        d.rational Set.univ = 1 :=
    exists_unitCovolume_geometricMeasures μH Γ _
      (compactSpace_regularEllipticRationalCentralizer F n g hg)
  have hmeas' (a : RationalGroupPoints F Gₐ) :
      ∃ d : TwistedGeometricMeasures Γ' (MonoidHom.id H') (rationalNormOne F Gₐ a) μH',
        d.rational Set.univ = 1 :=
    exists_unitCovolume_geometricMeasures μH' Γ' _
      (compactSpace_rationalCentralizer_of_compact Γ' (u' a))
  let d (g : RationalGroupPoints F GLₙ) (hg : IsRegularElliptic (e g)) := (hmeas g hg).choose
  let d' (a : RationalGroupPoints F Gₐ) := (hmeas' a).choose
  have hd (g) (hg) : (d g hg).rational Set.univ = 1 := (hmeas g hg).choose_spec
  have hd' (a) : (d' a).rational Set.univ = 1 := (hmeas' a).choose_spec
  have hterms (g : RationalGroupPoints F GLₙ) (hg : IsRegularElliptic (e g))
      (a : RationalGroupPoints F Gₐ) (hpa : P g = Q' a) :
      (d g hg).term fOne = (d' a).term f'One := by
    let C := twistedCentralizer (MonoidHom.id H) (rationalNormOne F GLₙ g)
    let C' := twistedCentralizer (MonoidHom.id H') (rationalNormOne F Gₐ a)
    let R := Γ.subgroupOf C
    let R' := Γ'.subgroupOf C'
    let c := d g hg
    let c' := d' a
    have hvol : c.rational Set.univ = c'.rational Set.univ :=
      (hd g hg).trans (hd' a).symm
    have hm : orbitalIntegral (rationalNormOne F GLₙ g) c.orbital fOne =
        orbitalIntegral (rationalNormOne F Gₐ a) c'.orbital f'One := by
      with_reducible_and_instances
        exact @hmatch g a hg (hpa.trans (hPQ a).symm)
          (leftQuotientMeasurableSpace C) (leftQuotient_borelSpace C)
          (leftQuotientMeasurableSpace R) (leftQuotient_borelSpace R)
          (leftQuotientMeasurableSpace C') (leftQuotient_borelSpace C')
          (leftQuotientMeasurableSpace R') (leftQuotient_borelSpace R')
          c.centralizer c.rightInvariant c.finiteOnCompacts c.openPos
          c'.centralizer c'.rightInvariant c'.finiteOnCompacts c'.openPos
          c.orbital c.rational c'.orbital c'.rational
          c.orbital_compatible c.rational_compatible c'.orbital_compatible c'.rational_compatible hvol
    have hv := @term_eq_orbitalIntegral_of_covolume_one H _ _ _ _ _ Γ
      (rationalNormOne F GLₙ g) μH c (hd g hg) fOne
    have hv' := @term_eq_orbitalIntegral_of_covolume_one H' _ _ _ _ _ Γ'
      (rationalNormOne F Gₐ a) μH' c' (hd' a) f'One
    with_reducible_and_instances exact hv.trans (hm.trans hv'.symm)
  have hterm_zero (g : RationalGroupPoints F GLₙ) (hg : IsRegularElliptic (e g))
      (hpa : ∀ a : A, reducedCharpoly F A a ≠ P g) : (d g hg).term fOne = 0 := by
    let C := twistedCentralizer (MonoidHom.id H) (rationalNormOne F GLₙ g)
    let c := d g hg
    have h := @hzero g hg hpa (leftQuotientMeasurableSpace C) (leftQuotient_borelSpace C)
      c.centralizer c.rightInvariant c.finiteOnCompacts c.openPos c.orbital c.orbital_compatible
    exact (term_eq_orbitalIntegral_of_covolume_one c (hd g hg) fOne).trans h
  have hexists (g : RationalGroupPoints F GLₙ) (hg : IsRegularElliptic (e g))
      (hterm : (d g hg).term fOne ≠ 0) : ∃ a : RationalGroupPoints F Gₐ, P g = Q' a := by
    have hpoly : ∃ a : A, reducedCharpoly F A a = P g := by
      by_contra! h
      exact hterm (hterm_zero g hg h)
    obtain ⟨a, ha⟩ := hpoly
    have ha0 := division_element_ne_zero_of_charpoly_eq F A (e g) a ha
    refine ⟨e'.symm (Units.mk0 a ha0), ?_⟩
    change P g = reducedCharpoly F A ((e' (e'.symm (Units.mk0 a ha0))) : A)
    rw [e'.apply_symm_apply, Units.val_mk0]
    exact ha.symm
  let v (j : Fin m) := (d (r j) (hregular j)).term fOne
  let v' (j : Fin m') := (d' (r' j)).term f'One
  have hab (i : Fin m) (hi : v i ≠ 0) :
      ∃ j, P (r i) = Q' (r' j) ∧ v i = v' j := by
    obtain ⟨a, ha⟩ := hexists (r i) (hregular i) hi
    have ht := hterms (r i) (hregular i) a ha
    have hne : (d' a).term f'One ≠ 0 := fun h0 => hi (ht.trans h0)
    obtain ⟨j, hj⟩ := hcover' (u' a) ((d' a).exists_orbit_ne_zero_of_term_ne_zero f'One hne)
    change IsTwistedConjugate Γ' (MonoidHom.id H') (q' j : H') (rationalNormOne F Gₐ a) at hj
    rw [← hr' j] at hj
    exact ⟨j, ha.trans (hpoly'_conj hj).symm,
      ht.trans (((d' (r' j)).term_eq_of_rationalConjugate (d' a) hj f'One).symm)⟩
  have hba (j : Fin m') (hj : v' j ≠ 0) :
      ∃ i, P (r i) = Q' (r' j) ∧ v i = v' j := by
    obtain ⟨g, hg, hpg⟩ := exists_rationalGeneralLinear_of_regularDivisionUnit F A hn
      (e' (r' j)) (hsep' j)
    have ht := hterms g hg (r' j) hpg
    have hne : (d g hg).term fOne ≠ 0 := fun h0 => hj (ht.symm.trans h0)
    obtain ⟨i, hi⟩ := hcoverOne (u g)
      ((d g hg).exists_orbit_ne_zero_of_term_ne_zero fOne hne)
    change IsTwistedConjugate Γ (MonoidHom.id H) (q i : H) (rationalNormOne F GLₙ g) at hi
    rw [← hr i] at hi
    exact ⟨i, (hpoly_conj hi).trans hpg,
      ((d (r i) (hregular i)).term_eq_of_rationalConjugate (d g hg) hi fOne).trans ht⟩
  have hsum := sum_eq_of_nonzero_matches hinj hinj' v v' hab hba
  have hT := trace_eq_sum_of_expansion_eq hexp (fun j => u (r j))
    (funext fun j => u.apply_symm_apply (q j)) (fun j => d (r j) (hregular j))
  have hT' := trace_eq_sum_of_expansion_eq hexp' (fun j => u' (r' j))
    (funext fun j => u'.apply_symm_apply (q' j)) (fun j => d' (r' j))
  have hfinal : operatorTrace (canonicalIntegratedAction F Gₐ hD f' hf'I) = operatorTrace Rf :=
    hT'.trans (hsum.symm.trans hT.symm)
  refine ⟨hf'I, hfI, ?_, ?_, ?_⟩
  · with_reducible_and_instances exact htc'
  · with_reducible_and_instances exact htc
  · with_reducible_and_instances exact hfinal

end Langlands.TraceFormula
