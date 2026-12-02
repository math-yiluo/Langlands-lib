import Langlands.TraceFormula.SingleOrbitSimpleTwistedTrace
import Langlands.TraceFormula.GeneralLinearRationalEllipticTwistedTraceFormulaProof
import Langlands.TraceFormula.AdelicRegularCentralizer
import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof

/-! # The twisted simple trace formula on a single rationally σ-elliptic orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.BaseChange
open Langlands.Analysis.OperatorIdeals AdelicGroupAutomorphism

universe u

/-- The norm of a σ-elliptic element is regular semisimple. -/
theorem isRegularSemisimple_cyclicNorm_of_isSigmaElliptic {F E : Type*} [Field F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} {l n : ℕ} {δ : GeneralLinear n E}
    (h : IsSigmaElliptic σ l δ) : IsRegularSemisimple (cyclicNorm σ l δ) := by
  obtain ⟨c, ⟨g, hg⟩, hc⟩ := h
  have hb := isRegularSemisimple_baseChange (E := E) hc.isRegularSemisimple
  rw [← hg] at hb
  exact (isRegularSemisimple_conj_iff g _).mp hb

private theorem ellipticCommute_of_inv_mul_conj_eq {G : Type*} [Group G] {x y : G}
    (h : x⁻¹ * y * x = y) : Commute x y := by
  change x * y = y * x
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using
    (congrArg (fun z => x * z) h).symm

section CyclicNorm

variable {G : Type*} [Group G]

private def ellipticOrderedNorm (f : MulAut G) (l : ℕ) (x : G) : G :=
  ((List.range l).map fun i => (f ^ i) x).prod

private theorem ellipticOrderedNorm_succ (f : MulAut G) (l : ℕ) (x : G) :
    ellipticOrderedNorm f (l + 1) x = ellipticOrderedNorm f l x * (f ^ l) x := by
  simp [ellipticOrderedNorm, List.range_succ]

private theorem ellipticOrderedNorm_twistedConj (f : MulAut G) (l : ℕ) (x z : G) :
    ellipticOrderedNorm f l (x⁻¹ * z * f x) =
      x⁻¹ * ellipticOrderedNorm f l z * (f ^ l) x := by
  induction l with
  | zero => simp [ellipticOrderedNorm]
  | succ l ih =>
    rw [ellipticOrderedNorm_succ, ellipticOrderedNorm_succ, ih,
      map_mul, map_mul, map_inv, ← MulAut.mul_apply, ← pow_succ]
    group

end CyclicNorm

private theorem ellipticCommutative_toMonoidHom {H : Type*} [Group H]
    [TopologicalSpace H] (θ : H ≃ₜ* H) (r : H)
    (h : ∀ x y : twistedCentralizer θ r, x * y = y * x) :
    ∀ x y : twistedCentralizer θ.toMonoidHom r, x * y = y * x :=
  h

private theorem ellipticTwistedConjugate_toMonoidHom_iff {H : Type*} [Group H]
    [TopologicalSpace H] (R : Subgroup H) (θ : H ≃ₜ* H) (r q : H) :
    IsTwistedConjugate R θ.toMonoidHom r q ↔ IsTwistedConjugate R θ r q :=
  Iff.rfl

private theorem ellipticNonzeroOrbit_toMonoidHom_iff {H : Type*} [Group H]
    [TopologicalSpace H] (θ : H ≃ₜ* H) (q : H) (f : H → ℂ) :
    (∃ x : H, f (x⁻¹ * q * θ.toMonoidHom x) ≠ 0) ↔
      (∃ x : H, f (x⁻¹ * q * θ x) ≠ 0) :=
  Iff.rfl

private theorem ellipticGeometricExpansion_toMonoidHom {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (R : Subgroup H) (θ : H ≃ₜ* H) (μH : Measure H) (f : H → ℂ) (t : ℂ)
    {m : ℕ} (r : Fin m → R)
    (h :
      let C (j : Fin m) := twistedCentralizer θ (r j : H)
      let D (j : Fin m) := R.subgroupOf (C j)
      ∀ [∀ j, MeasurableSpace (LeftQuotient (C j))]
        [∀ j, BorelSpace (LeftQuotient (C j))]
        [∀ j, MeasurableSpace (LeftQuotient (D j))]
        [∀ j, BorelSpace (LeftQuotient (D j))]
        (μC : ∀ j, Measure (C j)) [∀ j, (μC j).IsMulRightInvariant]
        [∀ j, IsFiniteMeasureOnCompacts (μC j)] [∀ j, (μC j).IsOpenPosMeasure]
        (νC : ∀ j, Measure (LeftQuotient (C j))) (νD : ∀ j, Measure (LeftQuotient (D j))),
        (∀ j, IsCompatible (C j) μH (μC j) (νC j)) →
        (∀ j, IsCompatible (D j) (μC j) Measure.count (νD j)) →
        (∀ j, νD j Set.univ ≠ ⊤) ∧
        (∀ j, Integrable (twistedOrbitFunction θ (r j : H) f) (νC j)) ∧
        t = ∑ j, ((νD j Set.univ).toReal : ℂ) * twistedOrbitalIntegral θ (r j : H) (νC j) f) :
    SimpleTraceGeometricExpansion R θ.toMonoidHom μH f t r :=
  @h

/-- A geometric expansion supported on one rational class has one orbital term
when the twisted centralizers of its representatives are commutative. -/
private theorem ellipticSingleOrbitTerm {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] (R : Subgroup H)
    (θ : H ≃ₜ* H) (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (hR : IsDiscrete (R : Set H)) (r₀ : R)
    (d₀ : TwistedGeometricMeasures R θ.toMonoidHom (r₀ : H) μH) (f : H → ℂ) (t : ℂ)
    {m : ℕ} (r : Fin m → R)
    (hComm : ∀ j, ∀ x y : twistedCentralizer θ (r j : H), x * y = y * x)
    (hDistinct : ∀ j k, IsTwistedConjugate R θ (r j : H) (r k : H) → j = k)
    (hCover : ∀ q ∈ R, (∃ x : H, f (x⁻¹ * q * θ x) ≠ 0) →
      ∃ j, IsTwistedConjugate R θ (r j : H) q)
    (hIso : ∀ q : R, (∃ x : H, f (x⁻¹ * (q : H) * θ x) ≠ 0) →
      IsTwistedConjugate R θ (q : H) (r₀ : H))
    (h :
      let C (j : Fin m) := twistedCentralizer θ (r j : H)
      let D (j : Fin m) := R.subgroupOf (C j)
      ∀ [∀ j, MeasurableSpace (LeftQuotient (C j))]
        [∀ j, BorelSpace (LeftQuotient (C j))]
        [∀ j, MeasurableSpace (LeftQuotient (D j))]
        [∀ j, BorelSpace (LeftQuotient (D j))]
        (μC : ∀ j, Measure (C j)) [∀ j, (μC j).IsMulRightInvariant]
        [∀ j, IsFiniteMeasureOnCompacts (μC j)] [∀ j, (μC j).IsOpenPosMeasure]
        (νC : ∀ j, Measure (LeftQuotient (C j))) (νD : ∀ j, Measure (LeftQuotient (D j))),
        (∀ j, IsCompatible (C j) μH (μC j) (νC j)) →
        (∀ j, IsCompatible (D j) (μC j) Measure.count (νD j)) →
        (∀ j, νD j Set.univ ≠ ⊤) ∧
        (∀ j, Integrable (twistedOrbitFunction θ (r j : H) f) (νC j)) ∧
        t = ∑ j, ((νD j Set.univ).toReal : ℂ) * twistedOrbitalIntegral θ (r j : H) (νC j) f) :
    (d₀.orbitalValue f ≠ 0 → d₀.rational Set.univ ≠ ⊤) ∧ t = d₀.term f := by
  apply singleOrbitGeometricTrace r₀ d₀ f t r
  · exact hDistinct
  · exact fun q => hCover q q.property
  · exact hIso
  · exact fun j => nonempty_twistedGeometricMeasures_of_commutative hR θ.continuous
      (ellipticCommutative_toMonoidHom θ (r j : H) (hComm j))
  · exact bundledGeometricTraceSum R θ.toMonoidHom μH f t r
      (ellipticGeometricExpansion_toMonoidHom R θ μH f t r (@h))

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option maxRecDepth 3200 in
set_option maxHeartbeats 400000 in
/-- A rational norm-one point whose image under the adelic comparison is a rational σ-elliptic
matrix has commutative twisted centralizer in the norm-one subgroup. -/
theorem twistedCentralizer_commutative_of_isSigmaElliptic
    (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ) (hσ : IsCyclicAlgebra σ l)
    (n : ℕ) :
    let H := normOneSubgroup K Wₙ
    let θ := normOneAut K (unitGaloisAut K L GLₙ σ)
    let Φ : AdelicGroupPoints K Wₙ → AdelicGL L n := fun g =>
      GeneralLinearGroupPoints.adelicHomeomorph L n
        (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ)
          (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L))
          (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom
          (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ g))
    ∀ (r : rationalNormOneSubgroup K Wₙ) (a : RationalGL L n),
      Φ ((r : H) : AdelicGroupPoints K Wₙ) = AdelicGL.rational L n a →
      IsSigmaElliptic σ l a →
      ∀ x y : twistedCentralizer θ (r : H), x * y = y * x := by
  intro H θ Φ r a hra hell x y
  let A := AdelicGroupPoints K Wₙ
  let q : A := (r : H)
  let α := unitGaloisAutHom K L GLₙ
  let f : MulAut A := (adelicAut K (α σ)).toMulEquiv
  obtain ⟨⟨E, hE⟩, hTwist, -⟩ := generalLinearWeilAdelicTwist.{u} K L n
  have hEΦ : ⇑E = Φ := hE
  have ha : AdelicGL.rational L n a = E q := by
    rw [hEΦ]
    exact hra.symm
  have hf (j : ℕ) (z : A) : (f ^ j) z = adelicAut K (α (σ ^ j)) z := by
    induction j with
    | zero => rw [pow_zero, MulAut.one_apply, pow_zero, map_one, adelicAut_one_apply]
    | succ j ih =>
      rw [pow_succ' f, MulAut.mul_apply, ih, pow_succ' σ, map_mul, adelicAut_mul_apply]
      rfl
  have hfL (z : A) : (f ^ l) z = z := by
    rw [hf, hσ.pow_eq_one, map_one, adelicAut_one_apply]
  let N : A → A := fun g =>
    ((List.range l).map fun k => adelicAut K (unitGaloisAut K L GLₙ (σ ^ k)) g).prod
  have hN (z : A) : N z = ellipticOrderedNorm f l z := by
    change ((List.range l).map fun j => adelicAut K (α (σ ^ j)) z).prod =
      ((List.range l).map fun j => (f ^ j) z).prod
    congr 1
    apply List.map_congr_left
    intro j _
    exact (hf j z).symm
  have hNorm : E (N q) = AdelicGL.rational L n (cyclicNorm σ l a) := by
    change E (((List.range l).map fun j => adelicAut K (α (σ ^ j)) q).prod) = _
    rw [map_list_prod, cyclicNorm, map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    change E (adelicAut K (unitGaloisAut K L GLₙ (σ ^ j)) q) =
      AdelicGL.rational L n (entrywiseAut (σ ^ j) n a)
    calc
      _ = Φ (adelicAut K (unitGaloisAut K L GLₙ (σ ^ j)) q) := congrFun hEΦ _
      _ = AdelicGLTransport.adelicEquiv n (σ ^ j).toRingEquiv (Φ q) := hTwist _ _
      _ = AdelicGLTransport.adelicEquiv n (σ ^ j).toRingEquiv (AdelicGL.rational L n a) := by
        rw [ha, hEΦ]
      _ = _ := AdelicGLTransport.adelicEquiv_rational n (σ ^ j).toRingEquiv a
  have hNormReg : IsRegularSemisimple (cyclicNorm σ l a) :=
    isRegularSemisimple_cyclicNorm_of_isSigmaElliptic hell
  let e : H →* AdelicGL L n := E.toMonoidHom.comp H.subtype
  have he : Function.Injective e := E.injective.comp Subtype.val_injective
  have hCent (z : twistedCentralizer θ (r : H)) :
      Commute (e z.val) (AdelicGL.rational L n (cyclicNorm σ l a)) := by
    let b : A := z.val
    have hb : b⁻¹ * q * f b = q :=
      congrArg (fun p : H => (p : A)) z.property
    have hn := ellipticOrderedNorm_twistedConj f l b q
    rw [hb, hfL] at hn
    have hComm : Commute b (N q) := by
      rw [hN]
      exact ellipticCommute_of_inv_mul_conj_eq hn.symm
    have hImage := hComm.map E
    rw [hNorm] at hImage
    exact hImage
  apply Subtype.ext
  apply he
  change e (x.val * y.val) = e (y.val * x.val)
  rw [map_mul, map_mul]
  exact adelicGL_commute_of_regular_rational_centralizer L n hNormReg (hCent x) (hCent y)

set_option maxRecDepth 3000 in
/-- The twisted simple trace formula after isolating one rational class, every contributing class
being rationally σ-elliptic. -/
def GeneralLinearRationalEllipticSingleOrbitTwistedTraceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (n : ℕ) (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Wₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K Wₙ)).IsMulRightInvariant],
    i ≫ (unitGaloisAut K L GLₙ σ).asIso.hom = i →
    let H := normOneSubgroup K Wₙ
    let R := rationalNormOneSubgroup K Wₙ
    let μG : Measure (AdelicGroupPoints K Wₙ) := Measure.haar
    let Θ := adelicAut K (unitGaloisAut K L GLₙ σ)
    let θ := normOneAut K (unitGaloisAut K L GLₙ σ)
    let Φ : AdelicGroupPoints K Wₙ → AdelicGL L n := fun g =>
      GeneralLinearGroupPoints.adelicHomeomorph L n
        (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ)
          (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L))
          (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom
          (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ g))
    ∀ f₁ f₂ : C_c(AdelicGroupPoints K Wₙ, ℂ),
      (∀ h₁ : Integrable f₁ μG,
        IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K Wₙ hPD hG T i hi I e hc μG f₁ h₁)) →
      (∀ h₂ : Integrable f₂ μG,
        IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K Wₙ hPD hG T i hi I e hc μG f₂ h₂)) →
      (∀ (P : ProperRationalParabolic Wₙ) (x y : AdelicGroupPoints K Wₙ),
        ∫ m, f₂ (x * (m : AdelicGroupPoints K Wₙ) * y)
          ∂properParabolicHaarMeasure K Wₙ hPD hG P = 0) →
    let f : AdelicGroupPoints K Wₙ → ℂ := fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μG
    let fOne : H → ℂ := fun x =>
      ∫ a, f (positivePointMap K Wₙ T i a * (x : AdelicGroupPoints K Wₙ))
        ∂normalizedPositiveHaarMeasure K Wₙ T i hi I e hc
    ∀ (r₀ : R) (d₀ : TwistedGeometricMeasures R θ.toMonoidHom (r₀ : H) Measure.haar),
      (∀ q : R, (∃ x : H, fOne (x⁻¹ * (q : H) * θ x) ≠ 0) →
        (∃ δ : RationalGL L n, Φ ((q : H) : AdelicGroupPoints K Wₙ) = AdelicGL.rational L n δ ∧
          IsSigmaElliptic σ l δ) ∧
        IsTwistedConjugate R θ (q : H) (r₀ : H)) →
      ∃ (hΘ : ∀ x, Θ x ∈ positiveRationalSubgroup K Wₙ T i ↔
          x ∈ positiveRationalSubgroup K Wₙ T i)
        (hΘμ : MeasurePreserving (quotientAutomorphism (positiveRationalSubgroup K Wₙ T i) Θ hΘ).symm
          (positiveRationalQuotientHaarMeasure K Wₙ T i)
          (positiveRationalQuotientHaarMeasure K Wₙ T i))
        (h : Integrable f μG),
        let X := haarQuotientL2IntegratedAction K Wₙ T i hi I e hc μG f h
        let S := twistOperator (positiveRationalSubgroup K Wₙ T i) Θ hΘ
          (positiveRationalQuotientHaarMeasure K Wₙ T i) hΘμ
        IsTraceClass X ∧
        (d₀.orbitalValue fOne ≠ 0 → d₀.rational Set.univ ≠ ⊤) ∧
        operatorTrace (X.comp S) = d₀.term fOne

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option maxRecDepth 3700 in
set_option maxHeartbeats 400000 in
theorem generalLinearRationalEllipticSingleOrbitTwistedTrace :
    GeneralLinearRationalEllipticSingleOrbitTwistedTraceStatement.{u} := by
  intro K kF kN L lF lN alg fin σ l hσ n hPD hG T i hi hIndex I hI e hc hRight hFix
  dsimp only
  intro f₁ f₂ h₁ h₂ hP r₀ d₀ hIso
  have hFormula := @generalLinearRationalEllipticTwistedTraceFormula.{u}
    K kF kN L lF lN alg fin σ l hσ n hPD hG T i hi hIndex I hI e hc hRight hFix
  dsimp only at hFormula
  have hExpansion := hFormula f₁ f₂ h₁ h₂ hP (fun q hq h => (hIso ⟨q, hq⟩ h).1)
  obtain ⟨hΘ, hΘμ, h, hClass, m, r, hDistinct, hReg, hCover, hSum⟩ := hExpansion
  refine ⟨hΘ, hΘμ, h, hClass, ?_⟩
  let : IsAffineHom (Wₙ).X.hom := hG.isAffineHom
  let : IsAffine (Wₙ).X.left := isAffine_of_isAffineHom (Wₙ).X.hom
  let : Smooth (Wₙ).X.hom := hG.smooth
  let : LocallyOfFiniteType (Wₙ).X.hom := inferInstance
  refine ellipticSingleOrbitTerm (rationalNormOneSubgroup K Wₙ)
    (normOneAut K (unitGaloisAut K L GLₙ σ)) Measure.haar
    (isDiscrete_rationalNormOneSubgroup K Wₙ) r₀ d₀ _ _ r ?_ ?_ ?_ ?_ ?_
  · intro j
    obtain ⟨δ, hδ, hell⟩ := (hReg j).2
    exact twistedCentralizer_commutative_of_isSigmaElliptic K L σ l hσ n (r j) δ hδ hell
  · with_reducible exact hDistinct
  · with_reducible exact hCover
  · intro q hq
    with_reducible exact (hIso q hq).2
  · dsimp only
    with_reducible exact @hSum

end Langlands.TraceFormula
