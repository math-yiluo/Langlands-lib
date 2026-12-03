import Langlands.TraceFormula.DivisionAlgebraProductOrbitalMatching
import Langlands.TraceFormula.CuspidalProductTestMatrix
import Langlands.TraceFormula.DivisionRationalOrbitSupport
import Langlands.TraceFormula.SplitRationalOrbitVanishing
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonStatement
import Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularityStatement
import Langlands.TraceFormula.DivisionAlgebraCuspidalSimpleTraceComparisonStatement
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof

/-!
# The trace comparison for restricted products with a cuspidal factor, from the tensor comparison

The comparison of the traces on the full canonical quotients of `GL_n` and of the unit group of
a central division algebra, for locally matching restricted product tests with a cuspidal
factor at the first division place and regular elliptic support at the second, follows from
the simple trace comparison for tensors with matching rational orbital terms and from the
regularity of restricted product tests on the unit group.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Polynomial
open scoped CategoryTheory.MonObj TensorProduct NNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis.OperatorIdeals
open Langlands.CentralSimple
open Langlands.Automorphic.GroupSchemeFunctions GlobalizationTensor
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.BaseChange
open FiniteAlgebraUnits.PlaceChart (placeChart)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance rangeProductMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance rangeProductMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

local instance (p : Langlands.Global.FinitePlace F) : ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p
local instance (p : Langlands.Global.FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
  FiniteCompletion.isNonarchimedeanLocalField p
local instance (p : Langlands.Global.FinitePlace F) : MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) := borel _
local instance (p : Langlands.Global.FinitePlace F) : BorelSpace (GeneralLinear n (FiniteCompletion F p)) := ⟨rfl⟩
local instance (p : Langlands.Global.FinitePlace F) : T2Space (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_t2Space (FiniteCompletion F p) n
local instance (p : Langlands.Global.FinitePlace F) : LocallyCompactSpace (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F p) n
local instance (p : Langlands.Global.FinitePlace F) : SecondCountableTopology (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_secondCountableTopology (FiniteCompletion F p) n

variable {p₁ p₂ : Langlands.Global.FinitePlace F}
  {Δ₁ : Type} [DivisionRing Δ₁] [Algebra (FiniteCompletion F p₁) Δ₁]
  [FiniteDimensional (FiniteCompletion F p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion F p₁) Δ₁]
  [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion F p₁) Δ₁] [IsTopologicalRing Δ₁]
  {Δ₂ : Type} [DivisionRing Δ₂] [Algebra (FiniteCompletion F p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion F p₂) Δ₂] [Algebra.IsCentral (FiniteCompletion F p₂) Δ₂]
  [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion F p₂) Δ₂] [IsTopologicalRing Δ₂]

local instance : MeasurableSpace Δ₁ˣ := borel _
local instance : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance : MeasurableSpace Δ₂ˣ := borel _
local instance : BorelSpace Δ₂ˣ := ⟨rfl⟩

section Linearity

variable (F : Type) [Field F] [NumberField F] (H : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine H.X.left]

/-- Constant multiples of adelic test functions are adelic test functions. -/
theorem isAdelicTestFunction_const_mul {β : AdelicGroupPoints F H → ℂ}
    (hβ : IsAdelicTestFunction F H β) (c : ℂ) :
    IsAdelicTestFunction F H (fun g => c * β g) := by
  obtain ⟨⟨hβc, hβs, L, hLo, hL⟩, hβk, L', hL'o, hL'⟩ := hβ
  refine ⟨⟨continuous_const.mul hβc, ?_, L, hLo, ?_⟩,
    HasCompactSupport.mul_left (f := fun _ => c) hβk, L', hL'o, ?_⟩
  · intro b
    exact (InfinitePlotSmoothFunctions F H).smul_mem c (hβs b)
  · exact fun l hl g => congrArg (c * ·) (hL l hl g)
  · exact fun l hl g => congrArg (c * ·) (hL' l hl g)

variable [LocallyOfFiniteType H.X.hom]

/-- The canonical integrated action depends only on the weight. -/
theorem canonicalIntegratedAction_congr (hH : IsConnectedReductive H)
    {f₁ f₂ : AdelicGroupPoints F H → ℂ} (h : f₁ = f₂)
    (h₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints F H)))
    (h₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints F H))) :
    canonicalIntegratedAction F H hH f₁ h₁ = canonicalIntegratedAction F H hH f₂ h₂ := by
  subst h
  rfl

/-- The canonical integrated action commutes with multiplication of the weight by a
constant. -/
theorem canonicalIntegratedAction_const_mul (hH : IsConnectedReductive H) (a : ℂ)
    (f : AdelicGroupPoints F H → ℂ)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F H)))
    (haf : Integrable (fun x => a * f x) (Measure.haar : Measure (AdelicGroupPoints F H))) :
    canonicalIntegratedAction F H hH (fun x => a * f x) haf =
      a • canonicalIntegratedAction F H hH f hf := by
  refine ContinuousLinearMap.ext fun x => ?_
  change (∫ g, (a * f g) • canonicalL2RightAction F H centralSplitTorusCharacter hH g x
      ∂(Measure.haar : Measure (AdelicGroupPoints F H))) =
    a • ∫ g, f g • canonicalL2RightAction F H centralSplitTorusCharacter hH g x
      ∂(Measure.haar : Measure (AdelicGroupPoints F H))
  rw [← integral_smul]
  simp only [mul_smul]

end Linearity

/-- The simple trace comparison for one tensor, with the orbital hypotheses stated for the
Borel structures of the coset spaces and for corresponding rational points. -/
theorem simpleTraceComparison_singleTensor
    (hT : DivisionAlgebraCuspidalSimpleTraceComparisonStatement)
    (hdim : Module.finrank F A = n ^ 2)
    (hD : IsConnectedReductive D) (hG : IsConnectedReductive G)
    (a : ArchimedeanGL.SmoothCompactKernel F n) (b : CompactFiniteGLTest F n)
    (w v : Langlands.Global.FinitePlace F)
    (hvan : ∀ (p q : ℕ) (hpq : p + q = n), 0 < p → 0 < q →
      letI : MeasurableSpace (Matrix (Fin p) (Fin q) (FiniteCompletion F w)) := borel _
      ∀ ν : Measure (Matrix (Fin p) (Fin q) (FiniteCompletion F w)), ν.IsAddHaarMeasure →
        ∀ x y : FiniteAdelicGL F n,
          ∫ Z, b.val (x * FiniteAdelicGL.localInclusion F n w
            (Langlands.GeneralLinear.blockUnipotent hpq Z) * y) ∂ν = 0)
    (hell : ∀ g ∈ tsupport (adelicTestTensor F n a b),
      IsRegularElliptic (FiniteAdelicGL.localProjection F n v (AdelicGL.finite F n g)))
    (f' : AdelicGroupPoints F D → ℂ) (hf' : IsAdelicTestFunction F D f')
    (H1 : ∀ r' : RationalGroupPoints F D,
      ¬ (reducedCharpoly F A (finiteAlgebraRationalUnit r' : A)).Separable →
      ∀ x : normOneSubgroup F D,
        canonicalNormOneAverage F D hD f' (x⁻¹ * rationalNormOne F D r' * x) = 0)
    (H2 : ∀ (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D),
      Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
        (finiteAlgebraRationalUnit r') →
      ∀ (μC : Measure Z[rationalNormOne F G r]) [μC.IsMulRightInvariant]
        [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
        (μC' : Measure Z[rationalNormOne F D r']) [μC'.IsMulRightInvariant]
        [IsFiniteMeasureOnCompacts μC'] [μC'.IsOpenPosMeasure]
        (ν : Measure (LeftQuotient Z[rationalNormOne F G r]))
        (νR : Measure (LeftQuotient
          ((rationalNormOneSubgroup F G).subgroupOf Z[rationalNormOne F G r])))
        (ν' : Measure (LeftQuotient Z[rationalNormOne F D r']))
        (νR' : Measure (LeftQuotient
          ((rationalNormOneSubgroup F D).subgroupOf Z[rationalNormOne F D r']))),
        IsCompatible Z[rationalNormOne F G r]
          (Measure.haar : Measure (normOneSubgroup F G)) μC ν →
        IsCompatible ((rationalNormOneSubgroup F G).subgroupOf Z[rationalNormOne F G r])
          μC Measure.count νR →
        IsCompatible Z[rationalNormOne F D r']
          (Measure.haar : Measure (normOneSubgroup F D)) μC' ν' →
        IsCompatible ((rationalNormOneSubgroup F D).subgroupOf Z[rationalNormOne F D r'])
          μC' Measure.count νR' →
        νR Set.univ = νR' Set.univ →
        orbitalIntegral (rationalNormOne F G r) ν
            (canonicalNormOneAverage F G hG (fun g => adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g))) =
          orbitalIntegral (rationalNormOne F D r') ν' (canonicalNormOneAverage F D hD f'))
    (H3 : ∀ r : RationalGroupPoints F G,
      IsRegularElliptic (GeneralLinearGroupPoints.rationalEquiv F n r) →
      (∀ a' : A, reducedCharpoly F A a' ≠
        ((GeneralLinearGroupPoints.rationalEquiv F n r : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F).charpoly) →
      ∀ (μC : Measure Z[rationalNormOne F G r]) [μC.IsMulRightInvariant]
        [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
        (ν : Measure (LeftQuotient Z[rationalNormOne F G r])),
        IsCompatible Z[rationalNormOne F G r]
          (Measure.haar : Measure (normOneSubgroup F G)) μC ν →
        orbitalIntegral (rationalNormOne F G r) ν
          (canonicalNormOneAverage F G hG (fun g => adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g))) = 0) :
    ∃ (hf'i : Integrable f' (Measure.haar : Measure (AdelicGroupPoints F D)))
      (hf : Integrable (fun g => adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g)) (Measure.haar : Measure (AdelicGroupPoints F G))),
      IsTraceClass (canonicalIntegratedAction F D hD f' hf'i) ∧
      IsTraceClass (canonicalIntegratedAction F G hG (fun g => adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g)) hf) ∧
      operatorTrace (canonicalIntegratedAction F D hD f' hf'i) =
        operatorTrace (canonicalIntegratedAction F G hG (fun g => adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g)) hf) := by
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      have hone : (fun g : AdelicGroupPoints F G => ∑ _j : Fin 1,
          adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g)) =
          fun g => adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g) := by
        funext g
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      rename_i fieldF numberFieldF divisionA algebraFA dimensionA centralA
      have hComparison := @hT F fieldF numberFieldF A divisionA algebraFA dimensionA centralA n
        hdim hD hG 1 (fun _ => a) (fun _ => b) (fun _ => w) (fun _ => hvan) v
        (fun _ => hell) f' hf'
      dsimp only at hComparison
      have havg := congrArg (canonicalNormOneAverage F G hG) hone
      obtain ⟨hf'i, hfs, htc', htc, htr⟩ := hComparison H1
        (by
          intro r r' hre hP i₁ b₁ i₂ b₂ i₃ b₃ i₄ b₄ μC hRightC hFinC hPosC μD hRightD hFinD hPosD
            νC νR νD νRD hνC hνR hνD hνRD hmass
          have e₁ := b₁.measurable_eq
          subst e₁
          have e₂ := b₂.measurable_eq
          subst e₂
          have e₃ := b₃.measurable_eq
          subst e₃
          have e₄ := b₄.measurable_eq
          subst e₄
          have hcorr : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
              (finiteAlgebraRationalUnit r') := ⟨hre, (congrArg Polynomial.Separable hP).mp hre.1, hP⟩
          with_reducible
            exact (congrArg (orbitalIntegral (rationalNormOne F G r) νC) havg).trans
              (@H2 r r' hcorr μC hRightC hFinC hPosC μD hRightD hFinD hPosD νC νR νD νRD
                hνC hνR hνD hνRD hmass))
        (by
          intro r hre hno i bi μC hRightC hFinC hPosC νC hν
          have e := bi.measurable_eq
          subst e
          with_reducible
            exact (congrArg (orbitalIntegral (rationalNormOne F G r) νC) havg).trans
              (@H3 r hre hno μC hRightC hFinC hPosC νC hν))
      have hf : Integrable
          (fun g => adelicTestTensor F n a b (GeneralLinearGroupPoints.adelicHomeomorph F n g))
          (Measure.haar : Measure (AdelicGroupPoints F G)) := hone ▸ hfs
      have hcongr := canonicalIntegratedAction_congr F G hG hone hfs hf
      with_reducible
        exact ⟨hf'i, hf, htc', (congrArg IsTraceClass hcongr).mp htc,
          htr.trans (congrArg operatorTrace hcongr)⟩

omit [Algebra.IsCentral F A] [Algebra.IsCentral (FiniteCompletion F p₁) Δ₁]
  [IsTopologicalRing Δ₁] [Algebra.IsCentral (FiniteCompletion F p₂) Δ₂] [IsTopologicalRing Δ₂] in
/-- The local factors of a division test given by Schwartz–Bruhat functions in the charts
are locally constant and compactly supported. -/
theorem chartedFactors_locallyConstant (C : DivisionAlgebraAwayCharts A n p₁ p₂)
    (t₁ : FiniteCompletion F p₁ ⊗[F] A ≃ₐ[FiniteCompletion F p₁] Δ₁)
    (t₂ : FiniteCompletion F p₂ ⊗[F] A ≃ₐ[FiniteCompletion F p₂] Δ₂)
    (S : Finset (Langlands.Global.FinitePlace F))
    (floc : ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (GeneralLinear n (FiniteCompletion F p)))
    (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ)
    (φ' : ∀ p : Langlands.Global.FinitePlace F, PlaceGroupPoints F D (.inr p) → ℂ)
    (hφ₁ : ∀ x : PlaceGroupPoints F D (.inr p₁), φ' p₁ x =
      f'₁ (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₁ x)))
    (hφ₂ : ∀ x : PlaceGroupPoints F D (.inr p₂), φ' p₂ x =
      f'₂ (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₂ x)))
    (hφ : ∀ p ∈ S, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
      φ' p x = floc p (Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
        (finiteAlgebraPlaceUnitEquiv F A p x))) :
    ∀ p ∈ S, IsLocallyConstant (φ' p) ∧ HasCompactSupport (φ' p) := by
  have h1 : IsLocallyConstant (φ' p₁) ∧ HasCompactSupport (φ' p₁) := by
    have e : φ' p₁ = fun x => f'₁ (placeChart A p₁ t₁ x) := funext fun x => hφ₁ x
    rw [e]
    exact ⟨f'₁.locallyConstant.comp_continuous (placeChart A p₁ t₁).continuous,
      f'₁.hasCompactSupport.comp_homeomorph (placeChart A p₁ t₁).toHomeomorph⟩
  have h2 : IsLocallyConstant (φ' p₂) ∧ HasCompactSupport (φ' p₂) := by
    have e : φ' p₂ = fun x => f'₂ (placeChart A p₂ t₂ x) := funext fun x => hφ₂ x
    rw [e]
    exact ⟨f'₂.locallyConstant.comp_continuous (placeChart A p₂ t₂).continuous,
      f'₂.hasCompactSupport.comp_homeomorph (placeChart A p₂ t₂).toHomeomorph⟩
  intro p hp
  by_cases e₁ : p = p₁
  · rw [e₁]
    exact h1
  by_cases e₂ : p = p₂
  · rw [e₂]
    exact h2
  let ψ : PlaceGroupPoints F D (.inr p) ≃ₜ* GeneralLinear n (FiniteCompletion F p) :=
    (finiteSplitPointEquiv A n p (C.finite p e₁ e₂)).trans (localGLHomeomorph F n (.inr p))
  have e : φ' p = fun x => floc p (ψ x) := funext fun x =>
    (hφ p hp e₁ e₂ x).trans (congrArg (floc p)
      (localGLEquiv_finiteSplitPointEquiv A n p (C.finite p e₁ e₂) x).symm)
  rw [e]
  exact ⟨(floc p).locallyConstant.comp_continuous ψ.continuous,
    (floc p).hasCompactSupport.comp_homeomorph ψ.toHomeomorph⟩

/-- The trace comparison for restricted products with a cuspidal factor, for a division algebra
with chosen charts away from the two division places. -/
theorem cuspidalRangeProductTraceComparison_of_charts
    (hT : DivisionAlgebraCuspidalSimpleTraceComparisonStatement)
    (hReg : DivisionAlgebraRestrictedTestRegularityStatement)
    (hdim : Module.finrank F A = n ^ 2) (hPD : ParabolicDynamicStatement.{0})
    (hD : IsConnectedReductive D) (hG : IsConnectedReductive G) (hne : p₁ ≠ p₂)
    (t₁ : FiniteCompletion F p₁ ⊗[F] A ≃ₐ[FiniteCompletion F p₁] Δ₁)
    (t₂ : FiniteCompletion F p₂ ⊗[F] A ≃ₐ[FiniteCompletion F p₂] Δ₂)
    (m₁ : Measure (GeneralLinear n (FiniteCompletion F p₁))) [m₁.IsHaarMeasure]
    (m₁' : Measure Δ₁ˣ) [m₁'.IsHaarMeasure]
    (m₂ : Measure (GeneralLinear n (FiniteCompletion F p₂))) [m₂.IsHaarMeasure]
    (m₂' : Measure Δ₂ˣ) [m₂'.IsHaarMeasure]
    (C : DivisionAlgebraAwayCharts A n p₁ p₂) :
    ∃ c : ℝ, 0 < c ∧
      ∀ S : Finset (Langlands.Global.FinitePlace F), C.exceptional ⊆ S →
      ∀ (fInf : ArchimedeanGL.SmoothCompactKernel F n)
        (floc : ∀ p : Langlands.Global.FinitePlace F,
          SchwartzBruhat (GeneralLinear n (FiniteCompletion F p)))
        (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ),
        HasVanishingConstantTerms (floc p₁ : GeneralLinear n (FiniteCompletion F p₁) → ℂ) →
        IsEllipticSupported (floc p₂ : GeneralLinear n (FiniteCompletion F p₂) → ℂ) →
        IsDivisionRegularSupported (FiniteCompletion F p₂) Δ₂ (f'₂ : Δ₂ˣ → ℂ) →
        AreMatching m₁ m₁' (floc p₁ : GeneralLinear n (FiniteCompletion F p₁) → ℂ)
          (f'₁ : Δ₁ˣ → ℂ) →
        AreMatching m₂ m₂' (floc p₂ : GeneralLinear n (FiniteCompletion F p₂) → ℂ)
          (f'₂ : Δ₂ˣ → ℂ) →
      ∀ (φ' : ∀ p : Langlands.Global.FinitePlace F, PlaceGroupPoints F D (.inr p) → ℂ),
        (∀ x : PlaceGroupPoints F D (.inr p₁), φ' p₁ x =
          f'₁ (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₁ x))) →
        (∀ x : PlaceGroupPoints F D (.inr p₂), φ' p₂ x =
          f'₂ (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₂ x))) →
        (∀ p ∈ S, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
          φ' p x = floc p (Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
            (finiteAlgebraPlaceUnitEquiv F A p x))) →
      ∀ (f : AdelicGroupPoints F G → ℂ) (f' : AdelicGroupPoints F D → ℂ),
        IsAdelicInfiniteFactorization F G S
          (fun x => fInf.1.1 (GeneralLinearGroupPoints.infiniteEquiv F n x))
          (fun p x => floc p (localGLEquiv F n (.inr p) x))
          (fun p => glIntegralSubgroup F n p) f →
        IsAdelicInfiniteFactorization F D S
          (fun x => fInf.1.1 (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
            (finiteAlgebraInfiniteUnitEquiv F A x)))
          φ' (fun p => C.levels (.inr p)) f' →
        IsAdelicTestFunction F G f ∧ IsAdelicTestFunction F D f' ∧
        ∃ (hf' : Integrable f' (Measure.haar : Measure (AdelicGroupPoints F D)))
          (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))),
          IsTraceClass (canonicalIntegratedAction F D hD f' hf') ∧
          IsTraceClass (canonicalIntegratedAction F G hG f hf) ∧
          (operatorTrace (canonicalIntegratedAction F D hD f' hf') =
            (c : ℂ) * operatorTrace (canonicalIntegratedAction F G hG f hf)) ∧
          ∀ x, canonicalIntegratedAction F G hG f hf x ∈
            canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG := by
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      classical
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h
        · exfalso
          have hpos : 0 < Module.finrank F A := Module.finrank_pos
          rw [hdim, h0] at hpos
          exact absurd hpos (by norm_num)
        · exact h
      have hdiv : ∀ a : A, a ≠ 0 → IsUnit a := fun a ha => IsUnit.mk0 a ha
      have hcpt : CompactSpace (LeftQuotient (rationalNormOneSubgroup F D)) :=
        (Langlands.Global.divisionAlgebraUnitsCompactQuotient F A hdiv hD).1
      have hScale := exists_productOrbitalScale C hn hD hG hdiv hne hcpt t₁ t₂ m₁ m₁' m₂ m₂'
      obtain ⟨k, hk0, -, hk⟩ := hScale
      with_reducible
        refine ⟨(k : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk0)), ?_⟩
      intro S hS fInf floc f'₁ f'₂ hvan hell hreg hm₁ hm₂ φ' hφ₁ hφ₂ hφ f f' hf hf'
      have hp₁ : p₁ ∈ S := hS C.left_mem
      have hp₂ : p₂ ∈ S := hS C.right_mem
      have hfT : f = fun g => adelicTestTensor F n fInf (finiteTest F n S floc)
          (GeneralLinearGroupPoints.adelicHomeomorph F n g) :=
        eq_adelicTestTensor_of_factorization F n S fInf floc f hf
      have hDtest : IsAdelicTestFunction F D f' :=
        hReg F A n C.infinite C.levels C.integral C.eventually_mem C.open_compact S fInf φ'
          (chartedFactors_locallyConstant C t₁ t₂ S floc f'₁ f'₂ φ' hφ₁ hφ₂ hφ) f' hf'
      have hcC : (((k : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hk0)
      subst hfT
      have hcompare := simpleTraceComparison_singleTensor hT hdim hD hG fInf
        (finiteTest F n S floc) p₁ p₂
        (fun p q hpq hp hq => finiteTest_twoBlock_vanishing F n S floc p₁ hp₁ hvan p q hpq hp hq)
        (fun g hg => isRegularElliptic_of_mem_tsupport_productTest F n S fInf floc p₂ hp₂ hell g hg)
        (fun x => ((k : ℝ) : ℂ) * f' x) (isAdelicTestFunction_const_mul F D hDtest _)
      have hInseparable := canonicalNormOneAverage_eq_zero_of_inseparable p₂ t₂ hD S hp₂ _ φ' _ f' hf'
        (f'₂ : Δ₂ˣ → ℂ) hφ₂ hreg
      have hAvgScaled := canonicalNormOneAverage_const_mul D hD ((k : ℝ) : ℂ) f'
      have hMatching := hk S hS (fun x => fInf.1.1 x)
        (fun p => (floc p : GeneralLinear n (FiniteCompletion F p) → ℂ))
        (f'₁ : Δ₁ˣ → ℂ) (f'₂ : Δ₂ˣ → ℂ) hm₁ hm₂ φ' hφ₁ hφ₂ hφ _ f' hf hf'
      dsimp only at hMatching
      obtain ⟨hf'c, hfs, htc', htc, htr⟩ := hcompare
        (by
          intro r' hr x
          with_reducible
            exact (congrFun hAvgScaled (x⁻¹ * rationalNormOne F D r' * x)).trans
              ((congrArg (((k : ℝ) : ℂ) * ·) (hInseparable r' hr x)).trans (mul_zero _)))
        (by
          intro r r' hcorr μC hRightC hFinC hPosC μD hRightD hFinD hPosD
            νC νR νD νRD hνC hνR hνD hνRD hmass
          with_reducible
            exact @hMatching r r' hcorr μC hRightC hFinC hPosC μD hRightD hFinD hPosD
              νC νR νD νRD hνC hνR hνD hνRD hmass)
        (by
          intro r hre hno μC hRightC hFinC hPosC νC hν
          have hVanishing := canonicalOrbitalIntegral_eq_zero_of_no_division_parameter hG S _
            (fun p => (floc p : GeneralLinear n (FiniteCompletion F p) → ℂ)) _ hf r hdim hre hno
            hp₁ hp₂ t₁ t₂ C.finite C.infinite m₁ m₂ hm₁.1 hm₂.1
          with_reducible
            exact @hVanishing μC hRightC hFinC hPosC νC hν)
      have hf'int : Integrable f' (Measure.haar : Measure (AdelicGroupPoints F D)) :=
        (hf'c.const_mul (((k : ℝ) : ℂ))⁻¹).congr (Filter.Eventually.of_forall fun x => by
          change (((k : ℝ) : ℂ))⁻¹ * (((k : ℝ) : ℂ) * f' x) = f' x
          rw [← mul_assoc, inv_mul_cancel₀ hcC, one_mul])
      have hActionScaled := canonicalIntegratedAction_const_mul F D hD ((k : ℝ) : ℂ) f' hf'int hf'c
      have hR' := ((congrArg ((((k : ℝ) : ℂ))⁻¹ • ·) hActionScaled).trans
        (inv_smul_smul₀ hcC _)).symm
      have hSupport := canonicalIntegratedAction_mem_cuspidal_productTest F n S fInf floc
        hPD hG p₁ hp₁ hvan hfs
      with_reducible
        refine ⟨isAdelicTestFunction_adelicTestTensor F n fInf (finiteTest F n S floc), hDtest,
          hf'int, hfs, (congrArg IsTraceClass hR').mpr (isTraceClass_smul _ _ htc'), htc, ?_,
          hSupport⟩
      have hTrace := (congrArg operatorTrace hR').trans ((operatorTrace_smul _ _ htc').trans
        (congrArg ((((k : ℝ) : ℂ))⁻¹ * ·) htr))
      simpa only [Complex.ofReal_inv] using hTrace

/-- The trace comparison for restricted products with a cuspidal factor follows from the simple
trace comparison for tensors and the regularity of restricted product tests. -/
theorem divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites
    (hT : DivisionAlgebraCuspidalSimpleTraceComparisonStatement)
    (hReg : DivisionAlgebraRestrictedTestRegularityStatement) :
    DivisionAlgebraCuspidalRangeProductTraceComparisonStatement := by
  intro E _ _ A _ _ _ _ n hdim hPD hD hG p₁ p₂ hne Δ₁ _ _ _ _ _ _ t₁ Δ₂ _ _ _ _ _ _ t₂
    μ₁ _ μ'₁ _ μ₂ _ μ'₂ _ hs hsInf
  have : IsTopologicalRing Δ₁ := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₁) Δ₁
  have : IsTopologicalRing Δ₂ := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₂) Δ₂
  let : DivisionRing A := divisionRing_of_divisionChart t₁
  have : IsSimpleRing A := inferInstance
  obtain ⟨C⟩ := nonempty_divisionAlgebraAwayCharts A n p₁ p₂ hs hsInf
  obtain ⟨c, hc, h⟩ := cuspidalRangeProductTraceComparison_of_charts hT hReg hdim hPD hD hG hne
    t₁ t₂ μ₁ μ'₁ μ₂ μ'₂ C
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible
        exact ⟨C.exceptional, C.finite, C.infinite, C.levels, c, C.left_mem, C.right_mem, hc,
          C.integral, C.eventually_mem, C.open_compact,
          fun p h₁ h₂ hp => C.level_eq p h₁ h₂ hp, h⟩

end Langlands.TraceFormula
