import Langlands.TraceFormula.BaseChangeSmoothingGlobalization
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.TraceFormula.WeilCuspidalIntegratedTestTransport
import Langlands.TraceFormula.GeneralLinearCuspFormLocalVanishingProof
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.TraceFormula.WeilRadicalIntegralVanishing

/-! # Radical vanishing and Hilbert–Schmidt estimates for base-change tensors -/

noncomputable section

universe u

open MeasureTheory AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicWeilRestriction
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.ArchimedeanGL Langlands.HarmonicAnalysis
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000

private local instance tensorTraceInputsAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance tensorTraceInputsSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

section OrdinaryVanishing

variable (F : Type u) [Field F] [NumberField F] (n : ℕ) (s : Finset (FinitePlace F))
  (b : C_c(InfiniteAdelicGL F n, ℂ)) (f : ∀ p : s, SchwartzBruhat (FiniteLocalGL F n p))
  (v : s)

/-- The adelic tensor sliced at a finite cusp-form factor has vanishing local
constant terms through any two-sided adelic translation. -/
theorem hasVanishingConstantTerms_globalizationTensor
    (hf : HasVanishingConstantTerms (f v : FiniteLocalGL F n v → ℂ)) (x y : AdelicGL F n) :
    HasVanishingConstantTerms
      (fun g => test F n s b f (x * includeFinite F n v g * y)) := by
  have h (g : FiniteLocalGL F n v) :
      test F n s b f (x * includeFinite F n v g * y) =
        complement F n s b f v (x * y) * f v (finiteComponent F n v x * g * finiteComponent F n v y) := by
    rw [test_eq_complement_mul F n s b f v, complement_insert F n s b f v,
      map_mul, map_mul, finiteComponent_includeFinite]
  simp_rw [h]
  have hTranslate := ((hf.comp_mul_right (finiteComponent F n v y)).comp_mul_left
    (finiteComponent F n v x)).const_mul (complement F n s b f v (x * y))
  exact hTranslate

/-- One finite cusp-form factor of an adelic tensor gives the vanishing radical
integrals for the ordinary simple trace formula. -/
def GlobalizationTensorRadicalVanishingStatement : Prop :=
  HasVanishingConstantTerms (f v : FiniteLocalGL F n v → ℂ) →
  ∀ (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive (cyclicBaseGroup F n))
    (P : ProperRationalParabolic (cyclicBaseGroup F n))
    (x y : AdelicGroupPoints F (cyclicBaseGroup F n)),
    ∫ z, test F n s b f (GeneralLinearGroupPoints.adelicHomeomorph F n (x *
        (z : AdelicGroupPoints F (cyclicBaseGroup F n)) * y))
      ∂properParabolicHaarMeasure F (cyclicBaseGroup F n) hPD hG P = 0

theorem globalizationTensorRadicalVanishing :
    GlobalizationTensorRadicalVanishingStatement F n s b f v := by
  intro hf hPD hG P x y
  have hv := generalLinearCuspFormLocalVanishing F n v.1 (test F n s b f)
    (hasVanishingConstantTerms_globalizationTensor F n s b f v hf)
  exact generalLinearRadicalIntegralVanishing F n hPD hG v.1 (test F n s b f)
    (test F n s b f).continuous (test F n s b f).hasCompactSupport hv P x y

end OrdinaryVanishing

section Weil

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

local notation "n" => (r + 1)
local notation "W" => cyclicWeilGroup K L n
local notation "G" => cyclicBaseGroup L n
local notation "w" => weilIso K L r
local notation "eE" => cyclicWeilAdelicHomeomorph K L r
local notation "eG" => GeneralLinearGroupPoints.adelicHomeomorph L n

/-- One finite cusp-form factor on the upper field gives vanishing radical
integrals on the adelic Weil group. -/
def WeilGlobalizationTensorRadicalVanishingStatement : Prop :=
  ∀ (s : Finset (FinitePlace L)) (b : C_c(InfiniteAdelicGL L n, ℂ))
    (f : ∀ p : s, SchwartzBruhat (FiniteLocalGL L n p)) (v : s),
    HasVanishingConstantTerms (f v : FiniteLocalGL L n v → ℂ) →
    ∀ (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)
      (P : ProperRationalParabolic W) (x y : AdelicGroupPoints K W),
      ∫ z, test L n s b f (eE (x * (z : AdelicGroupPoints K W) * y))
        ∂properParabolicHaarMeasure K W hPD hW P = 0

theorem weilGlobalizationTensorRadicalVanishing :
    WeilGlobalizationTensorRadicalVanishingStatement K L r := by
  intro s b f v hf hPD hW P x y
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := hW.smooth
    infer_instance
  let hG := isConnectedReductive_generalLinear L (Fin n)
  let g : AdelicGroupPoints L G → ℂ := fun z => test L n s b f (eG z)
  have hg := globalizationTensorRadicalVanishing L n s b f v hf hPD hG
  have hvan := weilRadicalIntegralVanishing K L G W w hPD hW hG g hg P x y
  exact hvan

/-- Pullbacks of smooth compact adelic tensors from the upper field give
Hilbert–Schmidt operators on the full cuspidal space for the Weil group. -/
def WeilGeneralLinearTensorHilbertSchmidtStatement : Prop :=
  ∀ (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant]
    (a : SmoothCompactKernel L n) (b : CompactFiniteGLTest L n),
    let f := pullbackCompactAdelicTensor L n (eE).toHomeomorph a b
    ∀ h : Integrable f (Measure.haar : Measure (AdelicGroupPoints K W)),
      IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K W hPD hW T i hi I e hc Measure.haar f h)

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem weilGeneralLinearTensorHilbertSchmidt : WeilGeneralLinearTensorHilbertSchmidtStatement K L r := by
  intro hPD hW T i hi _ I _ e hc _ a b f hf
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := hW.smooth
    infer_instance
  let hG := isConnectedReductive_generalLinear L (Fin n)
  let Z := Gm (Spec (CommRingCat.of L))
  let z := GroupScheme.GeneralLinear.scalarTorus (Fin n) (CommRingCat.of L)
  let hj := scalarCharacter_injective L r
  let hcz := scalar_isCentral L r
  let ez := splitTorus.gmIso (Spec (CommRingCat.of L))
  let : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex L r
  let : (Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant :=
    normOneHaar_rightInvariant K L w
  let hw := map_positiveImage K L r T i hi I e hc
  let A := ambientEquiv K L w
  let mK : Measure (AdelicGroupPoints K W) := Measure.haar
  let mL : Measure (AdelicGroupPoints L G) := Measure.haar
  let : (mK.map A).IsHaarMeasure := A.isHaarMeasure_map mK
  let : (mK.map A).Regular := Measure.Regular.map A.toHomeomorph
  let c := Measure.haarScalarFactor (mK.map A) mL
  have hmap : mK.map A = (c : ℝ≥0∞) • mL := Measure.isMulLeftInvariant_eq_smul_of_regular _ _
  let g := pullbackCompactAdelicTensor L n (eG).toHomeomorph a b
  have hg : Integrable g mL := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hL := generalLinearTensorCuspidalHilbertSchmidt_of_pos L n (Nat.succ_pos r) hPD hG
    Z z hj PUnit ez hcz a b hg
  have hK := weilCuspidalIntegratedTestTransport K L G W w T i Z z hw hi I e hc hj PUnit ez hcz
    hPD hW hG mK mL c hmap g hf hg
  exact hK.2 hL

end Weil

end Langlands.TraceFormula
