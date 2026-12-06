import Langlands.TraceFormula.CyclicInductionAuxiliaryGlobalTest
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationReduction

/-! # A cuspidal summand detected at the prescribed places -/

noncomputable section

set_option autoImplicit false

universe u uQ

namespace Langlands.TraceFormula

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj PlaceCompletion

private local instance (L : Type u) [Field L] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of L)

private local instance (L : Type u) [Field L] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of L)

private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (AutomorphicForms L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions L n) := Submodule.addCommGroup _
private local instance {L : Type u} [Field L] [NumberField L] {n : ℕ}
    {w : FinitePlace L} (A : LocalRealization L n w) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) (w : FinitePlace L) :
    MeasurableSpace (FiniteLocalGL L n w) := borel _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) (w : FinitePlace L) :
    BorelSpace (FiniteLocalGL L n w) := ⟨rfl⟩

variable (L : Type u) [Field L] [NumberField L] (r : ℕ)

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of L)

open GlobalizationTensor in
private theorem fullTest_eq_onePlace
    (S : Finset (FinitePlace L)) (f : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
    (a : ArchimedeanGL.SmoothCompactKernel L (r + 1)) (w : FinitePlace L) (hw : w ∈ S) :
    fullTest L (r + 1) S f a = fun g =>
      f w (localMatrixHomeomorph L (r + 1) w (atPlace L G (.inr w) g)) *
        fullTestExterior L (r + 1) S f a w w w g := by
  classical
  funext x
  let x' := GeneralLinearGroupPoints.adelicHomeomorph L (r + 1) x
  have hprod : (∏ v : S, f v (finiteComponent L (r + 1) v x')) =
      f w (finiteComponent L (r + 1) w x') *
        ∏ v ∈ S.erase w, f v (finiteComponent L (r + 1) v x') := by
    rw [Finset.prod_coe_sort S (fun v => f v (finiteComponent L (r + 1) v x'))]
    exact (Finset.mul_prod_erase S (fun v => f v (finiteComponent L (r + 1) v x')) hw).symm
  unfold fullTest fullTestExterior
  rw [adelicTestTensor_finiteTest, hprod]
  rw [show localMatrixHomeomorph L (r + 1) w (atPlace L G (.inr w) x) =
    finiteComponent L (r + 1) w x' from (finiteComponent_adelicHomeomorph L (r + 1) w x).symm]
  simp only [Finset.erase_idem]
  ring

/-- A nonzero cuspidal trace detects one cuspidal presentation at every prescribed finite
factor. Each local distribution is nonzero for a Haar measure at its place. -/
def CyclicInductionAuxiliaryGlobalSummandStatement : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] [CompactSpace (AdeleQuotient L)]
    (r : ℕ) (S : Finset (FinitePlace L))
    (f : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
    (a : ArchimedeanGL.SmoothCompactKernel L (r + 1)),
    HasNonzeroCuspidalGlobalTestTrace L r S f a →
    ∃ (R : CuspidalOperatorRealization L r) (D : CuspidalSpectralPresentation.{u, uQ} R)
      (hD : ∀ w, (D.localComponent w).IsIrreducible ∧ (D.localComponent w).IsAdmissible),
      HasUnitaryCentralCharacter R ∧
      ∀ w ∈ S,
        letI : ValuativeRel (w.adicCompletion L) := (CompletionPadic.topologicalData w).valuativeRel
        haveI : IsNonarchimedeanLocalField (w.adicCompletion L) :=
          (CompletionPadic.topologicalData w).localField
        haveI := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion L) (r + 1)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion L) (r + 1)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion L) (r + 1)
        ∃ (μw : Measure (FiniteLocalGL L (r + 1) w)) (_ : μw.IsHaarMeasure),
          Character.distribution μw (D.localComponent w).representation (hD w).2 (f w) ≠ 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Compress to a single irreducible summand and factor out one local test at a time. -/
theorem cyclicInductionAuxiliaryGlobalSummand : CyclicInductionAuxiliaryGlobalSummandStatement.{u, uQ} := by
  classical
  intro L _ _ _ r S f a htest
  let T := Gm (Spec (CommRingCat.of L))
  let i : T.toGrp ⟶ G := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)
  have hG := GroupScheme.isConnectedReductive_generalLinear L (Fin (r + 1))
  let : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) L
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant :=
    normOneHaarRightInvariant L G hG.smooth hG.connectedSpace
  let e := splitTorus.gmIso (Spec (CommRingCat.of L))
  have hc : IsCentral i := hs.isCentralSplitTorus.2
  obtain ⟨hint, hTC, hcusp, htrace⟩ := htest
  obtain ⟨P, ⟨hPne, hPcl, hPinv, hPirr⟩, hPc, hRPtc, hRPne⟩ :=
    exists_irreducibleSummand_compressedTrace_ne_zero L G parabolicDynamic hG T i hi PUnit e hc
      (generalLinearFullAEL2CuspidalCompactness L (r + 1) parabolicDynamic hG T i hi PUnit e hc)
      Measure.haar _ hint hTC hcusp htrace
  let : CompleteSpace P := hPc
  obtain ⟨R, Φ, hΦ, hclosure⟩ := generalLinearCuspidalSummandRealization L r parabolicDynamic T i hi
    PUnit e hc P ⟨hPne, hPcl, hPinv, hPirr⟩
  have hΦP : LinearMap.range Φ ≤ P := hclosure ▸ Submodule.le_topologicalClosure _
  obtain ⟨Bs, hBi, hBa⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence L r R
  obtain ⟨D₀, hD₀⟩ := R.exists_presentation_of_finiteSlice Bs hBi hBa
  obtain ⟨D, hD⟩ := D₀.exists_small.{u, u, uQ} hD₀
  have hR := GlobalizationIdentification.hasUnitaryCentralCharacter_of_formClass L r parabolicDynamic
    T i hi PUnit e hc R Φ hΦ
  refine ⟨R, D, hD, hR, ?_⟩
  intro w hw
  let : ValuativeRel (w.adicCompletion L) := (CompletionPadic.topologicalData w).valuativeRel
  let : IsNonarchimedeanLocalField (w.adicCompletion L) := (CompletionPadic.topologicalData w).localField
  let : T2Space (FiniteLocalGL L (r + 1) w) := LocalFieldTopology.generalLinear_t2Space _ _
  let : LocallyCompactSpace (FiniteLocalGL L (r + 1) w) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace _ _
  let : TotallyDisconnectedSpace (FiniteLocalGL L (r + 1) w) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
  let fw := GlobalizationTensor.fullTestExterior L (r + 1) S f a w w w
  have hfw (g : AdelicGroupPoints L G) (x : PlaceGroupPoints L G (.inr w)) :
      fw (g * ofPlace L G (.inr w) x) = fw g := by
    rw [← GlobalizationTensor.finitePlacePointInclusion_eq_ofPlace L (r + 1) w x]
    exact GlobalizationTensor.fullTestExterior_mul_finitePlacePointInclusion L (r + 1) S f a
      w w w w hw (Or.inl rfl) g x
  let test (g : AdelicGroupPoints L G) :=
    f w (localMatrixHomeomorph L (r + 1) w (atPlace L G (.inr w) g)) * fw g
  have heq : test = GlobalizationTensor.fullTest L (r + 1) S f a := (fullTest_eq_onePlace L r S f a w hw).symm
  have htransfer : ∀ (test' : AdelicGroupPoints L G → ℂ)
      (_ : test' = GlobalizationTensor.fullTest L (r + 1) S f a)
      (hint' : Integrable test' (Measure.haar : Measure (AdelicGroupPoints L G))),
      let A : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
        fullAEL2CuspidalIntegratedAction L G parabolicDynamic hG T i hi PUnit e hc Measure.haar test' hint' ∘L
          P.subtypeL
      IsTraceClass (E := P) A ∧ operatorTrace (E := P) A ≠ 0 := by
    rintro test' rfl hint'
    exact ⟨hRPtc, hRPne⟩
  have hint' : Integrable test (Measure.haar : Measure (AdelicGroupPoints L G)) := heq.symm ▸ hint
  obtain ⟨htc, hne⟩ := htransfer test heq hint'
  exact GlobalizationIdentification.exists_distribution_ne_zero_of_compressedTrace
    L r parabolicDynamic T i hi PUnit e hc P hPinv hPirr R Φ hΦ hΦP D w (hD w).1 (hD w).2
      (f w) fw hfw hint' htc hne

end Langlands.TraceFormula
