import Langlands.TraceFormula.Ordinary.GeneralExpansion
import Langlands.TraceFormula.Ordinary.SelfInduction

/-! # Diagonal section traces on central test lifts -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel CentralDatum.invariant

universe v w u r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {N : S.Levi}

namespace OutsideData

private theorem lift_eq {A A' : CentralDatum F (B.group N).G} {U : A.Level} {V : A'.Level}
    {f : U.space} {g : V.space} (ha : A = A') (hu : HEq U V) (hf : HEq f g) :
    (U.lift f).val = (V.lift g).val := by
  subst A'
  cases eq_of_heq hu
  rw [eq_of_heq hf]

theorem componentTest_lift (C : GlobalLabels.{w} P t) (N : S.Levi) (f : L.Tests N) :
    ((C.level N).lift (componentTest C N f)).val = ((L.atLevi N).lift f).val :=
  lift_eq (B := B) (N := N) (C.central N) (C.same N) (componentTest_heq C N f)

end OutsideData

namespace SectionFamily

/-- Point norm on the selected models induced from the whole group. -/
def NormalizedDiagonal (A : SectionFamily.{v,w} C N) : Prop :=
  ∀ (σ : C.Spherical N) η, (A.selected N (le_refl N) σ.val η).NormalizedAtOne

open scoped CategoryTheory.MonObj in
private theorem self_map (B : LeviInputs S) (N : S.Levi) (g : normOneSubgroup F (B.group N).G) :
    mapNormOne F _ _ (B.between (le_refl N)) g = g := by
  rw [between_self]
  apply Subtype.ext
  simp only [mapNormOne_val, map_apply, GroupScheme.affinePointsTarget_apply, Grp.id_hom_hom,
    Category.comp_id]

variable {A : SectionFamily.{v,w} C N} {U : A.ChamberFactorization D}
  {W : L.SpectralOperators.{0,r}} {σ : C.Spherical N} {η : L.RelativeTwists (le_refl N)}

open OutsideData

/-- The unweighted diagonal trace agrees with the global character on the lift. -/
theorem ChamberFactorization.DiagonalModel.character
    (I : U.DiagonalModel W (le_refl N) σ η) (hm : LevelMeasures W C N)
    (hn : A.NormalizedDiagonal) (f : L.Tests N) :
    σ.val.val.character (C.component N).dg ((C.level N).lift (componentTest C N f)).val =
      W.ordinary N (P.branch (le_refl N) (C.inside N σ) η) f := by
  let π := P.branch (le_refl N) (C.inside N σ) η
  let R := A.selected N (le_refl N) σ.val η
  have hne : ∃ x : R.E, x ≠ 0 := by
    refine ⟨I.fixed.embed π.val.model.P.point, norm_ne_zero_iff.mp ?_⟩
    exact ne_of_eq_of_ne ((I.fixed.embed.norm_map π.val.model.P.point).trans
      π.val.model.P.norm_point) one_ne_zero
  have hh := R.character (C.component N).dg ((L.atLevi N).lift f).val (self_map B N) (hn σ η) hne
    (A.traceClass N (le_refl N) _ η ((L.atLevi N).lift f))
  have hc := I.fixed.compresses f (ContinuousLinearMap.id ℂ _) 1
    (fun x y => I.fixed.embed.inner_map_map x y)
    (fun x y => by rw [one_mul, I.action hm])
  have ht := hc.trace
  rw [one_mul] at ht
  rw [componentTest_lift, hh.2]
  exact ht.symm

end SectionFamily

namespace OutsideData

open SectionFamily

variable {H : D.HeightPairing} {J : D.LocalSpectrum.{w,v} H} {Q : B.Spectra.{u}}
  (T : J.SectionFormula Q) (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))

/-- No exceptional set remains on the diagonal axis of mass one. -/
theorem LocalSpectrum.SectionFormula.character (hm : LevelMeasures (J.operators b) C N)
    (hn : (T.sections N).NormalizedDiagonal) (f : L.Tests N) (σ : C.Spherical N) :
    σ.val.val.character (C.component N).dg ((C.level N).lift (componentTest C N f)).val =
      (J.operators b).ordinary N (C.inside N σ).val f := by
  have h := ((T.estimates N f).realization.diagonal b (le_refl N) σ).and
    (P.regular (le_refl N) (C.inside N σ))
  have : NeZero (P.axis (le_refl N)) := by
    refine ⟨fun he => ?_⟩
    have hnz := P.normalized N
    rw [he] at hnz
    exact zero_ne_one hnz
  obtain ⟨η, ⟨I⟩, he⟩ := h.exists
  rw [P.diagonal, Multiset.singleton_inj] at he
  rw [he]
  exact I.character hm hn f

namespace InductionParameters

variable {V : S.Levi → Type} [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
  [∀ N, MeasurableSpace (V N)] [∀ N, FiniteDimensional ℝ (V N)] [∀ N, BorelSpace (V N)]
  [∀ N, MeasurableEq (L.Rep N)] {A : D.InductionParameters V} (ha : A.Separated)
  (R : J.RelativeTraces) (hm : ∀ N, LevelMeasures (J.operators b) C N)

include ha T hm in
/-- Separation of the discrete distribution using the point norm on sections. -/
theorem Separated.split_normalized (hn : (T.sections S.ambient).NormalizedDiagonal)
    (g : L.Tests S.ambient)
    (hg : (C.component S.ambient).Estimated t
      ((C.level S.ambient).lift (componentTest C S.ambient g))) :
    invariantAt (R.characters b).transforms Q t g =
      (C.component S.ambient).discreteAt t (C.level S.ambient) (componentTest C S.ambient g) +
      (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        IntertwiningComparison.pairIntegral (A.domain.outside D) (R.characters b) g M S.ambient) +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∫ π, A.coefficient M π * invariantCharacter (R.characters b) M π g ∂P.spectralMeasure M :=
  ha.split T R b hm g hg (T.character b (hm S.ambient) hn g)

end InductionParameters

end OutsideData
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
