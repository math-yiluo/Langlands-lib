import Langlands.Stabilization.TwistedElliptic.TamagawaMomentReductionStatement
import Langlands.Stabilization.TwistedElliptic.TamagawaMomentPlaces
import Langlands.Stabilization.TwistedElliptic.TamagawaMomentModel
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof

/-! # Producing Laurent moments at infinitely many places from local character theory -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Hecke Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic

open TraceDensity

universe u

local instance momentCompletionValuativeRel (F : Type u) [Field F] [NumberField F]
    (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

set_option maxHeartbeats 1200000 in
/-- The local finite type and unboundedness properties imply the auxiliary
spherical moment assertion over number fields. -/
theorem auxiliarySphericalMoments_of_character_theory :
    AuxiliarySphericalMomentsReductionStatement.{u} := by
  classical
  intro hft hu F _ _ G _ hG hns
  have hr := hG.isSemisimple.isConnectedReductive
  have : IsAffineHom G.X.hom := hr.isAffineHom
  have : Smooth G.X.hom := hr.smooth
  have hn := nontrivial_of_not_quasiSplit hr hns
  obtain ⟨S, M⟩ := IntegralIwasawaFamily.goodModelData F G hr G (𝟙 G) hr.isParabolicSubgroup_id
  rw [frequently_cofinite_iff_infinite]
  intro hf
  obtain ⟨v, hv, hs⟩ := exists_moment_place hr (S ∪ hf.toFinset)
  have hvs : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
  apply hv
  refine Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)
  have : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  let Gv := (GroupScheme.baseChange (Spec.algebraMap F (FiniteCompletion F v))).obj G
  have hGv : IsSimplyConnected Gv := isSimplyConnectedFieldExtension F (FiniteCompletion F v) G hG
  have hnv : HasNontrivialPoints Gv :=
    (hasNontrivialPoints_baseChange_iff G (Spec.algebraMap F (FiniteCompletion F v))).mpr hn
  let w : {v : FinitePlace F // v ∉ S} := ⟨v, hvs⟩
  let Mv := IntegralModelCompletions.canonicalModel F S w M.ambient
  have hsp := (IntegralModelCompletions.canonicalModelData_specialFibre F S w M).1
  have hloc := moments_of_model hft hu (FiniteCompletion F v) Gv hGv hs hnv Mv hsp
  have : IsAffineHom Gv.X.hom := hGv.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffine Gv.X.left := isAffine_of_isAffineHom Gv.X.hom
  have : Smooth Gv.X.hom := hGv.isSemisimple.isConnectedReductive.smooth
  let : TopologicalSpace (rationalPoints Gv) := rationalPointTopology (FiniteCompletion F v) Gv.X
  have : IsTopologicalGroup (rationalPoints Gv) :=
    rationalPoint_isTopologicalGroup (FiniteCompletion F v) Gv
  let : MeasurableSpace (rationalPoints Gv) := borel (rationalPoints Gv)
  have : BorelSpace (rationalPoints Gv) := ⟨rfl⟩
  let d : rationalPoints Gv ≃ₜ* PlaceGroupPoints F G (.inr v) :=
    GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F (FiniteCompletion F v) G
  exact HasSphericalMoments.comap d.symm hloc

end Langlands.Stabilization.TwistedElliptic
