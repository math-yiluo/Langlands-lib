import Langlands.TraceFormula.Ordinary.FixedAction
import Langlands.TraceFormula.Ordinary.DiagonalSections

/-! # Integrated local actions on the section spaces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2900000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.GroupScheme Langlands.Analysis.OperatorIdeals
open scoped Classical CompactlySupported InnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete

universe v w r

variable {F : Type} [Field F] [NumberField F]

namespace CentralDatum.Level.SectionAction

attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (R : L.SectionAction V) (hu : ∀ x v, ‖R.ρ x v‖ = ‖v‖) (d : L.Measures)

omit [CompleteSpace V] in
private theorem integrable_compact (g : C_c(L.Domain, ℂ)) (v : V) :
    Integrable (fun x => g x • R.ρ x v) d.dg :=
  (g.continuous.smul (R.continuous v)).integrable_of_hasCompactSupport g.hasCompactSupport.smul_right

/-- Integration on the local height domain before central projection. -/
def onCompact : C_c(L.Domain, ℂ) →ₗ[ℂ] (V →L[ℂ] V) where
  toFun g := integratedOperator d.dg hu (fun v => (R.continuous v).aestronglyMeasurable)
    g (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  map_add' f g := by
    ext v : 1
    simp only [add_apply, integratedOperator_apply, CompactlySupportedContinuousMap.add_apply,
      add_smul]
    exact integral_add (R.integrable_compact d f v) (R.integrable_compact d g v)
  map_smul' c f := by
    ext v : 1
    simp only [smul_apply, integratedOperator_apply, CompactlySupportedContinuousMap.smul_apply,
      RingHom.id_apply, smul_assoc, integral_smul]

theorem onCompact_apply (g : C_c(L.Domain, ℂ)) (v : V) :
    R.onCompact hu d g v = ∫ x, g x • R.ρ x v ∂d.dg := by
  simp only [onCompact, LinearMap.coe_mk, AddHom.coe_mk, integratedOperator_apply]

/-- Integrated action of a central-character test via a compact lift. -/
def integrated : L.space →ₗ[ℂ] (V →L[ℂ] V) :=
  letI := d.lc
  (R.onCompact hu d).comp ((CentralLift.compactLift d.dz L.character L.closed_centre
    L.continuous_character).comp (Submodule.inclusion (show L.space ≤
      continuousTestSubmodule L.centre L.character from inf_le_left)))

theorem inner_onCompact (f : L.space) (g : C_c(L.Domain, ℂ))
    (hg : CentralLift.project d.dz L.character g = f.val) (u v : V) :
    letI := d.quot
    ⟪u, R.onCompact hu d g v⟫_ℂ = ∫ q, R.matrix f u v q ∂d.dq := by
  let _ := d.quot
  let y : (⊤ : Submodule ℂ V) := ⟨v, trivial⟩
  have hm := (CentralLift.inner_integrated d.dz L.character d.dg R.continuous ⊤
    L.centre_le (fun z b _ => R.central z b) d.compat g y u).2
  rw [hg] at hm
  rw [R.onCompact_apply]
  refine hm.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
  conv => rhs; rw [← Quotient.out_eq q, matrix_mk]

theorem inner_integrated (f : L.space) (u v : V) :
    letI := d.quot
    ⟪u, R.integrated hu d f v⟫_ℂ = ∫ q, R.matrix f u v q ∂d.dq := by
  let _ := d.lc
  exact R.inner_onCompact hu d f _ (CentralLift.project_compactLift d.dz L.character
    L.closed_centre L.continuous_character ⟨f.val, f.property.1⟩) u v

theorem integrated_eq (f : L.space) {g : C_c(L.Domain, ℂ)}
    (hg : CentralLift.project d.dz L.character g = f.val) :
    R.integrated hu d f = R.onCompact hu d g := by
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  exact (R.inner_integrated hu d f u v).trans (R.inner_onCompact hu d f g hg u v).symm

end CentralDatum.Level.SectionAction

namespace LeviInputs.Level.SectionFamily.FixedModel

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar CentralDatum.invariant

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
  [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}} {t : ℝ}
  {C : GlobalLabels.{w} P t} {N : S.Levi} {A : SectionFamily.{v,w} C N}
  {M : S.Levi} {h : M ≤ N} {σ : (C.component M).support t} {ω : L.RelativeTwists h}
  {U : WeightedOperators.{r} (L.Tests N)} (I : A.FixedModel M h σ ω U)
  (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))
  {W : L.SpectralOperators.{0,r}} (hm : LevelMeasures W C N)

local notation "T" => A.system.atLevel M h σ ω

include hm in
theorem integrated_eq_compressed (f : L.Tests N) :
    (I.localAction hd).integrated (I.localAction_norm hd) (W.measures N) f =
      (T).compressed U I.embed f := by
  obtain ⟨inst, ν, hq, hν⟩ := hm
  let _ := (W.measures N).quot
  have hi := fun k v => (I.range (I.embed v)).mp ⟨v,rfl⟩ k
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  rw [(I.localAction hd).inner_integrated, (T).compressed_inner]
  exact ((I.localizes hd).inner_lift (W.measures N) ν hi hν (C.component N).dg hq
    (A.selected M h σ ω).continuous (A.selected_central M h σ ω) f u v).symm

include hm in
theorem integrated_traceClass (f : L.Tests N) :
    IsTraceClass ((I.localAction hd).integrated (I.localAction_norm hd) (W.measures N) f) := by
  rw [I.integrated_eq_compressed hd hm]
  exact (T).compressed_traceClass _ _ _

end LeviInputs.Level.SectionFamily.FixedModel
end Langlands.TraceFormula.Ordinary
