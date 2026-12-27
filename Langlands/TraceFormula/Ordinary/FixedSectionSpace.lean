import Langlands.TraceFormula.Ordinary.IntegratedSections
import Langlands.TraceFormula.Ordinary.HeightProduct
import Langlands.TraceFormula.Ordinary.SectionAction
import Mathlib.RepresentationTheory.Invariants

/-! # The canonical Hilbert space of outside fixed sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3100000

open MeasureTheory Langlands.Global Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open scoped Classical InnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

universe u v w r

namespace WeightedOperators

variable {V : Type u} [AddCommGroup V] [Module ℂ V] (T : WeightedOperators.{v} V)
  {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (i : E →ₗᵢ[ℂ] T.space) (R : T.space →L[ℂ] T.space) (c : ℂ)

/-- Compress the weight and the action to an isometric subspace and scale the action. -/
def corner : WeightedOperators.{r} V where
  space := E
  weight := i.toContinuousLinearMap.adjoint ∘L R ∘L i.toContinuousLinearMap
  action := {
    toFun := fun f => c • (i.toContinuousLinearMap.adjoint ∘L T.action f ∘L i.toContinuousLinearMap)
    map_add' := by
      intro f g
      rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add]
    map_smul' := by
      intro a f
      rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        RingHom.id_apply, smul_comm] }
  traceClass f := isTraceClass_smul c _ (isTraceClass_sandwich _ i.toContinuousLinearMap.adjoint
    i.toContinuousLinearMap (T.traceClass f))

end WeightedOperators

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N : S.Levi} (A : SectionFamily.{v,w} C N)
  (M : S.Levi) (h : M ≤ N) (σ : (C.component M).support t) (ω : L.RelativeTwists h)

local notation "T" => A.system.atLevel M h σ ω
local notation "J" => A.selected M h σ ω

/-- The actual outside level invariants in the selected inducing sections. -/
def fixedSpace : Submodule ℂ (J).E :=
  Representation.invariants ((J).ρ.comp (L.atLevi N).outsideInclusion)

theorem mem_fixedSpace (y : (J).E) : y ∈ A.fixedSpace M h σ ω ↔
    ∀ k, (J).ρ ((L.atLevi N).outsideInclusion k) y = y := Iff.rfl

theorem closed_fixedSpace : IsClosed (A.fixedSpace M h σ ω : Set (J).E) := by
  have he : (A.fixedSpace M h σ ω : Set (J).E) =
      ⋂ k, {y | (J).ρ ((L.atLevi N).outsideInclusion k) y = y} :=
    Set.ext fun y => by rw [Set.mem_iInter]; rfl
  rw [he]
  exact isClosed_iInter fun k => isClosed_eq ((J).isometry
    ((L.atLevi N).outsideInclusion k)).continuous continuous_id

instance complete_fixedSpace : CompleteSpace (A.fixedSpace M h σ ω) :=
  (A.closed_fixedSpace M h σ ω).completeSpace_coe

variable (R : (A.selected M h σ ω).E →L[ℂ] (A.selected M h σ ω).E) (c : ℂ)

/-- Weighted action in the outside fixed Hilbert space. -/
def fixedOp : WeightedOperators.{v} (L.Tests N) :=
  (T).corner (A.fixedSpace M h σ ω).subtypeₗᵢ R c

/-- The tautological fixed model with the inclusion of the invariants. -/
def fixedModel : A.FixedModel M h σ ω (A.fixedOp M h σ ω R c) where
  embed := (A.fixedSpace M h σ ω).subtypeₗᵢ
  range y := by
    change _ ↔ y ∈ A.fixedSpace M h σ ω
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property, fun hy => ⟨⟨y,hy⟩,rfl⟩⟩

local notation "U" => A.fixedOp M h σ ω R c
local notation "I" => A.fixedModel M h σ ω R c

theorem compresses_fixedOp (f : L.Tests N) : (T).Compresses f R (U) c :=
  ⟨(I).embed.toContinuousLinearMap, (I).embed.toContinuousLinearMap.adjoint,
    (T).compressed (U) (I).embed f, (T).compressed_traceClass _ _ f, (I).factor f, rfl, rfl⟩

theorem fixedOp_trace (f : L.Tests N) : (U).trace f = c * (T).pairing f R :=
  (A.compresses_fixedOp M h σ ω R c f).trace

variable {W : L.SpectralOperators.{0,r}} {D : OutsideData C} {H : D.HeightPairing}
  (X : D.FullAxes H W) (b : ContDiffBump (0 : X.Height N)) (f : L.Tests N)

theorem fixedOp_trace_integrable : Integrable
    (fun τ => (A.fixedOp M h σ ω R (X.cutoff N b τ)).trace f) (W.dξ N) := by
  simp_rw [fixedOp_trace]
  exact (X.cutoff_integrable N b).mul_const _

theorem integral_fixedOp_trace :
    (∫ τ, (A.fixedOp M h σ ω R (X.cutoff N b τ)).trace f ∂W.dξ N) = (T).pairing f R := by
  simp_rw [fixedOp_trace]
  rw [integral_mul_const, X.integral_cutoff, one_mul]

variable (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))
  {W₀ : L.SpectralOperators.{0,v}} (hm : LevelMeasures W₀ C N)

include hm in
theorem fixedOp_action : (U).action f =
    c • ((I).localAction hd).integrated ((I).localAction_norm hd) (W₀.measures N) f := by
  exact congrArg (fun a => c • a) ((I).integrated_eq_compressed hd hm f).symm

end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
