import Langlands.TraceFormula.Ordinary.FixedSectionSpace
import Langlands.TraceFormula.Ordinary.FullAction
import Langlands.TraceFormula.Ordinary.ProperSections

/-! # Proper branch model on the space of outside fixed sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4000000

open Langlands.GMFamily Filter MeasureTheory Langlands.Global Langlands.QuotientIntegration
open scoped Classical InnerProductSpace Topology CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideRatios ChamberSplitting

namespace ChamberSplitting.Operators

variable {E H V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace H] [CompleteSpace V]
  (R : Finset E) {a : Submodule ℝ E} (U : Submodule ℝ E) (T : Operators a H)
  (i : V →ₗᵢ[ℂ] H)

/-- Choose the same fine chamber as in `inducedFamily` and compress to the subspace. -/
def corner : Operators U V := fun Q Λ =>
  if h : ∃ Q' ∈ parabolics R a, Q ⊆ Q' then
    i.toContinuousLinearMap.adjoint ∘L T h.choose (extendParam U a Λ) ∘L i.toContinuousLinearMap
  else 0

theorem corner_matrix (z y : V) :
    (corner R U T i).matrix z y = inducedFamily R U a (T.matrix (i z) (i y)) := by
  funext Q Λ
  unfold matrix corner Langlands.GMFamily.inducedFamily
  split
  · exact i.toContinuousLinearMap.adjoint_inner_right z _
  · simp

variable {R U T i}

theorem modelsWeight_corner (hR : IsRootSet R) (ha : IsLeviSpace R a) (hU : U ∈ leviSpaces R a)
    (hT : ∀ z y, IsFamily R a (T.matrix z y))
    (hs : ∀ y, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a,
      T Q Λ (i y) ∈ Set.range i) :
    ModelsWeight R U T i (i.toContinuousLinearMap.adjoint ∘L T.induced R U ∘L
      i.toContinuousLinearMap) := by
  refine ⟨corner R U T i, ?_, ?_⟩
  · intro z y
    have he : ⟪z, i.toContinuousLinearMap.adjoint (T.induced R U (i y))⟫_ℂ =
        inducedValue R a (T.matrix (i z) (i y)) U :=
      (i.toContinuousLinearMap.adjoint_inner_right z _).trans (T.inner_induced hR ha hT hU _ _)
    simp only [corner_matrix, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, he]
    exact induced_limit hR ha (hT (i z) (i y)) hU
  · intro y
    have hc : Tendsto (extendParam U a) (𝓝 0) (𝓝 0) := by
      rw [← coe_extendParamL]
      simpa only [map_zero] using (extendParamL U a).continuous.tendsto 0
    filter_upwards [hc.eventually (hs y)] with Λ hΛ
    intro Q hQ
    have h := exists_fine_parabolic_extension ((mem_leviSpaces_iff hR ha U).mp hU).1 hQ
    refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    obtain ⟨v,hv⟩ := hΛ _ h.choose_spec.1
    rw [corner, dite_eq_left h]
    change T _ _ (i y) = i (i.toContinuousLinearMap.adjoint (T _ _ (i y)))
    rw [← hv]
    exact (congrArg i (DFunLike.congr_fun i.adjoint_comp_self v)).symm

end ChamberSplitting.Operators

namespace LeviInputs.Level.SectionFamily.ChamberFactorization

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} (T : A.ChamberFactorization D)
  {W : L.SpectralOperators.{0,v}} {H : D.HeightPairing} (X : D.FullAxes H W)
  (b : ContDiffBump (0 : X.Height N)) {s : X.HeightSection N}
  (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) (ω : L.RelativeTwists (i.trans k))
  (τ : L.Twists N)

local notation "R₀" => T.localWeights M (i.trans k) i k σ ω
local notation "J₀" => T.normalized M (i.trans k) σ ω
local notation "U₀" => A.fixedOp M (i.trans k) σ.val ω (R₀) (X.cutoff N b τ)
local notation "I₀" => A.fixedModel M (i.trans k) σ.val ω (R₀) (X.cutoff N b τ)

variable (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))
  (hm : LevelMeasures W C N) (hs : s.Splits)
  (hr : ∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
    ((T.normalized M (i.trans k) σ ω).matrix z y))
  (hf : ∀ y ∈ A.fixedSpace M (i.trans k) σ.val ω, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)),
    ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
      T.normalized M (i.trans k) σ ω Q Λ y ∈ A.fixedSpace M (i.trans k) σ.val ω)

include hr hf in
theorem fixed_chambers : Operators.ModelsWeight (subsystem D.R (D.a N)) (D.a K)
    (J₀) (I₀).embed (U₀).weight := by
  obtain ⟨hR, ha, -⟩ := subsystem_geometry D.roots (D.levi M) (D.above (i.trans k))
  have hK := (subsystem_geometry D.roots (D.levi K) (D.above k)).2.1
  refine Operators.modelsWeight_corner hR ha
    ((mem_leviSpaces_iff hR ha _).mpr ⟨D.antitone_a i, hK⟩) hr ?_
  intro y
  filter_upwards [hf y.val y.property] with Λ hΛ Q hQ
  exact ⟨⟨_,hΛ Q hQ⟩,rfl⟩

include hm hs in
theorem fixed_integrated (u v : (U₀).space) (f : L.Tests N) :
    letI := (W.measures N).quot
    ⟪u, (U₀).action f v⟫_ℂ = ∫ Y, ∫ q,
      hs.kernel ((I₀).localAction hd) τ b f u v Y q ∂(W.measures N).dq := by
  let _ := (W.measures N).quot
  rw [hs.integral_kernel, A.fixedOp_action M (i.trans k) σ.val ω (R₀) _ f hd hm,
    smul_apply, inner_smul_right, CentralDatum.Level.SectionAction.inner_integrated]

/-- On the canonical outside fixed space the compressed weight and cutoff action
realize a proper model when normalized chambers preserve the invariants near zero. -/
def canonicalProper : T.ProperModel X b s i k σ ω τ (U₀) where
  fixed := (I₀)
  chambers := T.fixed_chambers X b i k σ ω τ hr hf
  act := (I₀).localAction hd
  localizes := (I₀).localizes hd
  full := hs.full ((I₀).localAction hd) τ
  restrict := hs.restrict _ _
  scalar := hs.scalar _ _
  integrated f u v := T.fixed_integrated X b i k σ ω τ hd hm hs u v f

end LeviInputs.Level.SectionFamily.ChamberFactorization
end Langlands.TraceFormula.Ordinary
