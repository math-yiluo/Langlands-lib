import Langlands.Stabilization.StandardModel.CompanionDecomposition
import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Analysis.TraceClassHilbertSchmidtProof
import Langlands.Analysis.HilbertSumTransport
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Global.AdelicIrreducibleSubrepresentationFiniteVectorAutomorphyProof
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Discreteness from nonvanishing on the continuous part -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open Langlands.Global Langlands.Archimedean Langlands.Analysis
open Langlands.Analysis.OperatorIdeals
open ContinuousLinearMap (adjoint)

namespace Langlands.Stabilization.StandardModel

open Global

universe z i

namespace CompanionAction

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (U : TestAction.{z} M Q)

private theorem integration (W : Submodule ℂ U.V) [CompleteSpace W]
    (h : ∀ g (x : W), U.π g x ∈ W) (f : Q) (x : W) : by
    letI := M.measurable
    let π := invariantSubmoduleRepresentation U.π W h
    exact Integrable (fun g => f.val g • π g x) M.vol ∧
      orthogonalCompression W (U.act f) x = ∫ g, f.val g • π g x ∂M.vol := by
  let := M.measurable
  have he (g : H) : orthogonalCompression W (U.π g) x =
      invariantSubmoduleRepresentation U.π W h g x :=
    Subtype.ext (subtype_orthogonalCompression_apply W _ (h g) x)
  have ha := orthogonalCompression_apply_integral W (μ := M.vol) (U.act f) U.π f.val
    (fun y => ⟨U.integrable f y, U.integrated f y⟩) x
  simp_rw [he] at ha
  exact ha

private def restrictTest (W : Submodule ℂ U.V) [CompleteSpace W]
    (h : ∀ g (x : W), U.π g x ∈ W) : TestAction.{z} M Q where
  V := W
  π := invariantSubmoduleRepresentation U.π W h
  continuous := isContinuousRepresentation_invariantSubmodule U.π W h U.continuous
  act f := orthogonalCompression W (U.act f)
  integrable f x := (integration U W h f x).1
  integrated f x := (integration U W h f x).2
  traceClass f := isTraceClass_sandwich _ _ _ (U.traceClass f)

private theorem norm_preserved (hu : U.PreservesInner) (g : H) (x : U.V) :
    ‖U.algebraic g x‖ = ‖x‖ :=
  (LinearMap.norm_map_iff_inner_map_map (U.algebraic g)).2 (hu g) x

private theorem gram_commutes (hu : U.PreservesInner) (f : Q)
    (W : Submodule ℂ U.V) [W.HasOrthogonalProjection]
    (hi : ∀ g, ∀ x ∈ W, U.algebraic g x ∈ W) (x : U.V) :
    adjoint (U.act f) (U.act f (W.starProjection x)) =
      W.starProjection (adjoint (U.act f) (U.act f x)) := by
  let := M.measurable
  have h : W.starProjection ∘L U.act f = U.act f ∘L W.starProjection := by
    ext y
    change W.starProjection (U.act f y) = U.act f (W.starProjection y)
    rw [U.integrated, U.integrated, ← W.starProjection.integral_comp_comm (U.integrable f y)]
    apply integral_congr_ae
    filter_upwards with g
    rw [map_smul]
    exact congrArg (f.val g • ·) (starProjection_map_comm U.algebraic (norm_preserved U hu) hi g y)
  have ha := congrArg adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    W.starProjection_isSymmetric.clm_adjoint_eq] at ha
  have he : W.starProjection (U.act f x) = U.act f (W.starProjection x) :=
    DFunLike.congr_fun h x
  rw [← he]
  exact DFunLike.congr_fun ha (U.act f x)

private theorem discrete_ne_bot (hu : U.PreservesInner) (f : Q) (hf : U.act f ≠ 0) :
    discretePart U.algebraic ≠ ⊥ := by
  let B := adjoint (U.act f) ∘L U.act f
  have hc : IsCompactOperator (U.act f) := hilbertSchmidtCompact _ _ _
    (traceClassHilbertSchmidt _ _ (U.traceClass f))
  have hb : IsCompactOperator B := hc.clm_comp (adjoint (U.act f))
  have hs : B.IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    simp only [B, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hex : ∃ μ : ℂ, Module.End.HasEigenvalue B.toLinearMap μ ∧ μ ≠ 0 := by
    by_contra! he
    have hz : B = 0 := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hb hs).mp he
    exact hf (ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp hz)
  obtain ⟨μ, hm, h0⟩ := hex
  obtain ⟨x, hx⟩ := hm.exists_hasEigenvector
  have : FiniteDimensional ℂ (Module.End.eigenspace B.toLinearMap μ) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hb μ h0
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨x, mem_discretePart_of_starProjection_mem U.algebraic (norm_preserved U hu)
    x (Module.End.eigenspace B.toLinearMap μ) ?_, hx.2⟩
  intro W _ hi
  apply Module.End.mem_eigenspace_iff.mpr
  change B (W.starProjection x) = μ • W.starProjection x
  have he : B x = μ • x := hx.apply_eq_smul
  exact (gram_commutes U hu f W hi x).trans (by rw [show adjoint (U.act f) (U.act f x) = μ • x
    from he, map_smul])

private theorem discrete_top (hne : ∀ V : TestAction.{z} M Q, Nontrivial V.V → ∃ f, V.act f ≠ 0)
    (hu : U.PreservesInner) : discretePart U.algebraic = ⊤ := by
  let P := discretePart U.algebraic
  have : CompleteSpace P := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change P = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra hw
  have hi := orthogonal_invariant (norm_preserved U hu)
    (discretePart_invariant U.algebraic (norm_preserved U hu))
  let V := restrictTest U Pᗮ (fun g x => hi g x x.property)
  have hv : V.PreservesInner := fun g x y => hu g x.val y.val
  obtain ⟨f, hf⟩ := hne V (Submodule.nontrivial_iff_ne_bot.mpr hw)
  apply discrete_ne_bot V hv f hf
  apply le_antisymm _ bot_le
  apply discretePart_le_of_forall_le V.algebraic (by rw [Submodule.bot_coe]; exact isClosed_singleton)
  intro L hL x hx
  have hmap : IsIrreducibleSubrepresentation U.algebraic (L.map Pᗮ.subtype) :=
    IsIrreducibleSubrepresentation.map_subtype Pᗮ P.isClosed_orthogonal
      (σ := V.algebraic) (fun _ _ => rfl) hL
  have hp : (x : Pᗮ).val ∈ P := le_discretePart U.algebraic hmap (Submodule.mem_map_of_mem hx)
  exact (Submodule.mem_bot ℂ).mpr (Subtype.ext (inner_self_eq_zero.mp (x.property x.val hp)))

end CompanionAction

open CompanionAction

private theorem negative_decomposition {H : Type} [Group H] [TopologicalSpace H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (T : CompanionAction.{z} M Q)
    (hu : T.induction.PreservesInner)
    (hd : ∀ U : TestAction.{z} M Q, U.PreservesInner → discretePart U.algebraic = ⊤) :
    Nonempty (T.Decomposition.{z,max z i}) := by
  have hi (g : H) (x : T.negative) : T.induction.π g x ∈ T.negative := by
    have hx : T.R x.val + x.val = 0 := x.property
    change T.R (T.induction.π g x.val) + T.induction.π g x.val = 0
    have he : T.R (T.induction.π g x.val) = T.induction.π g (T.R x.val) :=
      DFunLike.congr_fun (T.commutes g).eq x.val
    rw [he, ← map_add, hx, map_zero]
  let U := restrictTest T.induction T.negative hi
  have hv : U.PreservesInner := fun g x y => hu g x.val y.val
  obtain ⟨A, ha, hp, hs⟩ := exists_orthogonal_irreducible_family U.algebraic (norm_preserved U hv)
  let W : ULift.{i} A → Submodule ℂ U.V := fun j => j.down.val
  have hw (j) : IsIrreducibleSubrepresentation U.algebraic (W j) := ha _ j.down.property
  let (j : ULift.{i} A) : CompleteSpace (W j) := (hw j).1.completeSpace_coe
  have hsum : IsHilbertSum ℂ (fun j => W j) (fun j => (W j).subtypeₗᵢ) := by
    have he : (⨆ j, W j) = sSup A := by
      apply le_antisymm (iSup_le fun j => le_sSup j.down.property)
      exact sSup_le fun V hV => le_iSup W (ULift.up ⟨V, hV⟩)
    refine IsHilbertSum.mkInternal W (orthogonalFamily_iff_pairwise.mpr ?_) ?_
    · intro j k hjk
      exact hp j.down.property k.down.property
        (fun heq => hjk (ULift.ext (Subtype.ext heq)))
    · rw [he, hs, hd U hv]
  exact ⟨{
    I := ULift.{i} A
    W := W
    complete := fun j => (hw j).1.completeSpace_coe
    sum := hsum
    π := fun j => invariantSubmoduleRepresentation U.π (W j)
      (fun g x => (hw j).2.2.1 g x x.property)
    intertwines := fun _ _ _ => rfl
    irreducible := fun j => irreducible_invariantSubmodule U.π (W j) (hw j) }⟩

open scoped CategoryTheory.MonObj Classical in
theorem companionDecomposition : CompanionDecompositionStatement.{z,i} := by
  intro hn F _ _ G _ D σ S aux M hx hs
  have hd : ∀ U : TestAction.{z} M (D.symmetric σ), U.PreservesInner →
      discretePart U.algebraic = ⊤ := fun U => discrete_top U (fun V => hn aux V hx hs)
  exact ⟨hd, fun T h => negative_decomposition T h hd⟩

end Langlands.Stabilization.StandardModel
