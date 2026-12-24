import Langlands.TraceFormula.Ordinary.ProfileWindow
import Langlands.TraceFormula.TwistedDiscrete.SplitEigenrowCount

/-! # Local finiteness on the orthogonal complement of cusp forms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

private theorem span_finite_maximal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : Set E} (hu : Orthonormal ℂ (Subtype.val : u → E))
    (hmax : ∀ v ⊇ u, Orthonormal ℂ (Subtype.val : v → E) → v = u)
    [Finite u] : Submodule.span ℂ u = ⊤ := by
  have : FiniteDimensional ℂ (Submodule.span ℂ u) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have : CompleteSpace (Submodule.span ℂ u) := FiniteDimensional.complete ℂ _
  exact Submodule.orthogonal_eq_bot_iff.mp
    ((maximal_orthonormal_iff_orthogonalComplement_eq_bot hu).mp hmax)

private theorem finite_orthogonal_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {I : Type} (W : I → Submodule ℂ E) (ho : Pairwise fun i j => W i ⟂ W j)
    (h : ∀ (A : Type) (v : A → E), Orthonormal ℂ v → (∀ a, ∃ i, v a ∈ W i) → Finite A) :
    FiniteDimensional ℂ ↥(⨆ i, W i) := by
  classical
  choose u _ hu hmax using fun i => exists_maximal_orthonormal (orthonormal_empty ℂ (W i))
  let A := Σ i, ↥(u i)
  let e : A → E := fun a => a.2.val.val
  have he : Orthonormal ℂ e := (orthogonalFamily_iff_pairwise.mpr ho).orthonormal_sigma_orthonormal hu
  have : Finite A := h A e he fun a => ⟨a.1, a.2.val.property⟩
  let V := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  refine iSup_le fun i x hx => ?_
  have : Finite (u i) := Finite.of_injective (fun a : u i => (⟨i, a⟩ : A))
    (fun _ _ heq => by simpa using heq)
  have htop := span_finite_maximal (hu i) (hmax i)
  have hle : Submodule.span ℂ (u i) ≤ V.comap (W i).subtype := by
    exact Submodule.span_le.mpr fun v hv => Submodule.subset_span ⟨⟨i, v, hv⟩, rfl⟩
  exact hle (show (⟨x, hx⟩ : W i) ∈ Submodule.span ℂ (u i) by rw [htop]; trivial)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {X : Fin n → smoothModel F d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {L : ℝ}

local notation "Ad" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ρ : Representation ℂ (AdelicGroupPoints F G) E} {S : Submodule ℂ E}

/-- The algebraic sum of the bounded level eigenblocks intersected separately
with a subspace. The subspace need not be invariant. -/
def boundedRowsOn (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (ρ : Representation ℂ Ad E) (U : OpenSubgroup Hf) (S : Submodule ℂ E) (L : ℝ) : Submodule ℂ E :=
  ⨆ s : {s : ℂ // ‖s‖ ≤ L}, S ⊓ discreteEigenblock hs X ρ U s.val

theorem boundedRowsOn_top : boundedRowsOn hs X ρ U ⊤ L = boundedRows hs X ρ U L := by
  simp only [boundedRowsOn, top_inf_eq, boundedRows]

theorem boundedRowsOn_finite [LocallyOfFiniteType G.X.hom] (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (h : ∀ (A : Type) (v : A → E), Orthonormal ℂ v → (∀ a, v a ∈ S) →
      (∀ a, ∃ s : ℂ, ‖s‖ ≤ L ∧ v a ∈ discreteEigenblock hs X ρ U s) → Finite A) :
    FiniteDimensional ℂ (boundedRowsOn hs X ρ U S L) := by
  refine finite_orthogonal_sum _ (fun i j hij => ?_) ?_
  · exact (discreteEigenblock_orthogonal (hs := hs) (X := X) (U := U) hρ
      (Subtype.val_injective.ne hij)).mono inf_le_right inf_le_right
  · intro A v hv hm
    choose s he using hm
    exact h A v hv (fun i => (he i).1) (fun i => ⟨_, (s i).property, (he i).2⟩)

theorem boundedRows_split [CompleteSpace S] (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) (hle : S ≤ discretePart ρ) :
    boundedRows hs X ρ U L = boundedRowsOn hs X ρ U S L ⊔ boundedRowsOn hs X ρ U Sᗮ L := by
  refine le_antisymm (iSup_le fun s x hx => ?_) (sup_le ?_ ?_)
  · have hy : SmoothEigenrow hs X ρ x s.val := hx.2
    have hp : S.starProjection x ∈ discreteEigenblock hs X ρ U s.val := by
      refine ⟨⟨hle (S.starProjection_apply_mem _), fun g hg => ?_⟩, hy.starProjection hρ hS⟩
      rw [← starProjection_map_comm ρ hρ hS, hx.1.2 g hg]
    refine Submodule.mem_sup.mpr ⟨S.starProjection x, ?_, x - S.starProjection x, ?_,
      add_sub_cancel _ _⟩
    · exact (le_iSup (fun a : {s : ℂ // ‖s‖ ≤ L} => S ⊓ discreteEigenblock hs X ρ U a.val) s)
        ⟨S.starProjection_apply_mem _, hp⟩
    · exact (le_iSup (fun a : {s : ℂ // ‖s‖ ≤ L} => Sᗮ ⊓ discreteEigenblock hs X ρ U a.val) s)
        ⟨S.sub_starProjection_mem_orthogonal _, (discreteEigenblock hs X ρ U s.val).sub_mem hx hp⟩
  · exact iSup_mono fun _ => inf_le_right
  · exact iSup_mono fun _ => inf_le_right

end General

variable [LocallyOfFiniteType G.X.hom]
local notation "H₂" => Lp ℂ 2 (canonicalMeasure F G)

theorem boundedRowsOn_finite_of_bound {ρ : Representation ℂ Ad H₂}
    {S : Submodule ℂ H₂} {A : ℝ} {b : ℕ} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hc : EigenrowBoundOn hs X ρ U S A b) (hL : 1 ≤ L) :
    FiniteDimensional ℂ (boundedRowsOn hs X ρ U S L) := by
  classical
  apply boundedRowsOn_finite hρ
  intro I v hv hS he
  by_contra hn
  have : Infinite I := not_finite_iff_infinite.mp hn
  obtain ⟨m, hm⟩ := exists_nat_gt (A * L ^ b)
  obtain ⟨t, ht⟩ := Finset.exists_card_eq (α := I) m
  have h := hc L hL t (fun i => v i.val) (hv.comp _ Subtype.val_injective)
    (fun i => hS i.val) (fun i => he i.val)
  rw [Fintype.card_coe, ht] at h
  exact hm.not_ge h

namespace mainTerm

variable (hG : IsConnectedReductive G) (D : TestCompacts F G)
  (C : ArchCartanFrame F G hs) {Y : Fin n → smoothModel F d} {J : Finset (Fin n)}

local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "Y₀" => normOneTangent hs hG ∘ Y

/-- A qualitative finiteness condition limited to the residual spectrum. -/
def FiniteResidualRows (hs : SmoothOfRelativeDimension d G.X.hom) (Y : Fin n → smoothModel F d) :
    Prop :=
  ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → ∀ L : ℝ, 1 ≤ L →
    FiniteDimensional ℂ (boundedRowsOn hs (normOneTangent hs hG ∘ Y) π₀ U (Cusp)ᗮ L)

theorem finiteResidualRows_of_count (h : ResidualCount hG hs Y) : FiniteResidualRows hG hs Y := by
  intro U hU L hL
  obtain ⟨A, b, hc⟩ := h U hU
  exact boundedRowsOn_finite_of_bound (norm_canonicalL2RightAction hG) hc hL

theorem boundedRows_finite_of_residual (hY : AdaptedFrame hs D.K Y J)
    (hr : FiniteResidualRows hG hs Y) (hU : IsCompact (U : Set Hf)) (hL : 1 ≤ L) :
    FiniteDimensional ℂ (boundedRows hs Y₀ π₀ U L) := by
  have : CompleteSpace (Cusp) :=
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
      parabolicDynamic hG).completeSpace_coe
  have hi : ∀ g, ∀ x ∈ Cusp, π₀ g x ∈ Cusp := fun g _ hx =>
    (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter
      parabolicDynamic hG).apply_mem_toSubmodule g hx
  obtain ⟨A, b, -, h, -⟩ := exists_cuspidalEigenrowBound.{0} hG hU hs hY.1
  rw [boundedRows_split (norm_canonicalL2RightAction hG) hi (cuspidal_le_discretePart hG)]
  have := boundedRowsOn_finite_of_bound (norm_canonicalL2RightAction hG) h hL
  have := hr U hU L hL
  infer_instance

theorem finiteProfiles_of_residual (hY : AdaptedFrame hs D.K Y J) (hB : HasRadiusCasimir C Y J)
    (hr : FiniteResidualRows hG hs Y) (t : ℝ) :
    (mainTerm hG).FiniteProfiles hG (radiusSet hG C t) D :=
  (mainTerm hG).finiteProfiles_of_boundedRows hG D C t π₀ (norm_canonicalL2RightAction hG)
    (action_projection hG) hY hB (fun _ hU _ hL => boundedRows_finite_of_residual hG D hY hr hU hL)

end mainTerm

end Langlands.TraceFormula.Ordinary
