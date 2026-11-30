import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.Representation.Hecke.CornerAction
import Langlands.Representation.Hecke.UnimodularStar
import Langlands.Global.LocalModularCharacterAdjointDeterminantProof
import Langlands.Global.AdelicCharacterLog
import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveStatement
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof

/-!
# Hecke operators acting by a scalar on fixed vectors

In the setting of `Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction` (an irreducible
unitary representation `π` of a group `A` that is the product of the image of a locally profinite
`Gv` under `ι : Gv →* A` and its centralizer, with an occurrence of an irreducible admissible
`ρ`), if a Schwartz–Bruhat function `f` acts on the `K`-fixed vectors of `ρ` by a scalar `c`,
then `∫ f(y) π(ι y) x dμ(y) = c • x` for every `K`-fixed vector `x`
(`integral_eq_smul_of_fixed`).

The local Haar measures of a connected reductive group are right invariant
(`placeHaar_isMulRightInvariant`, from the Library's local modular character formula and the
triviality of the adjoint determinant); the Library's
`Langlands.Global.ConstantTermAverage.isInvInvariant_of_isMulRightInvariant` then makes them
inversion invariant.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

section Scalar

universe uA uG uE uV

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] [SecondCountableTopology Gv]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)

/-- **Hecke operators act on fixed vectors through the occurring representation.** -/
theorem integral_eq_smul_of_fixed (μ : Measure Gv) [μ.IsHaarMeasure]
    (hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun y => π (ι y) x)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hρ : IsAdmissible ρ) (hρirr : Representation.IsIrreducible ρ)
    (j₀ : V →ₗ[ℂ] E) (hj₀ : ∀ y x, j₀ (ρ y x) = π (ι y) (j₀ x)) (hj₀0 : j₀ ≠ 0)
    (K : OpenSubgroup Gv) (f : SchwartzBruhat Gv) (c : ℂ)
    (hc : ∀ v ∈ fixedVectors ρ K.toSubgroup, Hecke.integratedAction μ ρ hρ.1 f v = c • v)
    (x : E) (hx : ∀ k ∈ K, π (ι k) x = x) :
    ∫ y, f y • π (ι y) x ∂μ = c • x := by
  classical
  let σ : Gv →* (E →L[ℂ] E) := π.comp ι
  have hσinner : ∀ y x x', inner ℂ (σ y x) (σ y x') = inner ℂ x x' := fun y => hπinner (ι y)
  have hσnorm : ∀ y x, ‖σ y x‖ = ‖x‖ :=
    fun y => (LinearMap.norm_map_iff_inner_map_map (σ y)).2 (hσinner y)
  obtain ⟨𝒜, J, hJ, -, htop⟩ :=
    exists_occurrence_decomposition π ι ρ hπinner hsplit hirr hρirr j₀ hj₀ hj₀0
  set z := (∫ y, f y • π (ι y) x ∂μ) - c • x with hz
  have hproj : ∀ P : 𝒜, ((LinearMap.range (J P)).topologicalClosure).starProjection z = 0 := by
    intro P
    obtain ⟨hJeq, hJinj⟩ := hJ P
    set W := (LinearMap.range (J P)).topologicalClosure with hW
    have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hcomm : ∀ y w, W.starProjection (σ y w) = σ y (W.starProjection w) :=
      fun y w => starProjection_closureRange_commute σ ρ hσinner (J P) hJeq y w
    have hint : W.starProjection (∫ y, f y • σ y x ∂μ) =
        ∫ y, f y • σ y (W.starProjection x) ∂μ := by
      rw [← W.starProjection.integral_comp_comm (testFunction_orbit_integrable σ μ hcont f x)]
      congr 1
      funext y
      rw [map_smul, hcomm]
    have hfix : ∀ k ∈ K, σ k (W.starProjection x) = W.starProjection x := by
      intro k hk
      rw [← hcomm]
      exact congrArg W.starProjection (hx k hk)
    obtain ⟨v, hv, hjv⟩ := exists_fixed_preimage_of_mem_closure σ ρ μ hσnorm hcont hρ (J P)
      hJeq hJinj K _ (W.starProjection_apply_mem x) hfix
    have hX : ∫ y, f y • σ y (J P v) ∂μ = c • J P v := by
      rw [← map_integratedAction σ ρ μ hcont hρ.1 (J P) hJeq f v, hc v hv, map_smul]
    change W.starProjection ((∫ y, f y • σ y x ∂μ) - c • x) = 0
    rw [map_sub, hint, map_smul, ← hjv, hX, sub_self]
  have hz0 : z = 0 := by
    have hle : (⨆ P : 𝒜, (LinearMap.range (J P)).topologicalClosure) ≤ (ℂ ∙ z)ᗮ := by
      refine iSup_le fun P w hw => ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      set W := (LinearMap.range (J P)).topologicalClosure
      have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      rw [← Submodule.starProjection_eq_self_iff.mpr hw,
        ← Submodule.inner_starProjection_left_eq_right, hproj P, inner_zero_left]
    have hle' := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    rw [htop] at hle'
    have hzz : inner ℂ z z = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle' Submodule.mem_top)
    exact inner_self_eq_zero.mp hzz
  rw [hz, sub_eq_zero] at hz0
  exact hz0

/-- A nonzero `K`-fixed vector of `E` forces nonzero `K`-fixed vectors of the occurring
representation. -/
theorem fixedVectors_ne_bot_of_fixed (μ : Measure Gv) [μ.IsHaarMeasure]
    (hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun y => π (ι y) x)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hρ : IsAdmissible ρ) (hρirr : Representation.IsIrreducible ρ)
    (j₀ : V →ₗ[ℂ] E) (hj₀ : ∀ y x, j₀ (ρ y x) = π (ι y) (j₀ x)) (hj₀0 : j₀ ≠ 0)
    (K : OpenSubgroup Gv) (x : E) (hx0 : x ≠ 0) (hx : ∀ k ∈ K, π (ι k) x = x) :
    fixedVectors ρ K.toSubgroup ≠ ⊥ := by
  classical
  let σ : Gv →* (E →L[ℂ] E) := π.comp ι
  have hσinner : ∀ y x x', inner ℂ (σ y x) (σ y x') = inner ℂ x x' := fun y => hπinner (ι y)
  have hσnorm : ∀ y x, ‖σ y x‖ = ‖x‖ :=
    fun y => (LinearMap.norm_map_iff_inner_map_map (σ y)).2 (hσinner y)
  obtain ⟨𝒜, J, hJ, -, htop⟩ :=
    exists_occurrence_decomposition π ι ρ hπinner hsplit hirr hρirr j₀ hj₀ hj₀0
  by_contra hbot
  have hproj : ∀ P : 𝒜, ((LinearMap.range (J P)).topologicalClosure).starProjection x = 0 := by
    intro P
    obtain ⟨hJeq, hJinj⟩ := hJ P
    set W := (LinearMap.range (J P)).topologicalClosure with hW
    have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hfix : ∀ k ∈ K, σ k (W.starProjection x) = W.starProjection x := by
      intro k hk
      rw [← starProjection_closureRange_commute σ ρ hσinner (J P) hJeq]
      exact congrArg W.starProjection (hx k hk)
    obtain ⟨v, hv, hjv⟩ := exists_fixed_preimage_of_mem_closure σ ρ μ hσnorm hcont hρ (J P)
      hJeq hJinj K _ (W.starProjection_apply_mem x) hfix
    rw [hbot, Submodule.mem_bot] at hv
    rw [← hjv, hv, map_zero]
  have hle : (⨆ P : 𝒜, (LinearMap.range (J P)).topologicalClosure) ≤ (ℂ ∙ x)ᗮ := by
    refine iSup_le fun P w hw => ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    set W := (LinearMap.range (J P)).topologicalClosure
    have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    rw [← Submodule.starProjection_eq_self_iff.mpr hw,
      ← Submodule.inner_starProjection_left_eq_right, hproj P, inner_zero_left]
  have hle' := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
  rw [htop] at hle'
  have hxx : inner ℂ x x = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle' Submodule.mem_top)
  exact hx0 (inner_self_eq_zero.mp hxx)

end Scalar

section Unimodular

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- **Local Haar measures of a connected reductive group are right invariant.** -/
theorem placeHaar_isMulRightInvariant (hG : IsConnectedReductive G) (i : Place F)
    (ν : Measure (PlaceGroupPoints F G i)) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
  change Measure.modularCharacter g • ν = ν
  rw [PlaceGroupPoints.localModularCharacterAdjointDeterminant F G hG.smooth i g,
    Lie.connectedReductiveAdjointDeterminant_of_centralDerivedProduct
      reductiveCentralDerivedProduct F G hG]
  have h1 : AdelicGroupPoints.localCharacterNorm F G
      (0 : GroupScheme.rationalCharacters G).toMul i g = 1 := by
    change placeNorm F i (AdelicGroupPoints.characterUnits F G
      (0 : GroupScheme.rationalCharacters G).toMul (placeCompletion F i) g) = 1
    rw [AdelicGroupPoints.characterUnits_zero, map_one]
  rw [h1, Units.val_one, one_smul]

end Unimodular

section Character

universe uG' uV'

variable {G' : Type uG'} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [MeasurableSpace G'] [BorelSpace G'] (ν : Measure G') [ν.IsHaarMeasure]
variable {V : Type uV'} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G' V)
  (hρ : IsSmooth ρ) (K : OpenSubgroup G') (hK : IsCompact (K : Set G'))

/-- On a line, every endomorphism is multiplication by its trace. -/
theorem apply_eq_trace_smul {L : Type*} [AddCommGroup L] [Module ℂ L]
    (hL : Module.finrank ℂ L = 1) (A : Module.End ℂ L) (x : L) :
    A x = LinearMap.trace ℂ L A • x := by
  obtain ⟨v, hv0, hspan⟩ := finrank_eq_one_iff'.mp hL
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_eq_succ hL
  obtain ⟨a, ha⟩ := hspan (A v)
  have hA : A = a • LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨c, rfl⟩ := hspan w
    rw [map_smul, ← ha, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  rw [hA, map_smul, LinearMap.trace_id, hL, Nat.cast_one, smul_eq_mul, mul_one,
    LinearMap.smul_apply, LinearMap.id_apply]

variable {ρ}

/-- The character of the corner algebra on a line of fixed vectors. -/
def cornerCharacter (hL : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1) :
    Hecke.HeckeAlgebra.Corner ν K hK →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap
    ((LinearMap.trace ℂ (fixedVectors ρ K.toSubgroup)).comp
      (Hecke.cornerAction ν ρ hρ K hK).toLinearMap)
    (by
      change LinearMap.trace ℂ _ (Hecke.cornerAction ν ρ hρ K hK 1) = 1
      have : Module.Finite ℂ (fixedVectors ρ K.toSubgroup) := Module.finite_of_finrank_eq_succ hL
      rw [map_one, LinearMap.trace_one, hL, Nat.cast_one])
    (by
      intro f g
      change LinearMap.trace ℂ _ (Hecke.cornerAction ν ρ hρ K hK (f * g)) =
        LinearMap.trace ℂ _ (Hecke.cornerAction ν ρ hρ K hK f) *
          LinearMap.trace ℂ _ (Hecke.cornerAction ν ρ hρ K hK g)
      obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.mp hL
      apply smul_left_injective ℂ hv0
      change LinearMap.trace ℂ _ (Hecke.cornerAction ν ρ hρ K hK (f * g)) • v =
        (LinearMap.trace ℂ _ (Hecke.cornerAction ν ρ hρ K hK f) *
          LinearMap.trace ℂ _ (Hecke.cornerAction ν ρ hρ K hK g)) • v
      rw [← apply_eq_trace_smul hL, map_mul, Module.End.mul_apply,
        apply_eq_trace_smul hL (Hecke.cornerAction ν ρ hρ K hK g), map_smul,
        apply_eq_trace_smul hL (Hecke.cornerAction ν ρ hρ K hK f), smul_smul, mul_comm])

theorem cornerAction_eq_cornerCharacter_smul
    (hL : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
    (f : Hecke.HeckeAlgebra.Corner ν K hK) (x : fixedVectors ρ K.toSubgroup) :
    Hecke.cornerAction ν ρ hρ K hK f x = cornerCharacter ν hρ K hK hL f • x :=
  apply_eq_trace_smul hL _ x

end Character

end Langlands.TraceFormula.L2Factorization
