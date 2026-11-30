import Langlands.TraceFormula.L2Factorization.AdelicSetting
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.TraceFormula.RestrictedTensor.AlmostUnramified

/-!
# A nonzero vector fixed at almost all places

For an integral family of compact open subgroups `U v` and an irreducible summand `P` of
`L²([G])`, the Library's `RestrictedTensor.exists_tailProjection_ne_zero`, applied to the action
of `G(𝔸_F)` on `P`, gives a finite set `E` of finite places whose tail projection on `P` is
nonzero. A nonzero vector in its range is fixed by the compact tail
`RestrictedTensor.compactTail U E`, in particular by `U p` at every finite place `p ∉ E`
(`exists_unramified_vector`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

/-- **A nonzero vector of an irreducible summand fixed by `U v` at almost all places.** There
are a finite set `E` of finite places and a nonzero `x₀ ∈ P` fixed by `compactTail U E`, hence
by `U v` (inserted at `v`) at every finite place `v ∉ E`. -/
theorem exists_unramified_vector
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)
    (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup)) :
    ∃ E : Finset (Langlands.Global.FinitePlace F), ∃ x₀ ∈ P, x₀ ≠ 0 ∧
      (∀ k ∈ RestrictedTensor.compactTail U E, Rb F G hG k x₀ = x₀) ∧
      ∀ v ∉ E, ∀ u ∈ U v, Rb F G hG (ofPlace F G (.inr v) u) x₀ = x₀ := by
  classical
  have : CompleteSpace P := hP.1.completeSpace_coe
  let π := restrictAction (Rb F G hG) P hP.2.2.1
  have hπn : ∀ a (x : P), ‖π a x‖ = ‖x‖ := fun a x => by
    change ‖(π a x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))‖ =
      ‖(x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))‖
    exact norm_Rb F G hG a x.1
  have hπc : ∀ x : P, Continuous fun a : AdelicGroupPoints F G => π a x := fun x =>
    continuous_induced_rng.2
      (continuous_Rb F G hG (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
  obtain ⟨x, hxP, hx0⟩ := (Submodule.ne_bot_iff P).mp hP.2.1
  obtain ⟨E, hE⟩ := RestrictedTensor.exists_tailProjection_ne_zero U π hU hUint hπn hπc
    (x := ⟨x, hxP⟩) fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ : ∃ y, RestrictedTensor.tailProjection U π E y ≠ 0 := by
    by_contra! h
    exact hE (ContinuousLinearMap.ext h)
  have hfix : ∀ k ∈ RestrictedTensor.compactTail U E,
      π k (RestrictedTensor.tailProjection U π E y) = RestrictedTensor.tailProjection U π E y :=
    fun k hk => congrArg (fun T : P →L[ℂ] P => T y) (RestrictedTensor.act_tailProjection U π E hk)
  refine ⟨E, (RestrictedTensor.tailProjection U π E y : P), (RestrictedTensor.tailProjection U π E y).2,
    fun h => hy (Subtype.ext h), fun k hk => congrArg Subtype.val (hfix k hk),
    fun v hv u hu => congrArg Subtype.val (hfix _ (RestrictedTensor.ofPlace_mem_compactTail U hv hu))⟩

end Langlands.TraceFormula.L2Factorization
