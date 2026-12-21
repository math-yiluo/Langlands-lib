import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTerm
import Langlands.TraceFormula.AdelicFiniteSchwartzTensor
import Langlands.Representation.LocallyConstant.CompactSupport

/-! # Open finite level and integral control of restricted adelic tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

section General

variable {A : Type*} [Group A] [MeasurableSpace A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a null test use pointwise zero approximants, so all translate relations hold. -/
theorem hasTranslateEstimate_of_ae_zero (ρ : Representation ℂ A H) (mA : Measure A)
    (D : Submodule ℂ H) {f : A → ℂ} (hf : f =ᵐ[mA] 0) : HasTranslateEstimate ρ mA D f := by
  have hz : translateSpace ρ D 0 = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h := hx.2 1 (fun _ => 1) (fun _ => 1) (by simp)
    simpa using h
  refine ⟨fun _ => 0, 0, 0, 0, le_rfl, le_rfl, fun _ => integrable_zero _ _ _,
    fun _ => by rw [hz]; infer_instance, fun _ => by rw [hz]; simp, fun _ => ?_⟩
  have h : (fun y => ‖f y - (0 : A → ℂ) y‖) =ᵐ[mA] 0 := by
    filter_upwards [hf] with y hy using by simp [hy]
  rw [integral_congr_ae h]
  simp

/-- An integrable product controls the second factor on the preimage of any compact set
in the first group. The section need only split the projection and preserve that factor. -/
theorem exists_integrable_majorant [TopologicalSpace A] [IsTopologicalGroup A] [BorelSpace A]
    {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (p : A →* M) (j : M → A) (hp : ∀ t, p (j t) = t)
    (mA : Measure A) [mA.IsMulLeftInvariant] (w : A → ℂ) (hw : ∀ t x, w (j t * x) = w x)
    (f : M → ℂ) (hc : Continuous f) (hn : ∃ t, f t ≠ 0)
    (hi : Integrable (fun x => f (p x) * w x) mA) {S : Set M} (hS : IsCompact S) :
    ∃ u : A → ℝ, Integrable u mA ∧ (∀ x, 0 ≤ u x) ∧ ∀ x, p x ∈ S → ‖w x‖ ≤ u x := by
  classical
  obtain ⟨t, ht⟩ := hn
  let ε := ‖f t‖ / 2
  have he : 0 < ε := half_pos (norm_pos_iff.mpr ht)
  let U (a : M) := {y : M | ε < ‖f (a * y)‖}
  have ho : ∀ a, IsOpen (U a) := fun a =>
    isOpen_lt continuous_const (hc.comp (continuous_const.mul continuous_id)).norm
  have hcov : S ⊆ ⋃ a, U a := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨t * y⁻¹, by
      change ε < ‖f (t * y⁻¹ * y)‖
      rw [inv_mul_cancel_right]
      exact half_lt_self (norm_pos_iff.mpr ht)⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U ho hcov
  let g (a : M) (x : A) := ‖f (p (j a * x)) * w (j a * x)‖
  have hg (a : M) : Integrable (g a) mA := (hi.comp_mul_left (j a)).norm
  refine ⟨fun x => (∑ a ∈ s, g a x) / ε, (integrable_finsetSum s fun a _ => hg a).div_const ε,
    fun x => div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) he.le, ?_⟩
  intro x hx
  obtain ⟨a, ha, hx'⟩ := Set.mem_iUnion₂.mp (hs hx)
  apply (le_div_iff₀ he).mpr
  apply le_trans _ (Finset.single_le_sum (f := fun b => g b x) (fun _ _ => norm_nonneg _) ha)
  dsimp only [g]
  rw [map_mul, hp, hw, norm_mul, mul_comm ‖w x‖]
  exact mul_le_mul_of_nonneg_right (le_of_lt hx') (norm_nonneg _)

end General

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Place" => Langlands.Global.FinitePlace F
local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "A" => AdelicGroupPoints F G
local notation "B" => FiniteAdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure A)

/-- A restricted product nonzero on a set of positive Haar measure admits a common open
finite level. The scalar weight is unchanged by archimedean translations. -/
theorem exists_restricted_weight (L : ∀ p : Place, OpenSubgroup (Gₚ p)) (V : Finset Place)
    (finf : G∞ → ℂ) (fs : ∀ p : Place, SchwartzBruhat (Gₚ p))
    (hn : ¬ restrictedAdelicTest L V finf fs =ᵐ[μ] 0) :
    ∃ (J : OpenSubgroup B) (w : A → ℂ), Continuous w ∧
      (∀ t x, w (ofInfinite F G t * x) = w x) ∧
      (∀ b ∈ J, ∀ x, w (ofFinite F G b * x) = w x) ∧
      ∀ (a : G∞ → ℂ) x, restrictedAdelicTest L V a fs x = a (infinite F G x) * w x := by
  classical
  let T := (finiteTensorTail F G V (fun p => (L p).toSubgroup)).comap (finite F G).toMonoidHom
  have hT : (T : Set A) = {x : A | ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p} := by
    ext x
    change (∀ p ∉ V, finiteTensorProjection F G p (finite F G x) ∈ L p) ↔ _
    simp only [finiteTensorProjection_finite, Set.mem_ofPred_eq]
  have hc : IsClosed (T : Set A) := by
    rw [hT, Set.ofPred_forall]
    apply isClosed_iInter
    intro p
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => (L p).isClosed.preimage (atPlace F G (.inr p)).continuous
  have hpos : 0 < μ (T : Set A) := by
    by_contra! h
    apply hn
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)] with x hx
    rw [hT] at hx
    exact Set.indicator_of_notMem hx _
  have ho : IsOpen (T : Set A) := by
    apply T.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos μ _ hc.measurableSet hpos)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact T.div_mem hx hy
  let U : OpenSubgroup A := ⟨T, ho⟩
  let Up (p : Place) := Langlands.CompactAction.compactSupportOpenStabilizer (Gₚ p)
    (⟨fs p, (fs p).locallyConstant⟩ : LocallyConstant (Gₚ p) ℂ) (fs p).hasCompactSupport
  let W (p : V) : OpenSubgroup A := (Up p).comap (atPlace F G (.inr p)).toMonoidHom
    (atPlace F G (.inr p)).continuous
  let J := (U ⊓ OpenSubgroup.iInfOfFinite W).comap (ofFinite F G).toMonoidHom (ofFinite F G).continuous
  let w : A → ℂ := (T : Set A).indicator (fun x => ∏ p ∈ V, fs p (atPlace F G (.inr p) x))
  have hinv (k : A) (hk : k ∈ T) (hl : ∀ p ∈ V, atPlace F G (.inr p) k ∈ Up p) (x : A) :
      w (k * x) = w x := by
    have ht : k * x ∈ T ↔ x ∈ T := T.mul_mem_cancel_left hk
    dsimp only [w]
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem (ht.mpr hx), Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [map_mul]
      exact (hl p hp) _
    · rw [Set.indicator_of_notMem (mt ht.mp hx), Set.indicator_of_notMem hx]
  refine ⟨J, w, ?_, ?_, ?_, ?_⟩
  · exact IsClopen.continuous_indicator ⟨hc, ho⟩ (continuous_finsetProd _ fun p _ =>
      (fs p).continuous.comp (atPlace F G (.inr p)).continuous)
  · intro t
    have h (p : Place) : atPlace F G (.inr p) (ofInfinite F G t) = 1 := by
      rw [← finiteTensorProjection_finite, finite_ofInfinite, map_one]
    apply hinv
    · change ofInfinite F G t ∈ (T : Set A)
      rw [hT]
      exact fun p _ => by rw [h]; exact (L p).one_mem
    · exact fun p _ => by rw [h]; exact (Up p).one_mem
  · intro b hb
    refine hinv _ hb.1 fun p hp => ?_
    exact OpenSubgroup.iInfOfFinite_le W ⟨p, hp⟩ hb.2
  · intro a x
    unfold restrictedAdelicTest w
    rw [hT]
    by_cases hx : x ∈ {y : A | ∀ p ∉ V, atPlace F G (.inr p) y ∈ L p}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
