import Langlands.Stabilization.TwistedElliptic.GaugeModelFactor
import Langlands.Global.IntegralModelComparison

/-! # Integral slices of a compact adelic neighbourhood -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints IntegralModelCompletions

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

private theorem eventually_ofPlace_mem {U : Set (AdelicGroupPoints F G)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ x : PlaceGroupPoints F G (.inr v),
      x ∈ FiniteTypeIntegralFamily.subgroup F G v → ofPlace F G (.inr v) x ∈ U := by
  classical
  let C : ∀ p, Subgroup (PlaceGroupPoints F G p)
    | .inl _ => ⊤
    | .inr v => FiniteTypeIntegralFamily.subgroup F G v
  have hC : ∀ a : Γ(G.X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite,
      ∀ x ∈ C (.inr v), G.affinePointEvaluation (placeCompletion F (.inr v)) x a ∈
        v.adicCompletionIntegers F := fun a => FiniteTypeIntegralFamily.eventually_uniform_integral F G a
  have hx (v : FinitePlace F) : ∃ x : C (.inr v),
      ofPlace F G (.inr v) x.val ∈ U → ∀ y ∈ C (.inr v), ofPlace F G (.inr v) y ∈ U := by
    by_cases h : ∀ y ∈ C (.inr v), ofPlace F G (.inr v) y ∈ U
    · exact ⟨1, fun _ => h⟩
    push Not at h
    obtain ⟨y, hy, hy'⟩ := h
    exact ⟨⟨y, hy⟩, fun h => (hy' h).elim⟩
  choose x hx using hx
  let w : FinitePlace F → ∀ p, C p := fun v => Pi.mulSingle (.inr v) (x v)
  have hw : Tendsto w cofinite (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun p => tendsto_const_nhds.congr' ?_
    have hi : ∀ᶠ j : Place F in cofinite, j ≠ p := by simp
    filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually hi] with v hv
    simp [w, Pi.mulSingle_eq_of_ne hv.symm]
  let g : (∀ p, C p) → AdelicGroupPoints F G := fun k =>
    glue F G (fun i => k i) (fun a => (hC a).mono fun v h => h _ (k (.inr v)).property)
  have hg : Continuous g := continuous_glue_subtype F G (fun i => C i) hC
  have h1 : g 1 = 1 := by
    refine ext_atPlace F G fun i => ?_
    unfold g
    rw [atPlace_glue, map_one]
    rfl
  have ht := hg.continuousAt.tendsto.comp hw
  rw [h1] at ht
  filter_upwards [ht hU] with v hv
  apply hx v
  have he : (g ∘ w) v = ofPlace F G (.inr v) (x v).val := by
    refine ext_atPlace F G fun i => ?_
    simp only [Function.comp_apply, g, atPlace_glue]
    by_cases hi : i = .inr v
    · subst i
      rw [atPlace_ofPlace_same]
      simp [w]
    · rw [atPlace_ofPlace_of_ne _ _ _ _ hi]
      simp [w, Pi.mulSingle_eq_of_ne hi]
  exact he ▸ hv

variable (S : Finset (FinitePlace F)) (M : IntegralModel ((S : Set (FinitePlace F)).integer F) F G)

omit [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem eventually_atPlace_integral {U : Set (AdelicGroupPoints F G)} (hU : IsCompact U) :
    ∀ᶠ v in cofinite, ∀ h : v ∉ S, ∀ x ∈ U, atPlace F G (.inr v) x ∈ subgroup F S ⟨v,h⟩ M := by
  have ha (b : AffineCoordinateRing ((S : Set (FinitePlace F)).integer F) M.group.X) :=
    HeckeFunctionalEquation.eventually_integral_on_isCompact
      (hU.image (G.continuous_affinePointEvaluation (CommAlgCat.of F (Adeles F))
        (M.genericCoordinate b)))
  filter_upwards [(eventually_all_finset
    (integralPointTestSet ((S : Set (FinitePlace F)).integer F) M.group.X)).mpr
      (fun b _ => ha b)] with v hv h x hx
  apply (mem_subgroup_iff_testSet F S ⟨v,h⟩ M _).mpr
  intro b hb
  change G.affinePointEvaluation (placeCompletion F (.inr v)) (atPlace F G (.inr v) x)
    (M.genericCoordinate b) ∈ v.adicCompletionIntegers F
  rw [atPlace_evaluation, adeleProjection_inr]
  exact hv b hb _ ⟨x, hx, rfl⟩

/-- For a compact identity neighbourhood its one-place slices are the model
subgroups at all but finitely many places. -/
theorem eventually_integral_slices {U : Set (AdelicGroupPoints F G)} (hU : IsCompact U)
    (hu : U ∈ 𝓝 1) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ h : v ∉ S,
      (Subtype.val ⁻¹' U : Set (atOnly (⊤ : Subgroup (AdelicGroupPoints F G)) (.inr v))) =
        topSliceEquiv (A := G) (.inr v) ''
          (subgroup F S ⟨v,h⟩ M : Set (G.affinePoints (CommAlgCat.of F (FiniteCompletion F v)))) := by
  filter_upwards [eventually_atPlace_integral S M hU, eventually_ofPlace_mem hu,
    IntegralModelCompletions.eventually_subgroup_eq F S M] with v hv hw he h
  ext y
  obtain ⟨x, rfl⟩ := (topSliceEquiv (A := G) (.inr v)).surjective y
  constructor
  · intro hx
    have hx' := hv h _ hx
    rw [atPlace_topSliceEquiv] at hx'
    exact ⟨x, hx', rfl⟩
  · rintro ⟨z, hz, heq⟩
    rw [← heq]
    apply hw z
    rw [he h]
    exact hz

end Langlands.Stabilization.TwistedElliptic.TraceDensity
