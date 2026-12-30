import Langlands.TraceFormula.Ordinary.OutsideKernelNorm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.RepresentationTheory.Basic

/-! # The right action in the compact picture of scalar induction -/

noncomputable section

open MeasureTheory Set

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] (I : IwasawaChart G M) (w : C(M, ℂ))

/-- Right translation preserves the covariance equations. -/
def shift (g : G) : sections I w →ₗ[ℂ] sections I w :=
  ((rightShift g).comp (sections I w).subtype).codRestrict _ fun φ =>
    rightShift_covariant I w g φ.val φ.property

/-- Restriction of the translated function to the compact subgroup. -/
def orbit (φ : C(G, ℂ)) (g : G) : C(I.K, ℂ) :=
  (rightShift g φ).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem continuous_orbit (φ : C(G, ℂ)) : Continuous (orbit I φ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : G × I.K => φ (p.2.val * p.1)
  fun_prop

variable [MeasurableSpace G] [BorelSpace G] (dk : Measure I.K) [IsFiniteMeasure dk]

/-- View a continuous covariant function as a vector of the compact picture. -/
def embedSection : sections I w →ₗ[ℂ] picture I w dk :=
  ((restrictSection I dk).comp (sections I w).subtype).codRestrict _ fun φ =>
    mem_picture I w dk φ.val φ.property

omit [IsTopologicalGroup G] in
theorem dense_embedSection : DenseRange (embedSection I w dk) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono (s := ((sections I w).map (restrictSection I dk) : Set (Lp ℂ 2 dk)))
    ?_ x.property
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨embedSection I w dk ⟨φ, hφ⟩, ⟨⟨φ, hφ⟩, rfl⟩, rfl⟩

variable (hn : ∀ g φ, Covariant I w φ →
  ‖restrictSection I dk (rightShift g φ)‖ = ‖restrictSection I dk φ‖)

private theorem extend_shift {E H : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (e : E →ₗ[ℂ] H) (hd : ∀ x, ∀ r > 0, ∃ y, dist x (e y) < r) (s : E →ₗ[ℂ] E)
    (hs : ∀ x, ‖e (s x)‖ = ‖e x‖) :
    ∃ U : H →ₗᵢ[ℂ] H, ∀ x, U (e x) = e (s x) := by
  have hd' : DenseRange e := Metric.denseRange_iff.mpr hd
  exact ⟨(e.comp s).extendOfIsometry hd' hs, LinearMap.extendOfIsometry_eq (e.comp s) hd' hs⟩

include hn in
private theorem exists_translation (g : G) :
    ∃ U : picture I w dk →ₗᵢ[ℂ] picture I w dk, ∀ φ,
      U (embedSection I w dk φ) = embedSection I w dk (shift I w g φ) := by
  refine extend_shift (E := sections I w) (H := picture I w dk)
    (embedSection I w dk) ?_ (shift I w g) ?_
  · intro x r hr
    exact Metric.denseRange_iff.mp (dense_embedSection I w dk) x r hr
  · intro φ
    have he (ψ : sections I w) : ‖embedSection I w dk ψ‖ = ‖restrictSection I dk ψ.val‖ := rfl
    rw [he, he]
    exact hn g φ.val φ.property

/-- Extend the right translates by the norm identity `norm_rightShift`. -/
def translation (g : G) : picture I w dk →ₗᵢ[ℂ] picture I w dk :=
  (exists_translation I w dk hn g).choose

theorem translation_embed (g : G) (φ : sections I w) :
    translation I w dk hn g (embedSection I w dk φ) =
      embedSection I w dk (shift I w g φ) :=
  (exists_translation I w dk hn g).choose_spec φ

theorem translation_one (x : picture I w dk) : translation I w dk hn 1 x = x := by
  refine (dense_embedSection I w dk).induction_on x
    (isClosed_eq (translation I w dk hn 1).continuous continuous_id) fun φ => ?_
  rw [translation_embed]
  apply congrArg (embedSection I w dk)
  apply Subtype.ext
  ext y
  change φ.val (y * 1) = φ.val y
  rw [mul_one]

theorem translation_mul (g h : G) (x : picture I w dk) :
    translation I w dk hn (g * h) x = translation I w dk hn g (translation I w dk hn h x) := by
  refine (dense_embedSection I w dk).induction_on x
    (isClosed_eq (translation I w dk hn (g * h)).continuous
      ((translation I w dk hn g).continuous.comp (translation I w dk hn h).continuous))
    fun φ => ?_
  simp only [translation_embed]
  apply congrArg (embedSection I w dk)
  apply Subtype.ext
  ext y
  change φ.val (y * (g * h)) = φ.val (y * g * h)
  rw [mul_assoc]

/-- The induced representation on the closure of continuous sections in `L²(K)`. -/
def induced : Representation ℂ G (picture I w dk) where
  toFun g := (translation I w dk hn g).toLinearMap
  map_one' := LinearMap.ext (translation_one I w dk hn)
  map_mul' g h := LinearMap.ext (translation_mul I w dk hn g h)

theorem induced_embed (g : G) (φ : sections I w) :
    induced I w dk hn g (embedSection I w dk φ) = embedSection I w dk (shift I w g φ) :=
  translation_embed I w dk hn g φ

theorem norm_induced (g : G) (x : picture I w dk) : ‖induced I w dk hn g x‖ = ‖x‖ :=
  (translation I w dk hn g).norm_map x

theorem continuous_induced_embed (φ : sections I w) :
    Continuous fun g => induced I w dk hn g (embedSection I w dk φ) := by
  simp_rw [induced_embed]
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  exact (ContinuousMap.toLp 2 dk ℂ).continuous.comp (continuous_orbit I φ.val)

/-- Strong continuity follows from uniform approximation of orbits by section orbits. -/
theorem continuous_induced (x : picture I w dk) :
    Continuous fun g => induced I w dk hn g x := by
  refine Metric.continuous_iff'.mpr fun g ε hε => ?_
  obtain ⟨z, hz, φ, rfl⟩ := Metric.dense_iff.mp (dense_embedSection I w dk) x
    (ε / 3) (by positivity)
  have hx : dist (embedSection I w dk φ) x < ε / 3 := hz
  filter_upwards [Metric.continuous_iff'.mp (continuous_induced_embed I w dk hn φ)
    g (ε / 3) (by positivity)] with h hh
  let U := translation I w dk hn
  let v := embedSection I w dk φ
  refine lt_of_le_of_lt (dist_triangle4 (U h x) (U h v) (U g v) (U g x)) ?_
  rw [(U h).dist_map, (U g).dist_map, dist_comm x v]
  change dist (U h v) (U g v) < ε / 3 at hh
  change dist v x < ε / 3 at hx
  linarith

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
