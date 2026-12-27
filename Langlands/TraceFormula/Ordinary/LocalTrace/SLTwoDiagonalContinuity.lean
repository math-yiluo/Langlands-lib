import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalDescent
import Langlands.TraceFormula.Ordinary.LocalTrace.PairDensity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Completeness

/-! Continuity of both diagonal torus expansions in the Schwartz topology. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.HarishChandraSchwartz Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F) {Z : Subgroup (normOne F)}
  {ζ : π.central Z →* Circle}

local notation "M" => (diagonal F ⧸ π.central Z)
local notation "Q" => (normOne F ⧸ Z)
local notation "η" => (ζ.comp (π.includeCentral Z))
local notation "N" => (Unit → ℤ)
local notation "E" => π.Schwartz ζ

/-- The second Schwartz seminorm restricted to central tests. -/
def size (f : E) : ℝ := (nu (fun _ => 1) π.length 2 f).toReal

omit [LocallyCompactSpace F] in
theorem continuous_size : Continuous (π.size (ζ := ζ)) := by
  have h : Continuous (CentralSchwartz.toSpace (Ξ := fun _ => 1) (σ := π.length) (ζ := ζ)) :=
    CentralSchwartz.continuous_toSpace
  unfold size
  simpa only [Function.comp_def, Space.seminorm_apply, CentralSchwartz.coe_toSpace] using
    (Space.continuous_seminorm (Ξ := fun _ => 1) (σ := π.length) 2).comp h

omit [LocallyCompactSpace F] in
@[simp] theorem size_zero : π.size (0 : E) = 0 := by simp [size]

omit [LocallyCompactSpace F] in
theorem size_nonneg (f : E) : 0 ≤ π.size f := ENNReal.toReal_nonneg

private def decay (n : N) : ℝ := ((1 + |(n () : ℝ)|) ^ 2)⁻¹

private theorem norm_point_le (f : E) (n : N) (u : normOne F) :
    ‖f (π.point (n ()) u)‖ ≤ π.size f := by
  refine (π.schwartz_bound f (n ()) u).trans (mul_le_of_le_one_right (π.size_nonneg f) ?_)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))

private theorem norm_orbital_point_le (f g : E) (n : N) (q : Q) :
    ‖π.orbital f g (π.classPoint Z n q)‖ ≤ (π.size f * π.size g) * decay n := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [π.classPoint_mk, π.orbital_mk, norm_mul, RCLike.norm_conj, mul_assoc]
  exact mul_le_mul (π.norm_point_le f n u) (π.schwartz_bound g (n ()) u)
    (norm_nonneg _) (π.size_nonneg f)

private theorem orbital_diff (p r : E × E) (x : M) :
    π.orbital p.1 p.2 x - π.orbital r.1 r.2 x =
      π.orbital (p.1 - r.1) p.2 x + π.orbital r.1 (p.2 - r.2) x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  simp only [π.orbital_mk, CentralSchwartz.coe_sub, Pi.sub_apply, map_sub]
  ring

variable [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ]

omit [LocallyCompactSpace F] in
private theorem integrable_decay :
    Integrable (fun x => decay (π.classOrder Z x)) (π.diagonalMeasure Z μ) := by
  have hc : Continuous (fun x => decay (π.classOrder Z x)) :=
    (continuous_of_discreteTopology (f := decay)).comp (π.continuous_classOrder Z)
  unfold diagonalMeasure
  apply integrable_sum_measure
  · intro n
    rw [integrable_map_measure hc.aestronglyMeasurable
      (π.continuous_classPoint Z n).measurable.aemeasurable]
    simp only [Function.comp_def, π.classOrder_point]
    exact integrable_const _
  · have hs : Summable decay := by
      unfold decay
      simpa using (summable_prod_one_add_abs_sq_inv (J := Unit))
    refine hs.norm.congr fun n => ?_
    rw [integral_map (π.continuous_classPoint Z n).measurable.aemeasurable hc.norm.aestronglyMeasurable]
    simp [π.classOrder_point]

theorem continuousDensity_orbital :
    ContinuousDensity (π.diagonalMeasure Z μ) (fun p : E × E => π.orbital p.1 p.2) := by
  refine ContinuousDensity.of_majorant (π.integrable_decay μ)
    (fun p => (π.orbital p.1 p.2).continuous.aestronglyMeasurable) ?_
    (fun p r => π.size (p.1 - r.1) * π.size p.2 + π.size r.1 * π.size (p.2 - r.2)) ?_ ?_ ?_
  · funext x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    simp [π.orbital_mk]
  · intro r
    have h := π.continuous_size (ζ := ζ)
    exact (((h.comp (continuous_fst.sub continuous_const)).mul (h.comp continuous_snd)).add
      (continuous_const.mul (h.comp (continuous_snd.sub continuous_const)))).continuousAt
  · intro p
    simp
  · intro p r
    filter_upwards with x
    obtain ⟨n, q, rfl⟩ := π.classPoint_surjective Z x
    rw [π.orbital_diff, π.classOrder_point, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (π.norm_orbital_point_le _ _ n q)
      (π.norm_orbital_point_le _ _ n q))

section Distribution

variable [μ.IsMulLeftInvariant] [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]

theorem continuous_distribution : Continuous (fun p : E × E => π.distribution p.1 p.2 μ) := by
  simp only [π.distribution_eq]
  exact (π.continuousDensity_orbital (ζ := ζ) μ).continuous_integral

theorem distribution_unique {ω : Hecke.SmoothUnitaryCharacter (π.central Z)}
    (J : π.Schwartz ω.toMonoidHom × π.Schwartz ω.toMonoidHom → ℂ) (hc : Continuous J)
    (h : ∀ f g, J (π.heckeInclusion f, π.heckeInclusion g) =
      π.distribution (π.heckeInclusion f) (π.heckeInclusion g) μ) :
    J = fun p => π.distribution p.1 p.2 μ := by
  have hd := π.hecke_dense (ω := ω)
  exact (hd.prodMap hd).equalizer hc (π.continuous_distribution μ) (funext fun p => h p.1 p.2)

end Distribution

local notation "P" => CompactTorus.Param Z η × (Unit → Circle)

/-- The linear character transform in orbit coordinates. -/
def orbitTransform (ζ : π.central Z →* Circle) :
    π.Schwartz ζ →ₗ[ℂ] (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle) → ℂ) where
  toFun f p := π.transform ζ μ f (π.characters Z (ζ.comp (π.includeCentral Z)) p)
  map_add' f g := by funext p; simp
  map_smul' c f := by funext p; simp

theorem continuous_orbitTransform (f : E) : Continuous (π.orbitTransform μ ζ f) := by
  apply continuous_prod_of_discrete_left.mpr
  intro τ
  change Continuous (fun z => π.character f μ (π.characters Z η (τ, z)))
  simp only [π.character_eq]
  exact LatticeTorus.continuous_transform _ _ _

variable [μ.IsMulLeftInvariant] [μ.WeaklyRegular]
  [MeasurableSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]
  [BorelSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem continuousDensity_spectral (hZ : IsClosed (Z : Set (normOne F))) (hζ : Continuous ζ) :
    ContinuousDensity (LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν)
      (fun p : E × E => fun t => π.spectral p.1 p.2 μ t.1 t.2) := by
  let _ : MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F))) := ⊤
  let ρ := LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν
  have h (f : E) := π.distribution_spectral f f μ ν hZ hζ
  have hc : Continuous (fun f : E => ∫ p, π.spectral f f μ p.1 p.2 ∂ρ) := by
    have hd := (π.continuous_distribution (ζ := ζ) μ).comp
      (show Continuous (fun f : E => (f, f)) from continuous_id.prodMk continuous_id)
    exact hd.congr fun f => (h f).2
  exact ContinuousDensity.of_pair ρ (π.orbitTransform μ ζ)
    (fun f => (π.continuous_orbitTransform μ f).aestronglyMeasurable)
    (fun f => (h f).1) hc.continuousAt

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
