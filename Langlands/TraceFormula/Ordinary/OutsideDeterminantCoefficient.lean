import Langlands.TraceFormula.Ordinary.OutsideDeterminantLimit

/-! # Canonical continuation of the outside determinant coefficient -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ}

namespace OutsideSplitting
variable {X : Type*} [TopologicalSpace X]

/-- Approach the base parameter generically after taking the chamber limit. -/
def genericCoefficient (R : Finset E) (a : Submodule ℝ E) (c : X → Family a) (x : X) : ℂ :=
  limUnder (𝓝 x ⊓ residual X) (fun y => coefficient R a (c y))

theorem genericCoefficient_eq [BaireSpace X] {g : X → ℂ} {c : X → Family a}
    (hg : Continuous g) (he : ∀ᶠ y in residual X, Tendsto
      (fun u : a => cM R a (c y) (innerSL ℝ u)) (approach R a) (𝓝 (g y))) :
    genericCoefficient R a c = g := by
  funext x
  have : (𝓝 x ⊓ residual X).NeBot := inf_neBot_iff_frequently_right.mpr fun {_} h =>
    mem_closure_iff_frequently.mp (dense_of_mem_residual h x)
  have eq : g =ᶠ[𝓝 x ⊓ residual X] fun y => coefficient R a (c y) :=
    (he.mono fun _ hy => hy.limUnder_eq.symm).filter_mono inf_le_right
  exact (((hg.tendsto x).mono_left inf_le_left).congr' eq).limUnder_eq

end OutsideSplitting

namespace OutsideRatios
open OutsideSplitting OutsideEstimate Chamber

theorem Chamber.regular_weights (hP : P ∈ parabolics R a) (hk : ∀ β, 0 < k β)
    (f : a → PartialL) (L : Submodule ℝ E) :
    ∀ᶠ x : ↥(a ⊓ Lᗮ) in residual _, ∀ w ∈ activeWeights (P.image (scaledRoot a k)) L,
      ⟪(w : E), (x : E)⟫ ∈ (f w).domain := by
  refine (eventually_all_finset _).mpr fun w hw => ?_
  obtain ⟨hm, hL⟩ := Finset.mem_filter.mp hw
  have hn : w ≠ 0 := by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hm
    exact smul_ne_zero (hk β).ne' (chamber_root hP hβ).2
  let φ := (innerSL ℝ (w : E)).comp (a ⊓ Lᗮ).subtypeL
  have ho : IsOpenMap φ := by
    apply φ.isOpenMap
    let v : ↥(a ⊓ Lᗮ) := ⟨w, w.property, hL⟩
    have hv : φ v ≠ 0 := (real_inner_self_pos.mpr hn).ne'
    exact fun t => ⟨(t / φ v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  exact residual_of_dense_open ((f w).open_domain.preimage φ.continuous)
    ((f w).dense_domain.preimage ho)

namespace Satake
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}

/-- Outside coefficient from ordered Euler determinants, including at singular parameters. -/
def determinantCoefficient {W : Finset a} {D : W → Weight U}
    (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ChamberRadicals R k L D p) : ↥(a ⊓ Lᗮ) → ℂ :=
  genericCoefficient (subsystem R L) a (determinantFamily Z hi N)

variable [MeasurableSpace E] [BorelSpace E] {D : ↥(P.image (scaledRoot a k)) → Weight U}

theorem determinantCoefficient_eq (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p)
    (hL : L ∈ leviSpaces R a) (hs : StarCompatible D p) (hu : Unitary p)
    (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ChamberRadicals R k L D p) :
    determinantCoefficient Z hi N = distinct R hk D p hp L := by
  apply genericCoefficient_eq (distinct_estimate hR ha hP hk hp hL).1.continuous
  exact (regular_weights hP hk hp.choose L).mono fun _ hx =>
    determinant_limit hR ha hP hk hp hL hp.choose_spec.1 hs hu Z hi N hx

theorem determinantCoefficient_estimate (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p)
    (hL : L ∈ leviSpaces R a) (hs : StarCompatible D p) (hu : Unitary p)
    (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ChamberRadicals R k L D p) : AnalyticEstimate (determinantCoefficient Z hi N) := by
  rw [determinantCoefficient_eq hR ha hP hk hp hL hs hu]
  exact distinct_estimate hR ha hP hk hp hL

end Satake
end OutsideRatios
end Langlands.TraceFormula.Ordinary
