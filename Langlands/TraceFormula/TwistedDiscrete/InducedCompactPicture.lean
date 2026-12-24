import Langlands.TraceFormula.TwistedDiscrete.IwasawaLeviSection
import Langlands.Analysis.InnerProductGraphExtension

/-! # The isometric compact picture of the weighted induced space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 120000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

open Langlands.Analysis Set

private theorem isometry_of_dense_graph {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (S : Set (H × H'))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ⟪x.2, y.2⟫_ℂ = ⟪x.1, y.1⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Prod.fst '' S) : Set H)) :
    ∃ T : H →ₗᵢ[ℂ] H', ∀ s ∈ S, T s.1 = s.2 := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_of_inner_eq S hS
  have hspan : ∀ x ∈ Submodule.span ℂ (Prod.fst '' S), (x, T x) ∈ Submodule.span ℂ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, ha, rfl⟩ := hx
      rw [hT _ ha]
      exact Submodule.subset_span ha
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hn : ∀ x, ‖T x‖ = ‖x‖ := by
    intro x
    refine closure_minimal (s := (Submodule.span ℂ (Prod.fst '' S) : Set H)) ?_
      (isClosed_eq T.continuous.norm continuous_norm) (hd x)
    intro y hy
    have h : ⟪T y, T y⟫_ℂ = ⟪y, y⟫_ℂ :=
      inner_snd_eq_inner_fst_of_mem_span hS (hspan y hy) (hspan y hy)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg (T y)) (norm_nonneg y)).mp (by exact_mod_cast h)
  exact ⟨⟨T.toLinearMap, hn⟩, hT⟩

private theorem inner_scaled {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {C : ℝ} (hC : 0 < C) (x y : H) :
    ⟪(Real.sqrt C : ℂ) • x, (Real.sqrt C : ℂ) • y⟫_ℂ = (C : ℂ) * ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hC.le]

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "W" => inducedHilbertSpace D.K X.hK.isCompact D.rho D.hsmooth D.hcalc
  X.p X.iU X.l X.μM X.e X.β
private local instance compact_K : CompactSpace D.K := isCompact_iff_compactSpace.mp D.hmax.1
private local instance second_K : SecondCountableTopology D.K :=
  inferInstanceAs (SecondCountableTopology (D.K : Set A))

/-- Any submodule containing the classes of inducing forms is dense in
the weighted induced Hilbert space. -/
theorem dense_of_inducing_forms (B : Submodule ℂ X.Space)
    (he : ∀ {φ x}, X.IsForm φ → X.Represents x φ → x ∈ B) : Dense (B : Set X.Space) := by
  let S := {u : Lp ℂ 2 X.measure | ∃ φ, X.IsForm φ ∧
    ⇑u =ᵐ[X.measure] inducedRestriction D.K X.p X.l φ}
  have hle : Submodule.span ℂ S ≤ B.map (W).subtype := by
    apply Submodule.span_le.mpr
    rintro u ⟨φ, hφ, hu⟩
    have h : u ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hu⟩)
    exact ⟨⟨u, h⟩, he hφ hu, rfl⟩
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have hsub : (Submodule.span ℂ S : Set (Lp ℂ 2 X.measure)) ⊆ Subtype.val '' (B : Set X.Space) := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := hle hu
    exact ⟨b, hb, rfl⟩
  exact closure_mono hsub x.property

variable (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F M)))
  (hV : ∀ {φ : AdelicGroupPoints F G → ℂ}, ∀ hφ : X.IsForm φ, ∀ k : D.K, X.leviSection hφ k ∈ V)
local instance compact_either : SecondCountableTopologyEither D.K V := ⟨Or.inl (by infer_instance)⟩

/-- The compact-picture section with values in any Levi subspace containing
all the normalized restrictions. -/
def compactSection {φ : A → ℂ} (hφ : X.IsForm φ) : C(D.K, V) :=
  ⟨fun k => ⟨X.leviSection hφ k, hV hφ k⟩, (X.continuous_leviSection hφ).subtype_mk _⟩

theorem inner_compactSection {φ ψ : A → ℂ} (hφ : X.IsForm φ) (hψ : X.IsForm ψ) :
    ⟪ContinuousMap.toLp 2 dk ℂ (X.compactSection V hV hφ),
      ContinuousMap.toLp 2 dk ℂ (X.compactSection V hV hψ)⟫_ℂ =
      ∫ k, ⟪X.leviSection hφ k, X.leviSection hψ k⟫_ℂ ∂dk := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) («μ» := dk) (𝕜 := ℂ) (X.compactSection V hV hφ),
    ContinuousMap.coeFn_toLp (p := 2) («μ» := dk) (𝕜 := ℂ) (X.compactSection V hV hψ)] with k hx hy
  rw [hx, hy]
  rfl

/-- Isometric realization on the compact group for a complete Levi subspace
containing the compact sections. The same scalar fixes the normalization
of all translated matrix coefficients. -/
theorem exists_compactPicture [CompleteSpace V] :
    ∃ C : ℝ, 0 < C ∧ (∃ J : X.Space →ₗᵢ[ℂ] Lp V 2 dk,
      ∀ {φ : A → ℂ} {x : X.Space} (hφ : X.IsForm φ), X.Represents x φ →
        J x = (Real.sqrt C : ℂ) • ContinuousMap.toLp 2 dk ℂ (X.compactSection V hV hφ)) ∧
      ∀ {φ ψ : A → ℂ} (hφ : X.IsForm φ) (hψ : X.IsForm ψ) (a b : A) (x y : X.Space),
        X.Represents x (fun g => φ (g * a)) → X.Represents y (fun g => ψ (g * b)) →
        ⟪x, y⟫_ℂ = (C : ℂ) * ∫ k : D.K, ⟪X.leviAt hφ (k.val * a), X.leviAt hψ (k.val * b)⟫_ℂ ∂dk := by
  obtain ⟨C, hC, h⟩ := X.exists_leviSection_pairing
  refine ⟨C, hC, ?_, fun hφ hψ a b x y hx hy => h hφ hψ a b x y hx hy (fun k => X.leviAt hφ (k.val * a)) (fun k => X.leviAt hψ (k.val * b))
    (fun k => X.leviAt_ae hφ (k.val * a)) (fun k => X.leviAt_ae hψ (k.val * b))⟩
  let s {φ : A → ℂ} (hφ : X.IsForm φ) :=
    (Real.sqrt C : ℂ) • ContinuousMap.toLp 2 dk ℂ (X.compactSection V hV hφ)
  let S := {z : X.Space × Lp V 2 dk | ∃ (φ : A → ℂ) (hφ : X.IsForm φ),
    X.Represents z.1 φ ∧ z.2 = s hφ}
  have hd : Dense (Submodule.span ℂ (Prod.fst '' S) : Set X.Space) := by
    apply X.dense_of_inducing_forms
    intro φ x hφ hx
    exact Submodule.subset_span ⟨(x, s hφ), ⟨φ, hφ, hx, rfl⟩, rfl⟩
  have hs : ∀ x ∈ S, ∀ y ∈ S, ⟪x.2, y.2⟫_ℂ = ⟪x.1, y.1⟫_ℂ := by
    rintro x ⟨φ, hφ, hx, ex⟩ y ⟨ψ, hψ, hy, ey⟩
    rw [ex, ey]
    unfold s
    rw [inner_scaled hC, inner_compactSection]
    symm
    exact h hφ hψ 1 1 x.1 y.1 (by simpa only [mul_one] using hx) (by simpa only [mul_one] using hy)
      (X.leviSection hφ) (X.leviSection hψ) (fun k => by rw [mul_one]; exact X.leviSection_ae hφ k)
      (fun k => by rw [mul_one]; exact X.leviSection_ae hψ k)
  obtain ⟨J, hJ⟩ := isometry_of_dense_graph S hs hd
  exact ⟨J, fun {φ x} hφ hx => hJ (x, s hφ) ⟨φ, hφ, hx, rfl⟩⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
