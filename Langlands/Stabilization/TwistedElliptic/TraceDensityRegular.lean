import Langlands.Global.LocalModularCharacter.IdentityChart

/-! # Parameters at the identity with their algebraic differential -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Metric
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup
  chartLieKernelCommGroup chartLieKernelModule

variable {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [IsAffineHom G.X.hom]
  (K : Type u) [NontriviallyNormedField K] [Algebra F K]

local instance (priority := high) kernelAddCommMonoid :
    AddCommMonoid (Additive (lieKernel G K)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup G)).toAddCommMonoid

/-- Parameters with a linear identification of their tangent vectors with
the algebraic Lie kernel, detected by all regular functions. -/
structure RegularParameters (d : ℕ) where
  param : (Fin d → K) → Lie.AffinePoints G K
  origin : param 0 = 1
  radius : ℝ
  positive : 0 < radius
  chart : IsOpenEmbedding (fun x : ball (0 : Fin d → K) radius => param x.val)
  tangent : (Fin d → K) ≃ₗ[K] Additive (lieKernel G K)
  strict : ∀ a : AffineCoordinateRing F G.X, ∃ L : (Fin d → K) →L[K] K,
    HasStrictFDerivAt (familyValue G param a) L 0 ∧
    ∀ v, L v = (G.affinePointEvaluation (CommAlgCat.of F (DualNumber K))
      (tangent v).toMul.val a).snd

variable [LocallyOfFiniteType G.X.hom] [CompleteSpace K]

private theorem restrict_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (ho : IsOpen s) (hs : s ⊆ e.source) :
    IsOpenEmbedding (fun x : s => e x.val) :=
  e.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion hs (ho.preimage continuous_subtype_val))

theorem exists_regularParameters (hG : Smooth G.X.hom) :
    ∃ d, Nonempty (RegularParameters G K d) := by
  let e := G.affinePointsAlgebraHomeomorph (CommAlgCat.of F K)
  obtain ⟨d, φ₀, n, c, R, R', hp, hp0, hR, hφ, hreg, hinj⟩ :=
    exists_regularChart G.X hG (K := K) (e 1)
  let φ : OpenPartialHomeomorph (Lie.AffinePoints G K) (Fin d → K) := e.transOpenPartialHomeomorph φ₀
  have hev (x : Lie.AffinePoints G K) (a : AffineCoordinateRing F G.X) :
      e x a = G.affinePointEvaluation (CommAlgCat.of F K) x a :=
    G.affinePointsAlgebraHomeomorph_apply _ x a
  have h1 : 1 ∈ φ.source := hp
  have h0 : φ 1 = 0 := hp0
  have ht : 0 ∈ φ.target := h0 ▸ φ.map_source h1
  have ho : φ.symm 0 = 1 := by rw [← h0, φ.left_inv h1]
  have hf : IsRegularFamily G (strictDiffSubalgebra F K (0 : Fin d → K)) φ.symm := by
    intro a
    obtain ⟨L, hL⟩ := hreg a
    have he : familyValue G φ.symm a = fun s => φ₀.symm s a := by
      funext s
      change G.affinePointEvaluation (CommAlgCat.of F K) (φ.symm s) a = _
      rw [← hev, show e (φ.symm s) = φ₀.symm s from e.apply_symm_apply _]
    refine ⟨L, ?_⟩
    rw [he]
    exact hL
  have hψ := hasStrictFDerivAt_chart_comp G φ c (R := R) (R' := R')
    (by simpa only [hev] using hR)
    (fun x hx => by
      have h := hφ (e x) hx
      simp only [hev] at h
      exact h)
    hf ho ((φ.continuousAt_symm ht).preimage_mem_nhds (by rw [ho]; exact φ.open_source.mem_nhds h1))
  have hψid := hψ.hasFDerivAt.unique
    ((hasFDerivAt_id (0 : Fin d → K)).congr_of_eventuallyEq (φ.eventually_right_inverse ht))
  let t : (Fin d → K) → Additive (lieKernel G K) := fun v =>
    Additive.ofMul ⟨familyTangent G 0 v φ.symm hf, by
      show Lie.reduction G _ = 1
      rw [reduction_familyTangent, ho]⟩
  let κ : Additive (lieKernel G K) →ₗ[K] (Fin d → K) :=
    R'.toLinearMap ∘ₗ kernelCoordinateMap G c
  have hκ : Function.Injective κ := by
    refine injective_kernelCoordinateMap G c R'.toLinearMap ?_
    intro D hD hD'
    exact hinj D (by simpa only [hev] using hD) hD'
  have hκt (v : Fin d → K) : κ (t v) = v := by
    have hv : kernelCoordinateMap G c (t v) =
        fun j => fderiv K (familyValue G φ.symm (c j)) 0 v := by
      funext j
      rw [kernelCoordinateMap_apply]
      change (G.affinePointEvaluation (CommAlgCat.of F (DualNumber K))
        (familyTangent G 0 v φ.symm hf) (c j)).snd = _
      rw [affinePointEvaluation_familyTangent]
      simp
    change R' (kernelCoordinateMap G c (t v)) = v
    rw [hv]
    exact DFunLike.congr_fun hψid v
  let E := LinearEquiv.ofBijective κ ⟨hκ, fun v => ⟨t v, hκt v⟩⟩
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (φ.open_target.mem_nhds ht)
  refine ⟨d, ⟨φ.symm, ho, r, hr, ?_, E.symm, ?_⟩⟩
  · exact restrict_open φ.symm isOpen_ball hs
  · intro a
    obtain ⟨L, hL⟩ := hf a
    refine ⟨L, hL, fun v => ?_⟩
    have he : E.symm v = t v := E.symm_apply_eq.mpr (hκt v).symm
    rw [he]
    change L v = (G.affinePointEvaluation (CommAlgCat.of F (DualNumber K))
      (familyTangent G 0 v φ.symm hf) a).snd
    rw [affinePointEvaluation_familyTangent, hL.hasFDerivAt.fderiv]
    simp

end Langlands.Stabilization.TwistedElliptic.TraceDensity
