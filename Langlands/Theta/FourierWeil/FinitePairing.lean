import Langlands.Theta.FourierWeil.FiniteMeasure
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Analysis.Normed.Ring.Finite

/-! # The pairing of the two Lagrangian quotients and its dual mass -/

noncomputable section

namespace Langlands

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {L M : Submodule k V}

namespace Witt

/-- The quotient of the first subspace by its intersection with the second. -/
abbrev lagQuot (L M : Submodule k V) := L ⧸ M.comap L.subtype

/-- Pairing of the Lagrangian quotients, with the first argument in `L`. -/
def lagPair (hL : IsLagrangian η L) (hM : IsLagrangian η M) :
    lagQuot L M →ₗ[k] lagQuot M L →ₗ[k] k :=
  LinearMap.liftQ₂ _ _ (η.compl₁₂ L.subtype M.subtype)
    (by
      intro x hx
      exact LinearMap.ext (fun y => hM.pair_eq_zero hx y.property))
    (by
      intro y hy
      exact LinearMap.ext (fun x => hL.pair_eq_zero x.property hy))

@[simp] theorem lagPair_mk (hL : IsLagrangian η L) (hM : IsLagrangian η M) (x : L) (y : M) :
    lagPair hL hM (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = η x y := rfl

theorem lagPair_perfect [FiniteDimensional k V] (ha : η.IsAlt) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) : (lagPair hL hM).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := (M.comap L.subtype).mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change a.val ∈ M
    rw [← show M.orthogonalBilin η = M from hM]
    intro y hy
    rw [← ha.neg_eq a y, show η a y = 0 from DFunLike.congr_fun hx (Submodule.Quotient.mk (⟨y, hy⟩ : M)), neg_zero]
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨b, rfl⟩ := (L.comap M.subtype).mkQ_surjective y
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change b.val ∈ L
    rw [← show L.orthogonalBilin η = L from hL]
    intro x hx
    exact DFunLike.congr_fun hy (Submodule.Quotient.mk (⟨x, hx⟩ : L))

/-- The map `g_{M,L}` to the dual of `M/(M ∩ L)` in Appendix A.4. -/
def lagDual [FiniteDimensional k V] (ha : η.IsAlt) (hL : IsLagrangian η L) (hM : IsLagrangian η M) :
    lagQuot L M ≃ₗ[k] Module.Dual k (lagQuot M L) :=
  have := lagPair_perfect ha hL hM
  (lagPair hL hM).toPerfPair

@[simp] theorem lagDual_mk [FiniteDimensional k V] (ha : η.IsAlt) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (x : L) (y : M) :
    lagDual ha hL hM (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = η x y := rfl

end Witt

namespace Theta.FourierWeil

open Witt HeisenbergGroup HarmonicAnalysis MeasureTheory

variable [Finite k] {ψ : AddChar k ℂ}

omit [Finite k] in
private theorem eq_zero_of_orthogonal {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] (hψ : ψ ≠ 1) {B : X →ₗ[k] Y →ₗ[k] k} (h : B.IsPerfPair)
    {x : X} (hx : ∀ y, ψ (B x y) = 1) : x = 0 := by
  apply h.bijective_left.injective
  ext y
  rw [map_zero, LinearMap.zero_apply]
  by_contra he
  apply hψ
  ext t
  have e := hx ((t / B x y) • y)
  simpa [div_mul_cancel₀ t he] using e

theorem perfect_finite_pair {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Finite X] [Finite Y] [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] [DiscreteTopology Y] (hψ : ψ ≠ 1) {B : X →ₗ[k] Y →ₗ[k] k}
    (h : B.IsPerfPair) : IsPerfectBicharacter (fun x y => ψ (B x y)) where
  map_add_left x x' y := by rw [map_add, LinearMap.add_apply, AddChar.map_add_eq_mul]
  map_add_right x y y' := by rw [map_add, AddChar.map_add_eq_mul]
  norm_eq_one _ _ := ψ.norm_apply _
  isLocallyConstant _ := isOpen_discrete _
  small_left _ hU := ⟨Set.univ, (Set.toFinite _).isCompact, fun y hy => by
    rw [eq_zero_of_orthogonal hψ h.flip (x := y) (fun x => hy x trivial)]
    exact mem_of_mem_nhds hU⟩
  big_left _ _ := ⟨Set.univ, (Set.toFinite _).isCompact, fun _ _ => trivial⟩
  small_right _ hU := ⟨Set.univ, (Set.toFinite _).isCompact, fun x hx => by
    rw [eq_zero_of_orthogonal hψ h (x := x) (fun y => hx y trivial)]
    exact mem_of_mem_nhds hU⟩
  big_right _ _ := ⟨Set.univ, (Set.toFinite _).isCompact, fun _ _ => trivial⟩

variable [Finite V] [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V]
  [DiscreteMeasurableSpace V]

local instance finiteLagQuot (L M : Submodule k V) : Finite (lagQuot L M) :=
  Finite.of_surjective _ (M.comap L.subtype).mkQ_surjective

local instance discreteLagQuot (L M : Submodule k V) : DiscreteTopology (lagQuot L M) :=
  discreteTopology_iff_isOpen_singleton.mpr fun x =>
    isOpen_discrete ((M.comap L.subtype).mkQ ⁻¹' {x})

theorem lagPair_dual_mass (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (μ : Measure (lagQuot M L)) [μ.IsAddHaarMeasure] :
    (pairingDualMeasure μ (fun y x => ψ (lagPair hL hM x y))).real {0} =
      1 / ((Nat.card (lagQuot M L) : ℝ) * μ.real {0}) := by
  have hcard : Nat.card (lagQuot L M) = Nat.card (lagQuot M L) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(L ⊓ M)))
    change Nat.card (L ⧸ M.comap L.subtype) * _ = Nat.card (M ⧸ L.comap M.subtype) * _
    rw [← card_target, inf_comm, ← card_target, lagrangian_card ha hL hM]
  rw [← hcard]
  exact finite_dual_mass (perfect_finite_pair hψ (lagPair_perfect ha hL hM).flip) μ

variable [Invertible (2 : k)]

/-- The density of (A.8.1) with the dual measure on the opposite quotient. -/
theorem measuredFourier_dual (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (μ : Measure (lagQuot M L)) [μ.IsAddHaarMeasure]
    (ν : Measure (lagQuot L M)) [ν.IsAddHaarMeasure]
    {v y a b : ℝ} (hy : 0 < y) (h₁ : 0 < a) (h₂ : 0 < b)
    (e₁ : y * ν.real {0} * a = v) (e₂ : y * μ.real {0} * b = v)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    (measuredFourier ha ψ hM L a b f).val z =
      (Real.sqrt ((pairingDualMeasure μ (fun t s => ψ (lagPair hL hM s t))).real {0} /
        ν.real {0}) : ℂ) *
      lagrangianIntertwiner ha (fun _ hx _ hy => hM.pair_eq_zero hx hy) μ f z := by
  have hc : 0 < ν.real {0} := ENNReal.toReal_pos
    (IsOpen.measure_pos ν (isOpen_discrete _) (Set.singleton_nonempty _)).ne' (measure_ne_top ν _)
  have hd : 0 < μ.real {0} := ENNReal.toReal_pos
    (IsOpen.measure_pos μ (isOpen_discrete _) (Set.singleton_nonempty _)).ne' (measure_ne_top μ _)
  rw [lagPair_dual_mass ha hψ hL hM, measuredFourier_integral ha hM hy h₁ h₂ hc hd e₁ e₂,
    ← invariant_eq_count μ]

end Theta.FourierWeil
end Langlands
