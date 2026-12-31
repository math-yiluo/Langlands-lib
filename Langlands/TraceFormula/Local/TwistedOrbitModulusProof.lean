import Langlands.TraceFormula.Local.TwistedOrbitModulusStatement
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Representation.CuspidalSupport.RationalNormKernelCentralFiniteIndex
import Langlands.Representation.Plancherel.RationalSmoothCharacterModulus
import Langlands.Representation.Plancherel.RationalSmoothRealDescentProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Character moduli over compact supports in a twisted orbit -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Plancherel
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

namespace TwistedOrbitModulus

section Cycle

variable {A : Type u} [Group A] (σ : A ≃* A) (ω : A →* ℂˣ)

/-- Ordered product of the first `n` iterates of `x`. -/
def cycle : ℕ → A → A
  | 0, _ => 1
  | n + 1, x => x * cycle n (σ x)

theorem cycle_commutes (n : ℕ) (x : A) : cycle σ n (σ x) = σ (cycle σ n x) := by
  induction n generalizing x with
  | zero => simp [cycle]
  | succ n ih => simp only [cycle, map_mul, ih (σ x)]

theorem rotate (n : ℕ) (x : A) : x * cycle σ n (σ x) = cycle σ n x * σ^[n] x := by
  induction n generalizing x with
  | zero => simp [cycle]
  | succ n ih =>
    simp only [cycle, Function.iterate_succ_apply]
    rw [mul_assoc, ih]

theorem cycle_central (n : ℕ) (z : A) (hz : z ∈ Subgroup.center A) :
    cycle σ n z ∈ Subgroup.center A := by
  induction n generalizing z with
  | zero => exact (Subgroup.center A).one_mem
  | succ n ih =>
    refine (Subgroup.center A).mul_mem hz (ih _ (Subgroup.mem_center_iff.mpr ?_))
    intro y
    obtain ⟨x, rfl⟩ := σ.surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]

theorem cycle_fixed (n : ℕ) (z : A) (hz : z ∈ Subgroup.center A) (hn : σ^[n] z = z) :
    σ (cycle σ n z) = cycle σ n z := by
  apply mul_left_cancel (a := z)
  rw [← cycle_commutes, rotate, hn, Subgroup.mem_center_iff.mp hz]

/-- The character of the ordered product is multiplicative even if `A` is not commutative. -/
def orbitChar : ℕ → A →* ℂˣ
  | 0 => 1
  | n + 1 => ω * (orbitChar n).comp σ.toMonoidHom

theorem orbitChar_apply (n : ℕ) (x : A) : orbitChar σ ω n x = ω (cycle σ n x) := by
  induction n generalizing x with
  | zero => simp [cycle, orbitChar]
  | succ n ih =>
    change ω x * orbitChar σ ω n (σ x) = _
    rw [ih, cycle, map_mul]

/-- Product of the characters of all initial segments of length less than `n`. -/
def segments : ℕ → A →* ℂˣ
  | 0 => 1
  | n + 1 => segments n * orbitChar σ ω n

theorem telescope (n : ℕ) (x : A) :
    segments σ ω n (σ x) * ω x ^ n = segments σ ω n x * orbitChar σ ω n x := by
  induction n with
  | zero => simp [segments, orbitChar]
  | succ n ih =>
    rw [segments, MonoidHom.mul_apply, MonoidHom.mul_apply, pow_succ]
    conv_rhs => rw [← ih]
    change _ = _ * (ω x * orbitChar σ ω n (σ x))
    ac_rfl

theorem telescoped_norm (n : ℕ) (x p : A) (h : ‖(orbitChar σ ω n x : ℂ)‖ = 1) :
    ‖(ω x : ℂ)‖ ^ n = ‖(segments σ ω n p : ℂ) / (segments σ ω n (x⁻¹ * p * σ x) : ℂ)‖ := by
  let ξ := segments σ ω n
  have e : ξ (x⁻¹ * p * σ x) * ω x ^ n = ξ p * orbitChar σ ω n x := by
    rw [map_mul, map_mul, map_inv, mul_assoc, telescope]
    simp [ξ, mul_assoc, mul_left_comm, mul_comm]
  have e' := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, h, mul_one] at e'
  rw [norm_div, eq_div_iff (norm_ne_zero_iff.mpr (Units.ne_zero _)), mul_comm]
  exact e'

variable [TopologicalSpace A]

theorem continuous_orbitChar (hσ : Continuous σ) (hω : Continuous ω) (n : ℕ) :
    Continuous (orbitChar σ ω n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact hω.mul (ih.comp hσ)

theorem continuous_segments (hσ : Continuous σ) (hω : Continuous ω) (n : ℕ) :
    Continuous (segments σ ω n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_orbitChar σ ω hσ hω n)

theorem compact_bound (hσ : Continuous σ) (hω : Continuous ω) (n : ℕ) (hn : 0 < n)
    (hu : ∀ x, ‖(orbitChar σ ω n x : ℂ)‖ = 1) (p : A) (S : Set A) (hS : IsCompact S) :
    ∃ b : ℝ, ∀ x, x⁻¹ * p * σ x ∈ S → ‖(ω x : ℂ)‖ ≤ b := by
  let ξ := segments σ ω n
  have hξ : Continuous (fun y => (ξ p : ℂ) / (ξ y : ℂ)) :=
    continuous_const.div (Units.continuous_val.comp (continuous_segments σ ω hσ hω n))
      (fun y => (ξ y).ne_zero)
  obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn hξ.continuousOn
  refine ⟨max 1 b, fun x hx => ?_⟩
  rcases le_total ‖(ω x : ℂ)‖ 1 with h|h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  refine (le_self_pow₀ h hn.ne').trans ?_
  rw [telescoped_norm σ ω n x p (hu x)]
  exact hb _ hx

end Cycle

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {p : rationalPoints G}

local notation "bF" => toAlgebraicClosure F
local notation "BC" => GroupScheme.baseChange bF

/-- One period works on the entire image of a central morphism. -/
theorem period (hθ : FiniteGeometricOuterOrder θ) (s : H ⟶ G) (hs : IsCentral s) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ (rationalPoints.map s).range,
      (rationalPoints.mapEquiv θ)^[k] z = z := by
  obtain ⟨k, hk, t, ht⟩ := hθ
  have he : (fun f => f ≫ θ.hom)^[k] s = s := by
    apply (BC).map_injective
    have eq (n : ℕ) : (BC).map ((fun f => f ≫ θ.hom)^[n] s) = (BC).map s ≫
        ((fun e => e ≪≫ (BC).mapIso θ)^[n] (Iso.refl _)).hom := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Functor.map_comp, ih, Iso.trans_hom, Category.assoc]; rfl
    rw [eq, show (fun e => e ≪≫ (BC).mapIso θ)^[k] (Iso.refl _) = _ from ht]
    exact (hs.baseChange bF).comp_innerIso_hom t
  refine ⟨k, hk, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hm (n : ℕ) : (rationalPoints.mapEquiv θ)^[n] (rationalPoints.map s y) =
      rationalPoints.map ((fun f => f ≫ θ.hom)^[n] s) y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [rationalPoints.map_apply]
  rw [hm, he]

open IdentityComponent

/-- The logarithmic modulus kills the full centralizer by passage to a positive power. -/
theorem kill (C : PointCentralizer θ p) (ω : rationalPoints G →* ℂˣ)
    (hker : neutralPoints C.i ≤ ω.ker) (z : rationalPoints G)
    (hz : (rationalTwist θ).conj z p = p) : complexCharacterLogModulus 2 ω z = 1 := by
  have hm : z ∈ (rationalPoints.map C.i).range := by
    rw [(schemeCentralizer G θ p C.Z C.i C.represents).1]
    exact hz
  obtain ⟨y, rfl⟩ := hm
  have hp : (rationalPoints.map C.i y) ^ positivePowerExponent C.Z y ∈ neutralPoints C.i := by
    refine ⟨positivePowerPoint C.Z y, ?_⟩
    rw [← map_pow]
    change rationalPoints.map C.i (rationalPoints.map (identityComponentι C.Z)
      (positivePowerPoint C.Z y)) = _
    rw [rationalPoints.map_apply (identityComponentι C.Z), positivePowerPoint_inclusion]
  apply (Commute.one_right _).eq_of_pow_eq_pow (positivePowerExponent_pos C.Z y).ne'
  rw [one_pow, ← map_pow]
  exact ker_le_complexCharacterLogModulus_ker 2 ω (hker hp)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A continuous character trivial on the connected centralizer has unitary
product over a suitable number of consecutive twists. -/
theorem unitary (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (C : PointCentralizer θ p) (ω : rationalPoints G →* ℂˣ)
    (hker : neutralPoints C.i ≤ ω.ker) (hω : Continuous ω)
    (hσ : Continuous (rationalPoints.mapEquiv θ)) :
    ∃ k : ℕ, 0 < k ∧ ∀ x, ‖(orbitChar (rationalPoints.mapEquiv θ) ω k x : ℂ)‖ = 1 := by
  obtain ⟨A, s, hs⟩ := (splitComponentStatement F G hG).1
  obtain ⟨k, hk, hper⟩ := period hθ s hs.isCentralSplitTorus.isCentral
  let σ := rationalPoints.mapEquiv θ
  let ψ := orbitChar σ ω k
  let φ := complexCharacterLogModulus 2 ψ
  have hcent : (rationalPoints.map s).range ≤ φ.ker := by
    intro z hz
    have hzc := hs.isCentralSplitTorus.range_le_center hz
    have hfix : (rationalTwist θ).conj (cycle σ k z) p = p := by
      change (cycle σ k z)⁻¹ * p * σ (cycle σ k z) = p
      rw [cycle_fixed σ k z hzc (hper z hz), mul_assoc,
        Subgroup.mem_center_iff.mp (cycle_central σ k z hzc) p, inv_mul_cancel_left]
    have hm := kill C ω hker _ hfix
    change complexCharacterLogModulus 2 (orbitChar σ ω k) z = 1
    rw [complexCharacterLogModulus_eq_one_iff (by norm_num : (1:ℝ) < 2), orbitChar_apply]
    exact (complexCharacterLogModulus_eq_one_iff (by norm_num : (1:ℝ) < 2) ω _).mp hm
  let := rationalPoints_nonarchimedeanGroup G
  have hopen := isOpen_ker_complexCharacterLogModulus 2 ψ
    (isOpen_ker_of_continuous_complex_character ψ (continuous_orbitChar σ ω hσ hω k))
  have hnorm : rationalCommonNormKernel G ≤ φ.ker :=
    (rationalSmoothRealDescent F G hG φ hopen).1
  have hindex : (RenardCartan.splitValuationImage s).FiniteIndex :=
    RenardCartan.finiteIndex_splitValuationImage_of_injective hG s hs
      (characterRestriction F G hG A s hs).1
  have := finite_rationalCentralQuotient s hs.isCentralSplitTorus.isCentral hindex
  have : (rationalCommonNormKernel G ⊔ (rationalPoints.map s).range).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (sup_le hnorm hcent)
  refine ⟨k, hk, fun x => ?_⟩
  exact (complexCharacterLogModulus_eq_one_iff (by norm_num : (1:ℝ) < 2) ψ x).mp
    (SmoothRealDescent.eq_one_of_finite_kernel_quotient φ x)

end TwistedOrbitModulus

open TwistedOrbitModulus

/-- The twisting character is bounded on representatives above compact orbit supports. -/
theorem twistedOrbitModulus : TwistedOrbitModulusStatement.{u} := by
  intro F _ _ _ _ G _ _ hG θ hθ p C ω hker hω
  have hσ : Continuous (rationalPoints.mapEquiv θ) :=
    continuous_rationalPointMap F θ.hom.hom.hom
  have hc : Continuous ω := Units.continuous_iff.mpr
    ⟨hω, by simp only [Units.val_inv_eq_inv_val]; exact hω.inv₀ (fun g => (ω g).ne_zero)⟩
  obtain ⟨k, hk, hu⟩ := unitary hG hθ C ω hker hc hσ
  refine ⟨⟨k, hk, segments _ _ k, continuous_segments _ _ hσ hc k, fun x => ?_⟩,
    compact_bound _ _ hσ hc k hk hu p⟩
  exact telescoped_norm _ _ k x p (hu x)

end Langlands.TraceFormula.Local
