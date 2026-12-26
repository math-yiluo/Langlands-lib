import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCover
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.GroupTheory.Index

/-! # A finite splitting group and the projective-to-linear correspondence -/

noncomputable section

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

attribute [local instance] trivialCoefficientAction

open NormalizedTwoCocycle.Extension

variable {R : Type u} [Group R] (η : CentralTwoCocycle R ℂˣ)

section Existence

variable [Fintype R]

private def row (g : R) : ℂˣ := ∏ j, η (g, j)

private theorem row_one : row η 1 = 1 := by simp [row]

private theorem row_mul (g h : R) :
    row η (g * h) * η (g, h) ^ Fintype.card R = row η g * row η h := by
  have hprod := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun j _ => η.identity g h j)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_mul_distrib] at hprod
  have perm : (∏ j, η (g, h * j)) = row η g :=
    Equiv.prod_comp (Equiv.mulLeft h) (fun j => η (g, j))
  rw [perm, mul_comm _ (row η g)] at hprod
  exact hprod

/-- The finite cover is the kernel of this homomorphism on the full extension. -/
private def degreeHom : η.Extension →* ℂˣ where
  toFun x := x.left ^ Fintype.card R * row η x.right
  map_one' := by simp [row_one]
  map_mul' x y := by
    change (x.left * y.left * η (x.right, y.right)) ^ Fintype.card R *
      row η (x.right * y.right) = _
    rw [mul_pow, mul_pow, mul_assoc, mul_comm _ (row η _), row_mul]
    ac_rfl

private def proj : (degreeHom η).ker →* R :=
  (projection η).comp (degreeHom η).ker.subtype

private theorem proj_surjective : Function.Surjective (proj η) := by
  intro g
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (↑((row η g)⁻¹) : ℂ)
    (Fintype.card_pos (α := R))
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_pow Fintype.card_ne_zero] at hz
    exact (row η g)⁻¹.ne_zero hz.symm
  let a := Units.mk0 z hn
  have ha : a ^ Fintype.card R = (row η g)⁻¹ := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hz
  refine ⟨⟨⟨a, g⟩, ?_⟩, rfl⟩
  change a ^ Fintype.card R * row η g = 1
  rw [ha, inv_mul_cancel]

private theorem proj_central : (proj η).ker ≤ Subgroup.center (degreeHom η).ker := by
  intro x hx
  have h : x.val ∈ (projection η).ker := hx
  rw [← range_inl_eq_ker_projection] at h
  obtain ⟨a, ha⟩ := h
  have hc : x.val ∈ Subgroup.center η.Extension := ha ▸ η.inl_mem_center a
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact Subtype.ext (Subgroup.mem_center_iff.mp hc y.val)

private theorem proj_finite : Finite (degreeHom η).ker := by
  apply (proj η).finite_iff_finite_ker_range.mpr
  refine ⟨?_, inferInstance⟩
  let i : (proj η).ker → rootsOfUnity (Fintype.card R) ℂ := fun x =>
    ⟨x.val.val.left, by
      have h : x.val.val.left ^ Fintype.card R * row η x.val.val.right = 1 := x.val.property
      rw [show x.val.val.right = 1 from x.property, row_one, mul_one] at h
      exact (mem_rootsOfUnity ..).mpr h⟩
  apply Finite.of_injective i
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  apply NormalizedTwoCocycle.Extension.ext
  · exact congrArg Subtype.val e
  · exact (show x.val.val.right = 1 from x.property).trans
      (show y.val.val.right = 1 from y.property).symm

private theorem exists_splitting :
    ∃ (E : Type u) (_ : Group E) (_ : Fintype E), Nonempty (Splitting η E) := by
  let := proj_finite η
  refine ⟨(degreeHom η).ker, inferInstance, Fintype.ofFinite _, ⟨?_⟩⟩
  exact { p := proj η
          surjective := proj_surjective η
          central := proj_central η
          ξ := fun x => x.val.left
          one := rfl
          mul := fun _ _ => rfl }

end Existence

variable {η} {E : Type u} [Group E] (s : Splitting η E)

private theorem norm_ξ [Fintype E] (hη : ∀ g h : R, ‖(η (g, h) : ℂ)‖ = 1) (x : E) :
    ‖(s.ξ x : ℂ)‖ = 1 := by
  let f : E →* ℝ := {
    toFun y := ‖(s.ξ y : ℂ)‖
    map_one' := by simp [s.one]
    map_mul' := by intro a b; simp [s.mul, hη] }
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Fintype.card_ne_zero (α := E))).mp
  change f x ^ Fintype.card E = _
  rw [← map_pow, pow_card_eq_one, map_one, one_pow]

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Twist the pullback of the projective operators by the inverse splitting function. -/
def Splitting.lift (U : Projective η V) : Linearized V s := by
  let ρ : Representation ℂ E V := {
    toFun x := (s.ξ x : ℂ)⁻¹ • U.val (s.p x)
    map_one' := by simp [s.one, U.property.1]
    map_mul' := by
      intro x y
      rw [map_mul, U.property.2, s.mul, Units.val_mul, Units.val_mul,
        mul_inv, mul_inv, smul_smul, inv_mul_cancel_right₀ (Units.ne_zero _),
        smul_mul_assoc, mul_smul_comm, smul_smul] }
  refine ⟨ρ, ?_⟩
  intro z v
  change ((s.ξ z.val : ℂ)⁻¹ • U.val (s.p z.val)) v = (↑((s.ξ z.val)⁻¹) : ℂ) • v
  rw [show s.p z.val = 1 from z.property, U.property.1]
  simp

private theorem same_fiber (ρ : Linearized V s) {x y : E} (e : s.p x = s.p y) :
    (s.ξ x : ℂ) • ρ.val x = (s.ξ y : ℂ) • ρ.val y := by
  let z : s.p.ker := ⟨x * y⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]⟩
  have hx : x = z.val * y := (inv_mul_cancel_right x y).symm
  rw [hx, s.mul, show s.p z.val = 1 from z.property, η.one_left, mul_one, map_mul ρ.val]
  ext v
  change (↑(s.ξ z.val * s.ξ y) : ℂ) • ρ.val z.val (ρ.val y v) = (s.ξ y : ℂ) • ρ.val y v
  have hz : ρ.val z.val (ρ.val y v) = (↑((s.ξ z.val)⁻¹) : ℂ) • ρ.val y v :=
    ρ.property z (ρ.val y v)
  rw [hz, smul_smul, ← Units.val_mul, mul_comm (s.ξ z.val), mul_inv_cancel_right]

private theorem lift_surjective : Function.Surjective (s.lift (V := V)) := by
  intro ρ
  obtain ⟨t, ht⟩ := s.surjective.hasRightInverse
  let U : R → Module.End ℂ V := fun g => (s.ξ (t g) : ℂ) • ρ.val (t g)
  have hu (x : E) : U (s.p x) = (s.ξ x : ℂ) • ρ.val x := same_fiber s ρ (ht (s.p x))
  have h1 : U 1 = 1 := by
    simpa [s.one] using hu 1
  have hm (g h : R) : U (g * h) = (η (g, h) : ℂ) • (U g * U h) := by
    obtain ⟨x, rfl⟩ := s.surjective g
    obtain ⟨y, rfl⟩ := s.surjective h
    rw [← map_mul, hu, hu, hu, s.mul, map_mul, Units.val_mul, Units.val_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_comm _ (η _ : ℂ), mul_assoc]
  refine ⟨⟨U, h1, hm⟩, ?_⟩
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change (s.ξ x : ℂ)⁻¹ • U (s.p x) = ρ.val x
  rw [hu, inv_smul_smul₀ (s.ξ x).ne_zero]

theorem Splitting.lift_bijective : Function.Bijective (s.lift (V := V)) := by
  refine ⟨?_, lift_surjective s⟩
  intro U W h
  apply Subtype.ext
  funext g
  obtain ⟨x, rfl⟩ := s.surjective g
  have hx : (s.ξ x : ℂ)⁻¹ • U.val (s.p x) = (s.ξ x : ℂ)⁻¹ • W.val (s.p x) :=
    congrArg (fun ρ : Linearized V s => ρ.val x) h
  have e := congrArg (fun B => (s.ξ x : ℂ) • B) hx
  simpa only [smul_inv_smul₀ (s.ξ x).ne_zero] using e

theorem Splitting.commute_lift (U : Projective η V) (A : Module.End ℂ V) :
    (∀ g, Commute A (U.val g)) ↔ ∀ x, Commute A ((s.lift U).val x) := by
  constructor
  · exact fun h x => (h (s.p x)).smul_right (s.ξ x : ℂ)⁻¹
  · intro h g
    obtain ⟨x, rfl⟩ := s.surjective g
    have hx : Commute A ((s.ξ x : ℂ) • (s.ξ x : ℂ)⁻¹ • U.val (s.p x)) :=
      (h x).smul_right (s.ξ x : ℂ)
    rwa [smul_inv_smul₀ (s.ξ x).ne_zero] at hx

/-- The finite splitting extension and Arthur's correspondence (2.2). -/
theorem cover : CoverStatement.{u, v} := by
  intro R _ _ η
  refine ⟨exists_splitting η, ?_⟩
  intro E _ _ s
  refine ⟨norm_ξ s, ?_⟩
  intro V _ _
  exact ⟨Equiv.ofBijective _ s.lift_bijective, fun _ _ => rfl, s.commute_lift⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
