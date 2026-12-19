import Langlands.Endoscopy.RationalPullback

/-! # The pointwise operator of a proper Levi term

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205. For a Levi subgroup `M` of a parabolic subgroup `P`, a rational element
`u = dθ` of the twisted space normalizing `M`, and an adelic point `γ = aθ`, the operator
`γ_ω` sends a function `φ` on `M(F)U_P(𝔸)\G(𝔸)` to `g ↦ ω(u⁻¹gγ) φ(u⁻¹gγ)`, a function on
`M(F)U_{u.P}(𝔸)\G(𝔸)`. Here `θ` is the automorphism of a fixed rational point of the twisted
space, so that `u⁻¹gγ = θ⁻¹(d⁻¹ g a)` and `Ad(u) = Ad(d) ∘ θ`.

The functions are the left-invariant functions `RationalPullback.Functions Γ`, before any
analytic condition. This module proves that the formula lands in the functions invariant
under `Ad(u)(Γ)`, the change of parabolic `Ad(u)(M(F)U_P(𝔸)) = M(F)U_{u.P}(𝔸)`, the two-sided
covariance, the independence of `u` modulo `M(F)` on either side and the transport of a
transformation law under a subgroup such as the centre.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.Endoscopy.RationalPullback

universe u

variable {G : Type u} [Group G]

/-- The automorphism `Ad(u) : x ↦ d θ(x) d⁻¹` of the twisted element `u = dθ`. -/
def adjoint (θ : G ≃* G) (d : G) : G ≃* G :=
  θ.trans (MulAut.conj d)

theorem adjoint_apply (θ : G ≃* G) (d x : G) : adjoint θ d x = d * θ x * d⁻¹ :=
  rfl

/-- The point `u⁻¹ g γ = θ⁻¹(d⁻¹ g a)` for `u = dθ` and `γ = aθ`. -/
def point (θ : G ≃* G) (d a g : G) : G :=
  θ.symm (d⁻¹ * g * a)

theorem point_adjoint_mul (θ : G ≃* G) (d a k g : G) :
    point θ d a (adjoint θ d k * g) = k * point θ d a g := by
  simp only [point, adjoint_apply]
  rw [show d⁻¹ * (d * θ k * d⁻¹ * g) * a = θ k * (d⁻¹ * g * a) by group, map_mul,
    θ.symm_apply_apply]

/-- **The operator `γ_ω`**: `(γ_ω φ)(g) = ω(u⁻¹gγ) φ(u⁻¹gγ)`, from left `Γ`-invariant
functions to left `Ad(u)(Γ)`-invariant functions. The character `ω` is trivial on `Γ`. -/
def transfer (θ : G ≃* G) (ω : G →* Circle) (Γ : Subgroup G) (hω : ∀ x ∈ Γ, ω x = 1)
    (d a : G) : Functions Γ →ₗ[ℂ] Functions (Γ.map (adjoint θ d).toMonoidHom) where
  toFun φ := ⟨fun g => (ω (point θ d a g) : ℂ) * φ.val (point θ d a g), by
    intro h g
    obtain ⟨k, hk, hkh⟩ := Subgroup.mem_map.mp h.property
    have e : point θ d a (h.val * g) = k * point θ d a g := by
      rw [← hkh]
      exact point_adjoint_mul θ d a k g
    have hinv (t : G) : φ.val (k * t) = φ.val t := φ.property ⟨k, hk⟩ t
    change (ω (point θ d a (h.val * g)) : ℂ) * φ.val (point θ d a (h.val * g)) =
      (ω (point θ d a g) : ℂ) * φ.val (point θ d a g)
    rw [e, map_mul, hω k hk, one_mul, hinv]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext g
    exact mul_add _ _ _
  map_smul' c φ := by
    apply Subtype.ext
    funext g
    exact mul_left_comm _ c _

variable (θ : G ≃* G) (ω : G →* Circle) (Γ : Subgroup G) (hω : ∀ x ∈ Γ, ω x = 1)

theorem transfer_apply (d a : G) (φ : Functions Γ) (g : G) :
    (transfer θ ω Γ hω d a φ).val g = (ω (point θ d a g) : ℂ) * φ.val (point θ d a g) :=
  rfl

/-- When `d ∈ Γ` and `θ` preserves `Γ`, the operator is the operator
`RationalPullback.action` of the same formula on `Γ`-invariant functions. -/
theorem transfer_val_eq_action (hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ) (d : Γ) (a : G)
    (φ : Functions Γ) (g : G) :
    (transfer θ ω Γ hω d.val a φ).val g = (action Γ θ hθ ω hω d a φ).val g :=
  rfl

/-- **Two-sided covariance** `ρ(xγy, ω) = ω(y) ρ(x) ρ(γ, ω) ρ(y)` in the chart
`xγy = (x a θ(y)) θ`. -/
theorem transfer_mul (d a x y : G) (φ : Functions Γ) :
    transfer θ ω Γ hω d (x * a * θ y) φ =
      (ω y : ℂ) • rightAction _ x (transfer θ ω Γ hω d a (rightAction Γ y φ)) := by
  apply Subtype.ext
  funext g
  have he : point θ d (x * a * θ y) g = point θ d a (g * x) * y := by
    simp only [point]
    rw [show d⁻¹ * g * (x * a * θ y) = d⁻¹ * (g * x) * a * θ y by group, map_mul,
      θ.symm_apply_apply]
  show (ω (point θ d (x * a * θ y) g) : ℂ) * φ.val (point θ d (x * a * θ y) g) =
    (ω y : ℂ) * ((ω (point θ d a (g * x)) : ℂ) * φ.val (point θ d a (g * x) * y))
  rw [he, map_mul ω, Circle.coe_mul]
  ring

/-- **Twisted covariance** of `γ_ω` for `Ad(γ) : y ↦ a θ(y) a⁻¹`:
`R(Ad(γ) y) γ_ω = ω(y) γ_ω R(y)`. -/
theorem rightAction_adjoint_transfer (d a y : G) (φ : Functions Γ) :
    rightAction _ (adjoint θ a y) (transfer θ ω Γ hω d a φ) =
      (ω y : ℂ) • transfer θ ω Γ hω d a (rightAction Γ y φ) := by
  apply Subtype.ext
  funext g
  have he : point θ d a (g * adjoint θ a y) = point θ d a g * y := by
    simp only [point, adjoint_apply]
    rw [show d⁻¹ * (g * (a * θ y * a⁻¹)) * a = d⁻¹ * g * a * θ y by group, map_mul,
      θ.symm_apply_apply]
  show (ω (point θ d a (g * adjoint θ a y)) : ℂ) * φ.val (point θ d a (g * adjoint θ a y)) =
    (ω y : ℂ) * ((ω (point θ d a g) : ℂ) * φ.val (point θ d a g * y))
  rw [he, map_mul ω, Circle.coe_mul]
  ring

/-- **Change of parabolic**: if `Ad(u)` normalizes `M(F)`, then
`Ad(u)(M(F) ⊔ U_P(𝔸)) = M(F) ⊔ Ad(u)(U_P(𝔸))`, and `Ad(u)(U_P) = U_{u.P}`. -/
theorem map_sup_of_map_eq (τ : G ≃* G) (MF N : Subgroup G)
    (h : MF.map τ.toMonoidHom = MF) :
    (MF ⊔ N).map τ.toMonoidHom = MF ⊔ N.map τ.toMonoidHom := by
  rw [Subgroup.map_sup, h]

/-- The identification of invariant functions for equal subgroups. -/
def functionsCongr {Γ₁ Γ₂ : Subgroup G} (h : Γ₁ = Γ₂) : Functions Γ₁ →ₗ[ℂ] Functions Γ₂ where
  toFun φ := ⟨φ.val, fun k g => φ.property ⟨k.val, by rw [h]; exact k.property⟩ g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem functionsCongr_val {Γ₁ Γ₂ : Subgroup G} (h : Γ₁ = Γ₂) (φ : Functions Γ₁) :
    (functionsCongr h φ).val = φ.val :=
  rfl

/-- **`γ_ω` between parabolic subgroups**: from `M(F)U_P(𝔸)`-invariant functions to
`M(F)U_{u.P}(𝔸)`-invariant functions, where `UP` is `U_P(𝔸)` and `Ad(u)` normalizes `M(F)`. -/
def parabolicTransfer (MF UP : Subgroup G) (hω : ∀ x ∈ MF ⊔ UP, ω x = 1) (d a : G)
    (hd : MF.map (adjoint θ d).toMonoidHom = MF) :
    Functions (MF ⊔ UP) →ₗ[ℂ] Functions (MF ⊔ UP.map (adjoint θ d).toMonoidHom) :=
  (functionsCongr (map_sup_of_map_eq (adjoint θ d) MF UP hd)).comp
    (transfer θ ω (MF ⊔ UP) hω d a)

theorem parabolicTransfer_apply (MF UP : Subgroup G) (hω : ∀ x ∈ MF ⊔ UP, ω x = 1)
    (d a : G) (hd : MF.map (adjoint θ d).toMonoidHom = MF) (φ : Functions (MF ⊔ UP))
    (g : G) :
    (parabolicTransfer θ ω MF UP hω d a hd φ).val g =
      (ω (point θ d a g) : ℂ) * φ.val (point θ d a g) :=
  rfl

/-- **Independence of `u` modulo `M(F)` on the left**: `mu` and `u` give the same function
when `m` lies in the target subgroup `Ad(u)(Γ)` (for `Γ = M(F)U_P(𝔸)` this contains `M(F)`). -/
theorem transfer_mul_left (d a m : G) (hm : m ∈ Γ.map (adjoint θ d).toMonoidHom)
    (φ : Functions Γ) (g : G) :
    (transfer θ ω Γ hω (m * d) a φ).val g = (transfer θ ω Γ hω d a φ).val g := by
  have he : point θ (m * d) a g = point θ d a (m⁻¹ * g) := by
    simp only [point]
    congr 1
    group
  rw [transfer_apply, he]
  exact (transfer θ ω Γ hω d a φ).property ⟨m⁻¹, Subgroup.inv_mem _ hm⟩ g

/-- **Independence of `u` modulo `M(F)` on the right**: `um = (d θ(m)) θ` and `u = dθ` give the
same function when `m ∈ Γ`. -/
theorem transfer_mul_right (d a m : G) (hm : m ∈ Γ) (φ : Functions Γ) (g : G) :
    (transfer θ ω Γ hω (d * θ m) a φ).val g = (transfer θ ω Γ hω d a φ).val g := by
  have he : point θ (d * θ m) a g = m⁻¹ * point θ d a g := by
    simp only [point]
    rw [show (d * θ m)⁻¹ * g * a = θ m⁻¹ * (d⁻¹ * g * a) by rw [map_inv]; group, map_mul,
      θ.symm_apply_apply]
  have hm' : m⁻¹ ∈ Γ := Γ.inv_mem hm
  have hinv (t : G) : φ.val (m⁻¹ * t) = φ.val t := φ.property ⟨m⁻¹, hm'⟩ t
  rw [transfer_apply, transfer_apply, he, map_mul, hω _ hm', one_mul, hinv]

/-- **Central transformation law**: if `φ(zg) = χ(z) φ(g)` for `z ∈ A`, then
`(γ_ω φ)(Ad(u)(z) g) = χ(z) ω(z) (γ_ω φ)(g)`. -/
theorem transfer_central (d a : G) (A : Subgroup G) (χ : A →* Circle) (φ : Functions Γ)
    (hφ : TransformsBy Γ A χ φ) (z : A) (g : G) :
    (transfer θ ω Γ hω d a φ).val (adjoint θ d z.val * g) =
      ((χ z * ω z.val : Circle) : ℂ) * (transfer θ ω Γ hω d a φ).val g := by
  rw [transfer_apply, transfer_apply, point_adjoint_mul, map_mul, hφ, Circle.coe_mul,
    Circle.coe_mul]
  ring

/-- **Stability of the central law**: if `Ad(u)` preserves `A` and `χ(Ad(u) z) = χ(z) ω(z)`,
then `γ_ω` preserves the law `φ(zg) = χ(z) φ(g)`. -/
theorem transformsBy_transfer (d a : G) (A : Subgroup G) (χ : A →* Circle)
    (hA : ∀ z : G, adjoint θ d z ∈ A ↔ z ∈ A)
    (hχ : ∀ z : A, χ ⟨adjoint θ d z.val, (hA _).mpr z.property⟩ = χ z * ω z.val)
    (φ : Functions Γ) (hφ : TransformsBy Γ A χ φ) :
    TransformsBy _ A χ (transfer θ ω Γ hω d a φ) := by
  intro z g
  let w : A := ⟨(adjoint θ d).symm z.val,
    (hA _).mp (by rw [MulEquiv.apply_symm_apply]; exact z.property)⟩
  have hw : adjoint θ d w.val = z.val := MulEquiv.apply_symm_apply _ _
  have hcw : χ z = χ w * ω w.val := by
    rw [← hχ w]
    exact congrArg χ (Subtype.ext hw.symm)
  rw [hcw, ← transfer_central θ ω Γ hω d a A χ φ hφ w g, hw]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
