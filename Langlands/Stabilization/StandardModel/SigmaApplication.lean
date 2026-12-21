import Langlands.Stabilization.StandardModel.SigmaStatement
import Langlands.Stabilization.StandardModel.ParameterImage

/-! # Weyl and elliptic coefficients on the barred parameter centralizer -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Generic Coefficient

universe u v

namespace ParameterImage

variable {W : Type u} [Group W] {P : Type v} [Group P]
  {L : MatrixLGroup W} (ψ : ParameterImage L P)

/-- The fixed dual centre is in the centralizer of the parameter. -/
theorem fixed_le :
    fixedG L.untwisted ≤ ψ.centralizer := by
  intro z hz
  refine ⟨hz.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨a,rfl⟩
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz.2 _ (ψ.overWeil a))

/-- The fixed centre acts centrally on the parameter centralizer. -/
theorem scalars_central :
    ψ.scalars ≤ Subgroup.center ψ.centralizer := by
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz.2 (x.val, 1) x.property.1)

/-- Commutation with a fixed matrix is given by entrywise polynomial equations. -/
theorem algebraic_commutes {n : ℕ} (S : Subgroup (ComplexGL n)) (x y : ComplexGL n)
    (hx : ∀ p : MvPolynomial (Fin n × Fin n) ℂ,
      (∀ z ∈ S, MvPolynomial.eval (fun ij => z.val ij.1 ij.2) p = 0) →
        MvPolynomial.eval (fun ij => x.val ij.1 ij.2) p = 0)
    (hy : ∀ z ∈ S, y * z = z * y) : y * x = x * y := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let f : MvPolynomial (Fin n × Fin n) ℂ :=
    (∑ k, MvPolynomial.C (y.val i k) * MvPolynomial.X (k,j)) -
      ∑ k, MvPolynomial.X (i,k) * MvPolynomial.C (y.val k j)
  have he (z : ComplexGL n) :
      MvPolynomial.eval (fun ij => z.val ij.1 ij.2) f = 0 ↔
        (y * z).val i j = (z * y).val i j := by
    simp [f, Matrix.mul_apply, sub_eq_zero]
  exact (he x).mp (hx f fun z hz => (he z).mpr (congrArg (fun a => a.val i j) (hy z hz)))

/-- Algebraicity of the fixed centre follows from that of the parameter centralizer. -/
theorem fixed_algebraic
    (h : Algebraic ψ.centralizer) : Algebraic (fixedG L.untwisted) := by
  intro x hx
  have hS := h x fun f hf => hx f fun z hz => hf z (ψ.fixed_le hz)
  refine ⟨hS.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro y hy
  refine Prod.ext (algebraic_commutes _ _ y.1 hx ?_) ?_
  · intro z hz
    exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz.2 y hy)
  · change y.2 * 1 = 1 * y.2
    simp

/-- A barred matrix presentation obtained from the central quotient theorem. -/
def barred
    (h : Reductive ψ.centralizer) (q : CentralQuotientRealizations) :
    Barred ψ.centralizer (fixedG L.untwisted) := by
  have he : ψ.scalars.map ψ.centralizer.subtype =
      fixedG L.untwisted := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x,ψ.fixed_le hx⟩, hx, rfl⟩
  have hZ := ψ.fixed_algebraic h.1
  have hb := q ψ.centralizer h _ ψ.scalars_central (he.symm ▸ hZ)
  rw [he] at hb
  exact Classical.choice hb

variable (B : Barred ψ.centralizer (fixedG L.untwisted))

theorem projection_kernel : B.proj.ker = ψ.scalars := by
  exact (Subgroup.comap_map_eq_self_of_injective ψ.centralizer.subtype_injective B.proj.ker).symm.trans
    (congrArg (Subgroup.comap ψ.centralizer.subtype) B.kernel)

/-- Transport the parameter component group to components of a barred realization. -/
def barredEquiv : ψ.Components ≃* B.Components :=
  let he : ψ.componentKernel = Subgroup.connectedComponentOfOne ψ.centralizer ⊔ B.proj.ker := by
    rw [ψ.projection_kernel B]; rfl
  (QuotientGroup.quotientMulEquivOfEq he).trans B.componentEquiv

@[simp] theorem barredEquiv_proj (x : ψ.centralizer) :
    ψ.barredEquiv B (ψ.proj x) = B.toComponents x := rfl

end ParameterImage

namespace Barred

variable {n : ℕ} {S Z : Subgroup (ComplexGL n)} (B : Barred S Z)

/-- The component in the barred matrix group indexed by `x`. -/
def component (x : B.Components) : Set (ComplexGL B.m) :=
  Component B.group (Quotient.out x).val

theorem component_union (x : B.Components) : ComponentUnion B.group (B.component x) := by
  let g := Quotient.out x
  constructor
  · intro y hy
    obtain ⟨z, _, hz⟩ := hy
    change z.val = y * g.val⁻¹ at hz
    have h := B.group.mul_mem z.property g.property
    rwa [hz, inv_mul_cancel_right] at h
  · intro y hy z hz
    have h := (neutral B.group).mul_mem hz hy
    change z * y⁻¹ * (y * g.val⁻¹) ∈ neutral B.group at h
    rw [← mul_assoc, inv_mul_cancel_right] at h
    exact h

theorem mem_component_iff (x : B.Components) (y : B.group) :
    y.val ∈ B.component x ↔ (y : B.Components) = x := by
  change y.val * (Quotient.out x).val⁻¹ ∈ neutral B.group ↔ _
  have h : (y : B.Components) = ((Quotient.out x : B.group) : B.Components) ↔
      y / Quotient.out x ∈ Subgroup.connectedComponentOfOne B.group :=
    QuotientGroup.eq_iff_div_mem
  have ho : ((Quotient.out x : B.group) : B.Components) = x := Quotient.out_eq x
  rw [ho] at h
  rw [h]
  constructor
  · rintro ⟨z, hz, he⟩
    have e : z = y / Quotient.out x := Subtype.ext (by rw [div_eq_mul_inv]; exact he)
    exact e ▸ hz
  · intro hy
    exact ⟨_, hy, by rw [div_eq_mul_inv]; rfl⟩

/-- Weyl enumeration of the specified component. -/
def weyl (h : SigmaEnumerations) (x : B.Components) : WeylFibre B.group (B.component x) :=
  Classical.choice (h _ B.reductive _ (B.component_union x)).1

/-- Elliptic class representatives in the same component. -/
def ellReps (h : SigmaEnumerations) (x : B.Components) : Finset (ComplexGL B.m) :=
  Classical.choose (h _ B.reductive _ (B.component_union x)).2

theorem ellReps_spec (h : SigmaEnumerations) (x : B.Components) :
    EllReps B.group (B.component x) (B.ellReps h x) :=
  Classical.choose_spec (h _ B.reductive _ (B.component_union x)).2

/-- The rational coefficient of the spectral expansion. -/
def iPsi (h : SigmaEnumerations) (x : B.Components) : ℚ :=
  let D := B.weyl h x
  letI := D.finite
  weylWeight D.base.positive D.action

/-- The coefficient of the endoscopic expansion. -/
def ePsi (h : SigmaEnumerations) (σ : Sigma) (x : B.Components) : ℝ :=
  eWeight σ B.group (B.ellReps h x)

/-- The connected centralizer factor in the stable formula. -/
def sigmaPsi (σ : Sigma) : ℝ := σ (neutral B.group)

end Barred

/-- The unique family of constants supplied by the comparison theorem. -/
def SigmaStatement.constants (h : SigmaStatement) : Sigma :=
  fun {_} => Classical.choose (α := Sigma) h.2.2.exists

theorem SigmaStatement.constants_spec (h : SigmaStatement) : SigmaLaws h.constants :=
  Classical.choose_spec (α := Sigma) h.2.2.exists

/-- Component comparison on every barred centralizer. In addition to the
chosen sums, all Weyl and elliptic enumerations give these same numbers. -/
def SigmaApplicationStatement : Prop :=
  ∀ (h : SigmaStatement) {W : Type u} [Group W] {P : Type v} [Group P]
    {L : MatrixLGroup W} (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted))
    (y : ψ.Components),
    let x := ψ.barredEquiv B y
    (B.iPsi h.1 x : ℝ) = B.ePsi h.1 h.constants x ∧
    (∀ D : WeylFibre B.group (B.component x), iWeight D = B.ePsi h.1 h.constants x) ∧
    (∀ R, EllReps B.group (B.component x) R → eWeight h.constants B.group R = (B.iPsi h.1 x : ℝ))

end Langlands.Stabilization.StandardModel
