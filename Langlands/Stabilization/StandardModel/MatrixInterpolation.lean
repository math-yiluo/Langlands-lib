import Langlands.Stabilization.StandardModel.ExponentialPolynomials
import Langlands.Stabilization.StandardModel.SigmaData

/-! # Interpolating the powers of a matrix in an algebraic subgroup -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.MatrixInterpolation

open Endoscopy.Parameter Coefficient ExponentialPolynomials MvPolynomial

variable {n : ℕ} {Γ : Subgroup ℂˣ} (L : Logarithms Γ)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def Covered (Γ : Subgroup ℂˣ) (x : ComplexGL n) : Prop :=
  ∀ a, Module.End.HasEigenvalue x.val.toLin' a → ∃ b : Γ, b.val.val = a

def Entries (M : ℂ → Mat n) : Prop :=
  ∀ i j, (fun z => M z i j) ∈ space L

theorem powers (x : ComplexGL n) (hx : Covered Γ x) :
    ∃ M : ℂ → Mat n, Entries L M ∧ ∀ k : ℕ, M k = (x ^ k).val := by
  choose f hf ef using fun (i j : Fin n) =>
    interpolate L x.val.toLin' hx (LinearMap.proj i) (Pi.single j 1)
  refine ⟨fun z => Matrix.of fun i j => f i j z, hf, ?_⟩
  intro k
  ext i j
  change f i j k = _
  rw [ef, ← Matrix.toLin'_pow, LinearMap.proj_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Units.val_pow_eq_pow_val]

private theorem product {M N : ℂ → Mat n} (hM : Entries L M) (hN : Entries L N)
    (h : ∀ k : ℕ, M k * N k = 1) (z : ℂ) : M z * N z = 1 := by
  ext i j
  have hm : (fun t => (M t * N t) i j) ∈ space L := by
    simp only [Matrix.mul_apply]
    rw [show (fun t => ∑ a, M t i a * N t a j) =
        ∑ a, ((fun t => M t i a) * (fun t => N t a j)) by ext; simp]
    exact (space L).sum_mem fun a _ => mul_mem L (hM i a) (hN a j)
  have he := ExponentialPolynomials.zero L
    ((space L).sub_mem hm (const_mem L ((1 : Mat n) i j))) (fun k => by simp [h k])
  exact sub_eq_zero.mp (congrFun he z)

private theorem polynomial {M : ℂ → Mat n} (hM : Entries L M)
    (p : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun t => eval (fun ij => M t ij.1 ij.2) p) ∈ space L := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using const_mem L c
  | add p q hp hq =>
    simp only [map_add]
    exact (space L).add_mem hp hq
  | mul_X p ij hp =>
    simp only [map_mul,eval_X]
    exact mul_mem L hp (hM ij.1 ij.2)

theorem interpolating_curve {G : Subgroup (ComplexGL n)} (ha : Algebraic G) {x : ComplexGL n}
    (hx : x ∈ G) (hc : Covered Γ x) (hi : Covered Γ x⁻¹) :
    ∃ f : ℂ → G, Continuous f ∧ f 0 = 1 ∧ (f 1).val = x ∧ Entries L (fun z => (f z).val.val) := by
  obtain ⟨M,hM,eM⟩ := powers L x hc
  obtain ⟨N,hN,eN⟩ := powers L x⁻¹ hi
  let Y : ℂ → ComplexGL n := fun z =>
    ⟨M z, N z, product L hM hN (fun k => by rw [eM,eN,inv_pow]; exact Units.mul_inv _) z,
      product L hN hM (fun k => by rw [eM,eN,inv_pow]; exact Units.inv_mul _) z⟩
  have hY : Continuous Y :=
    Units.continuous_iff.mpr ⟨continuous_matrix fun i j =>
      ExponentialPolynomials.continuous L (hM i j), continuous_matrix fun i j =>
      ExponentialPolynomials.continuous L (hN i j)⟩
  have hy (z) : Y z ∈ G := by
    apply ha
    intro p hp
    apply congrFun (ExponentialPolynomials.zero L (polynomial L hM p) ?_) z
    intro k
    rw [eM]
    exact hp _ (G.pow_mem hx k)
  let f : ℂ → G := fun z => ⟨Y z,hy z⟩
  have hf : Continuous f := hY.subtype_mk hy
  have h0 : f 0 = 1 := Subtype.ext (Units.ext (by
    change M 0 = 1
    simpa using eM 0))
  have h1 : (f 1).val = x := Units.ext (by
    change M 1 = x.val
    simpa using eM 1)
  exact ⟨f,hf,h0,h1,hM⟩

include L in
theorem mem_neutral {G : Subgroup (ComplexGL n)} (ha : Algebraic G) {x : ComplexGL n}
    (hx : x ∈ G) (hc : Covered Γ x) (hi : Covered Γ x⁻¹) : x ∈ neutral G := by
  obtain ⟨f,hf,h0,h1,_⟩ := interpolating_curve L ha hx hc hi
  have hm : f 1 ∈ connectedComponent (f 0) := hf.mapsTo_connectedComponent 0
    (show (1 : ℂ) ∈ connectedComponent 0 by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [h0] at hm
  exact ⟨f 1,hm,h1⟩

end Langlands.Stabilization.StandardModel.MatrixInterpolation
