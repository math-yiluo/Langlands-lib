import Langlands.Stabilization.StandardModel.CyclicFunctions
import Langlands.Stabilization.StandardModel.MatrixInterpolation

/-! # Extending powers to a homomorphism from a torus times a line -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CyclicCoordinates

open Endoscopy.Parameter MvPolynomial
open MatrixInterpolation (Mat Covered)

variable {d n : ℕ} {Γ : Subgroup ℂˣ} (D : Chart Γ)

def Entries (M : Domain d → Mat n) : Prop := ∀ i j, (fun x => M x i j) ∈ regular d

variable {M N : Domain d → Mat n}

theorem Entries.constant (A : Mat n) : Entries (d := d) (fun _ => A) :=
  fun _ _ => const_mem _

theorem Entries.mul (hm : Entries M) (hn : Entries N) :
    Entries (fun x => M x * N x) := by
  intro i j
  simp only [Matrix.mul_apply]
  rw [show (fun x => ∑ k, M x i k * N x k j) =
      ∑ k, ((fun x => M x i k) * (fun x => N x k j)) by ext; simp]
  exact (regular d).sum_mem fun k _ => mul_mem (hm i k) (hn k j)

theorem Entries.translate (hm : Entries M) (y : Domain d) :
    Entries (fun x => M (x*y)) := fun i j => translated (hm i j) y

theorem Entries.polynomial (hm : Entries M) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun x => eval (fun ij => M x ij.1 ij.2) p) ∈ regular d := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using const_mem (d := d) c
  | add p q hp hq =>
    simp only [map_add]
    exact (regular d).add_mem hp hq
  | mul_X p ij hp =>
    simp only [map_mul,eval_X]
    exact mul_mem hp (hm ij.1 ij.2)

theorem ext_matrix {M N : Domain D.d → Mat n} (hm : Entries M) (hn : Entries N)
    (h : ∀ k : ℕ, M (generator D ^ k) = N (generator D ^ k)) : M = N := by
  funext x
  ext i j
  exact congrFun (CyclicCoordinates.ext D (hm i j) (hn i j) (fun k => by rw [h])) x

theorem product {M : Domain D.d → Mat n} (hm : Entries M)
    {g : ComplexGL n} (he : ∀ k : ℕ, M (generator D ^ k) = (g ^ k).val) (x y : Domain D.d) :
    M (x*y) = M x * M y := by
  have aux (k : ℕ) : M (y * generator D ^ k) = M (generator D ^ k) * M y := by
    apply congrFun (ext_matrix D (hm.translate _) ((Entries.constant _).mul hm) ?_) y
    intro j
    rw [← pow_add,add_comm,he,he,he,pow_add,Units.val_mul]
  apply congrFun (ext_matrix D (hm.translate _) (hm.mul (Entries.constant _)) ?_) x
  intro k
  rw [mul_comm _ y,aux]

theorem extend {G : Subgroup (ComplexGL n)} (ha : Algebraic G)
    (L : ExponentialPolynomials.Logarithms Γ) {g : ComplexGL n} (hg : g ∈ G) (hc : Covered Γ g) :
    ∃ ρ : Domain D.d →* ComplexGL n, ρ (generator D) = g ∧
      (∀ x, ρ x ∈ G) ∧ Entries (fun x => (ρ x).val) := by
  obtain ⟨P,hP,eP⟩ := MatrixInterpolation.powers L g hc
  choose f hf ef using fun i j => lift D (hP i j)
  let M (x : Domain D.d) := Matrix.of fun i j => f i j x
  have hm : Entries M := hf
  have he (k : ℕ) : M (generator D ^ k) = (g ^ k).val := by
    rw [← eP]
    exact Matrix.ext (fun i j => ef i j k)
  let F : Domain D.d →* Mat n :=
    { toFun := M
      map_one' := by simpa using he 0
      map_mul' := product D hm he }
  refine ⟨F.toHomUnits, Units.ext ?_, ?_, hm⟩
  · change M (generator D) = g.val
    simpa using he 1
  · intro x
    apply ha
    intro p hp
    apply congrFun (zero D (hm.polynomial p) ?_) x
    intro k
    rw [he]
    exact hp _ (G.pow_mem hg k)

end Langlands.Stabilization.StandardModel.CyclicCoordinates
