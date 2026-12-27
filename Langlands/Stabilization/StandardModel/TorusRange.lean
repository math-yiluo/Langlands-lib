import Langlands.Stabilization.StandardModel.LaurentCoordinates

/-! # The image of a regular torus representation is a torus -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.LaurentImage

open Endoscopy.Parameter Coefficient MvPolynomial

variable {d n : ℕ}

private abbrev Pol (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

private def atMatrix (x : ComplexGL n) : Pol n →+* ℂ :=
  eval fun ij => x.val ij.1 ij.2

private def generic (n : ℕ) : Matrix (Fin n) (Fin n) (Pol n) :=
  Matrix.of fun i j => X (i,j)

private theorem generic_eval (x : ComplexGL n) :
    (atMatrix x).mapMatrix (generic n) = x.val := by
  ext i j
  change eval _ (X (i,j)) = _
  rw [eval_X]

private theorem det_eval (x : ComplexGL n) : atMatrix x (generic n).det = x.val.det := by
  rw [RingHom.map_det,generic_eval]

private theorem adj_eval (x : ComplexGL n) (i j) : atMatrix x ((generic n).adjugate i j) =
    x.val.det * x⁻¹.val i j := by
  have h : x.val.adjugate = x.val.det • x⁻¹.val := by
    calc
      _ = x⁻¹.val * (x.val * x.val.adjugate) := by rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,mul_smul_comm,mul_one]
  change ((atMatrix x).mapMatrix (generic n).adjugate) i j = _
  rw [RingHom.map_adjugate,generic_eval,h]
  rfl

private theorem cleared (p : Equations n) : ∃ (k : ℕ) (r : Pol n),
    ∀ x : ComplexGL n, atMatrix x r = x.val.det ^ k * eval (matrixCoords x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,fun x => by simp [atMatrix]⟩
  | add p q hp hq =>
    obtain ⟨k,r,hr⟩ := hp
    obtain ⟨l,s,hs⟩ := hq
    refine ⟨k+l,(generic n).det ^ l * r + (generic n).det ^ k * s,fun x => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,det_eval,hr,hs,map_add,pow_add]
    ring
  | mul_X p u hp =>
    obtain ⟨k,r,hr⟩ := hp
    rcases u with ⟨_|_,i,j⟩
    · refine ⟨k+1,r * (generic n).adjugate i j,fun x => ?_⟩
      rw [map_mul,hr,adj_eval,map_mul,eval_X,pow_succ]
      simp only [matrixCoords,Bool.false_eq_true,ite_false]
      ring
    · refine ⟨k,r * X (i,j),fun x => ?_⟩
      rw [map_mul,hr,map_mul,eval_X,mul_assoc]
      simp [matrixCoords,atMatrix]

theorem algebraic_of_equations (G : Subgroup (ComplexGL n))
    (h : ∀ x : ComplexGL n, (∀ p : Equations n, (∀ y ∈ G, eval (matrixCoords y) p = 0) →
      eval (matrixCoords x) p = 0) → x ∈ G) : Algebraic G := by
  intro x hx
  apply h
  intro p hp
  obtain ⟨k,r,hr⟩ := cleared p
  have hz : atMatrix x r = 0 := hx r (fun y hy => by
    change atMatrix y r = _
    rw [hr,hp y hy,mul_zero])
  rw [hr] at hz
  have hn : x.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det x).ne_zero
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)

private theorem eval_bind {ι κ : Type} (v : κ → ℂ) (f : ι → MvPolynomial κ ℂ)
    (p : MvPolynomial ι ℂ) :
    eval v (bind₁ f p) = eval (fun i => eval v (f i)) p := by
  change aeval v _ = aeval _ _
  rw [aeval_bind₁]
  rfl

variable {ρ : Points d →* ComplexGL n} (D : Description ρ)

include D in
theorem algebraic_range : Algebraic ρ.range := by
  apply algebraic_of_equations
  intro x hx
  let v (u) := eval (matrixCoords x) (D.read u)
  have hi (i) : v (true,i) * v (false,i) = 1 := by
    have h := hx (D.read (true,i) * D.read (false,i) - 1) (by
      rintro _ ⟨z,rfl⟩
      rw [map_sub,map_mul,map_one,D.reads,D.reads]
      simp [coords])
    rw [map_sub,map_mul,map_one,sub_eq_zero] at h
    exact h
  let t (i) : ℂˣ := ⟨v (true,i),v (false,i),hi i,(mul_comm _ _).trans (hi i)⟩
  have ht : coords t = v := by
    funext ⟨b,i⟩
    cases b <;> rfl
  obtain ⟨z,hz⟩ := D.onto t
  refine ⟨z,Units.ext (Matrix.ext fun i j => ?_)⟩
  have hm := hx (bind₁ D.read (D.write i j) - X (true,i,j)) (by
    rintro _ ⟨y,rfl⟩
    rw [map_sub,eval_bind,eval_X]
    simp_rw [D.reads,D.writes]
    exact sub_self _)
  rw [map_sub,eval_bind,eval_X,sub_eq_zero] at hm
  rw [← D.writes,hz,ht]
  exact hm

theorem fibers (x y : Points d) : ρ x = ρ y ↔ D.f x = D.f y := by
  constructor
  · intro h
    funext i
    apply Units.ext
    change coords (D.f x) (true,i) = coords (D.f y) (true,i)
    rw [← D.reads,← D.reads,h]
  · intro h
    apply Units.ext
    ext i j
    rw [← D.writes,← D.writes,h]

include D in
theorem chart : Nonempty (TorusChart ρ.range) := by
  choose r hr using D.onto
  let g : Points D.rank →* ρ.range :=
    { toFun z := ρ.rangeRestrict (r z)
      map_one' := Subtype.ext ((fibers D (r 1) 1).mpr (by rw [hr,map_one]) |>.trans (map_one ρ))
      map_mul' x y := Subtype.ext (show ρ (r (x*y)) = ρ (r x) * ρ (r y) by
        rw [← map_mul,fibers D,hr,map_mul,hr,hr]) }
  have he (z) : (g (D.f z)).val = ρ z := (fibers D _ _).mpr (hr _)
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have h' := (fibers D (r x) (r y)).mp (congrArg Subtype.val h)
      rwa [hr,hr] at h'
    · rintro ⟨_,z,rfl⟩
      exact ⟨D.f z,Subtype.ext (he z)⟩
  let e := MulEquiv.ofBijective g hg
  refine ⟨⟨algebraic_range D,D.rank,e,?_,?_⟩⟩
  · intro i j
    refine ⟨D.write i j,fun z => ?_⟩
    have h := D.writes (r z) i j
    rw [hr] at h
    exact h
  · intro i
    refine ⟨D.read (true,i),?_⟩
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    change eval (matrixCoords (e z).val) (D.read (true,i)) = (e.symm (e z) i).val
    rw [e.symm_apply_apply]
    have h := D.reads (r z) (true,i)
    rw [hr] at h
    exact h

theorem torus_range (hl : Laurent ρ) : Nonempty (TorusChart ρ.range) := by
  obtain ⟨D⟩ := description ρ hl
  exact chart D

end Langlands.Stabilization.StandardModel.LaurentImage
