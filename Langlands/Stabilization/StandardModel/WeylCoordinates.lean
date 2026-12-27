import Langlands.Stabilization.StandardModel.SigmaUnionReduction
import Langlands.Stabilization.StandardModel.MatrixLocus
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Determinant

/-! # Character lattices under changes of torus coordinates -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylCoordinates

open Endoscopy.Parameter Coefficient SigmaUnionReduction

variable {d e n : ℕ}

theorem character_add (a b : Fin d → ℤ) (z) :
    torusCharacter (a + b) z = torusCharacter a z * torusCharacter b z := by
  simp [torusCharacter, zpow_add, Finset.prod_mul_distrib]

theorem character_inj {a b : Fin d → ℤ}
    (h : ∀ z, torusCharacter a z = torusCharacter b z) : a = b := by
  funext i
  let u : ℂˣ := Units.mk0 (2 : ℝ) (by norm_num)
  let z := Function.update (1 : Fin d → ℂˣ) i u
  have hs (c : Fin d → ℤ) : torusCharacter c z = ((2 : ℝ) ^ c i : ℝ) := by
    unfold torusCharacter
    rw [Finset.prod_eq_single i]
    · simp [z, u, Complex.ofReal_zpow]
    · intro j _ hj
      simp [z, Function.update_of_ne hj]
    · simp
  have he := h z
  rw [hs,hs] at he
  exact (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num))
    (Complex.ofReal_injective he)

private def charHom (a : Fin d → ℤ) : (Fin d → ℂˣ) →* ℂ where
  toFun := torusCharacter a
  map_one' := by simp [torusCharacter]
  map_mul' z y := by simp [torusCharacter,mul_zpow,Finset.prod_mul_distrib]

def functions (d : ℕ) : Submodule ℂ ((Fin d → ℂˣ) → ℂ) :=
  Submodule.span ℂ (Set.range (torusCharacter (d := d)))

theorem laurent_mul {f g : (Fin d → ℂˣ) → ℂ} (hf : f ∈ functions d)
    (hg : g ∈ functions d) : f * g ∈ functions d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b,rfl⟩ := hg
      exact Submodule.subset_span ⟨a+b,funext (character_add a b)⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem eval_mem {ι : Type} (p : MvPolynomial ι ℂ) (v : (Fin d → ℂˣ) → ι → ℂ)
    (hv : ∀ i, (fun z => v z i) ∈ functions d) :
    (fun z => MvPolynomial.eval (v z) p) ∈ functions d := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : (fun z => MvPolynomial.eval (v z) (MvPolynomial.C c)) =
        c • torusCharacter 0 := by ext; simp [torusCharacter]
    rw [he]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0,rfl⟩)
  | add p q hp hq =>
    simp only [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact laurent_mul hp (hv i)

theorem coord_mem (i : Fin d) (b : Bool) :
    (fun z : Fin d → ℂˣ => ((if b then z i else (z i)⁻¹) : ℂˣ).val) ∈ functions d := by
  refine Submodule.subset_span ⟨Pi.single i (if b then 1 else -1), ?_⟩
  funext z
  unfold torusCharacter
  rw [Finset.prod_eq_single i]
  · cases b <;> simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

variable {T U : Subgroup (ComplexGL n)}

private theorem entry (c : TorusChart T) (i j) :
    (fun z => (c.coord z).val.val i j) ∈ functions c.rank := by
  obtain ⟨p,hp⟩ := c.regular i j
  rw [← funext hp]
  exact eval_mem p _ (fun u => coord_mem u.2 u.1)

theorem invert {f : (Fin d → ℂˣ) → ℂ} (hf : f ∈ functions d) :
    (fun z => f z⁻¹) ∈ functions d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    refine Submodule.subset_span ⟨-a, ?_⟩
    funext z
    simp [torusCharacter,inv_zpow']
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ _ hx

theorem entries (c : TorusChart T) (u) :
    (fun z => matrixCoords (c.coord z).val u) ∈ functions c.rank := by
  rcases u with ⟨b,i,j⟩
  cases b
  · have h := invert (entry c i j)
    simp only [map_inv,Subgroup.coe_inv] at h
    exact h
  · exact entry c i j

theorem monomial (f : (Fin d → ℂˣ) →* ℂ)
    (hf : (fun z => f z) ∈ functions d) : ∃ a, ∀ z, torusCharacter a z = f z := by
  have hm : f ∈ Set.range (charHom (d := d)) := by
    by_contra hn
    apply (linearIndependent_monoidHom (Fin d → ℂˣ) ℂ).notMem_span_image hn
    rw [← Set.range_comp]
    exact hf
  obtain ⟨a,rfl⟩ := hm
  exact ⟨a,fun _ => rfl⟩

private theorem coordinate (c : TorusChart T) (c' : TorusChart U)
    (f : (Fin c.rank → ℂˣ) →* (Fin c'.rank → ℂˣ)) (b : ComplexGL n)
    (hb : ∀ z, (c'.coord (f z)).val = b * (c.coord z).val * b⁻¹) (i : Fin c'.rank) :
    ∃ a : Fin c.rank → ℤ, ∀ z, torusCharacter a z = (f z i).val := by
  let g : (Fin c.rank → ℂˣ) →* ℂ :=
    { toFun z := (f z i).val
      map_one' := by simp
      map_mul' x y := by simp }
  apply monomial g
  obtain ⟨p,hp⟩ := c'.inverse_regular i
  obtain ⟨q,hq⟩ := matrixCoords_translate b b⁻¹ p
  have he : (fun z => g z) = fun z => MvPolynomial.eval (matrixCoords (c.coord z).val) q := by
    funext z
    rw [hq,← hb]
    specialize hp (c'.coord (f z))
    simp only [MulEquiv.symm_apply_apply] at hp
    exact hp.symm
  rw [he]
  exact eval_mem q _ (entries c)

theorem pull_of_coordinates (f : (Fin d → ℂˣ) →* (Fin e → ℂˣ))
    (h : ∀ i, ∃ a : Fin d → ℤ, ∀ z, torusCharacter a z = (f z i).val) (a : Fin e → ℤ) :
    ∃ a' : Fin d → ℤ, ∀ z, torusCharacter a' z = torusCharacter a (f z) := by
  choose v hv using h
  refine ⟨∑ i, a i • v i, fun z => ?_⟩
  have h (i) : ∏ j, z j ^ v i j = f z i := by
    apply Units.ext
    simpa [torusCharacter] using hv i z
  unfold torusCharacter
  simp only [← Units.coeHom_apply, ← map_prod]
  apply congrArg (Units.coeHom ℂ)
  simp_rw [← h]
  rw [show (∏ i, (∏ j, z j ^ v i j) ^ a i) = ∏ j, ∏ i, (z j ^ v i j) ^ a i by
    simp_rw [← Finset.prod_zpow]; rw [Finset.prod_comm]]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← zpow_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_zpow,ofMul_prod,mul_comm]
  exact Finset.sum_smul (s := Finset.univ) (f := fun i => a i * v i j)
    (x := Additive.ofMul (z j))

theorem pull (c : TorusChart T) (c' : TorusChart U)
    (f : (Fin c.rank → ℂˣ) →* (Fin c'.rank → ℂˣ)) (b : ComplexGL n)
    (hb : ∀ z, (c'.coord (f z)).val = b * (c.coord z).val * b⁻¹) (a : Fin c'.rank → ℤ) :
    ∃ a' : Fin c.rank → ℤ, ∀ z, torusCharacter a' z = torusCharacter a (f z) :=
  pull_of_coordinates f (coordinate c c' f b hb) a

structure Change (c : TorusChart T) (c' : TorusChart U) (b : ComplexGL n) where
  points : (Fin c.rank → ℂˣ) ≃* (Fin c'.rank → ℂˣ)
  conjugate : ∀ z, (c'.coord (points z)).val = b * (c.coord z).val * b⁻¹
  lattice : (Fin c.rank → ℤ) ≃ₗ[ℤ] (Fin c'.rank → ℤ)
  pairing : ∀ a z, torusCharacter (lattice a) (points z) = torusCharacter a z

variable {b : ComplexGL n} {c : TorusChart T} {c' : TorusChart U}

theorem change_exists (c : TorusChart T) (c' : TorusChart U) (hb : Carries T U b) :
    Nonempty (Change c c' b) := by
  let g : T ≃* U :=
    { toFun x := ⟨b * x * b⁻¹,(hb x).mp x.property⟩
      invFun x := ⟨b⁻¹ * x * b,(hb _).mpr (by simp [mul_assoc])⟩
      left_inv x := Subtype.ext (by change b⁻¹ * (b * x.val * b⁻¹) * b = _; group)
      right_inv x := Subtype.ext (by change b * (b⁻¹ * x.val * b) * b⁻¹ = _; group)
      map_mul' x y := Subtype.ext (by
        change b * (x.val * y.val) * b⁻¹ = b * x.val * b⁻¹ * (b * y.val * b⁻¹)
        group) }
  let f := (c.coord.trans g).trans c'.coord.symm
  have hf (z) : (c'.coord (f z)).val = b * (c.coord z).val * b⁻¹ := by
    simp [f,g]
  have hi (z) : (c.coord (f.symm z)).val = b⁻¹ * (c'.coord z).val * b⁻¹⁻¹ := by
    simpa [mul_assoc] using congrArg (fun x => b⁻¹ * x * b) (hf (f.symm z)).symm
  choose e he using pull c' c f.symm.toMonoidHom b⁻¹ hi
  choose r hr using pull c c' f.toMonoidHom b hf
  let E : (Fin c.rank → ℤ) ≃+ (Fin c'.rank → ℤ) :=
    { toFun := e
      invFun := r
      left_inv a := character_inj (fun z => by rw [hr, he]; simp)
      right_inv a := character_inj (fun z => by rw [he, hr]; simp)
      map_add' a a' := character_inj (fun z => by rw [he,character_add,character_add,he,he]) }
  refine ⟨f,hf,E.toIntLinearEquiv,?_⟩
  intro a z
  change torusCharacter (e a) (f z) = _
  rw [he]
  simp

def Change.symm (F : Change c c' b) : Change c' c b⁻¹ where
  points := F.points.symm
  conjugate z := by
    simpa [mul_assoc] using congrArg (fun x => b⁻¹ * x * b) (F.conjugate (F.points.symm z)).symm
  lattice := F.lattice.symm
  pairing a z := by simpa using (F.pairing (F.lattice.symm a) (F.points.symm z)).symm

theorem commutes (c : TorusChart T) {x y} (hx : x ∈ T) (hy : y ∈ T) : x * y = y * x := by
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨x,hx⟩
  obtain ⟨u,hu⟩ := c.coord.surjective ⟨y,hy⟩
  have he := congrArg c.coord (mul_comm z u)
  rw [map_mul,map_mul,hz,hu] at he
  exact congrArg Subtype.val he

variable {G : Subgroup (ComplexGL n)} {S S' : Set (ComplexGL n)}
    {D : WeylFibre G S} {D' : WeylFibre G S'}

theorem acts (D : WeylFibre G S) (w : D.W) (z) :
    ∃ u, D.rep w * (D.base.chart.coord u).val = (D.base.chart.coord z).val * D.rep w := by
  let x := D.rep w
  let t := D.base.chart.coord z
  have hm : x⁻¹ * t.val * x ∈ D.base.T := by
    apply (Subgroup.mem_normalizer_iff.mp (D.mem w).2 _).mpr
    change x * (x⁻¹ * t.val * x) * x⁻¹ ∈ D.base.T
    simp [mul_assoc]
  obtain ⟨u,hu⟩ := D.base.chart.coord.surjective ⟨_,hm⟩
  refine ⟨u,?_⟩
  rw [hu]
  change x * (x⁻¹ * t.val * x) = t.val * x
  group

theorem intertwine (F : Change D.base.chart D'.base.chart b)
    (w : D.W) (w' : D'.W) (hm : (D'.rep w')⁻¹ * (b * D.rep w * b⁻¹) ∈ D'.base.T)
    (a : Fin D.base.chart.rank → ℤ) :
    (D'.action w').mulVec (F.lattice a) = F.lattice ((D.action w).mulVec a) := by
  apply character_inj
  intro z'
  obtain ⟨z,rfl⟩ := F.points.surjective z'
  obtain ⟨u,hu⟩ := acts D w z
  have he : D'.rep w' * (D'.base.chart.coord (F.points u)).val =
      (D'.base.chart.coord (F.points z)).val * D'.rep w' := by
    have hc := commutes D'.base.chart hm (D'.base.chart.coord (F.points u)).property
    rw [F.conjugate] at hc
    rw [F.conjugate,F.conjugate]
    let t := (D'.rep w')⁻¹ * (b * D.rep w * b⁻¹)
    apply mul_right_cancel (b := t)
    calc
      _ = D'.rep w' * (t * (b * (D.base.chart.coord u).val * b⁻¹)) := by rw [mul_assoc,← hc]
      _ = b * (D.rep w * (D.base.chart.coord u).val) * b⁻¹ := by unfold t; group
      _ = _ := by rw [hu]; unfold t; group
  rw [D'.induced _ _ _ _ he,F.pairing,F.pairing,D.induced _ _ _ _ hu]

theorem det_equal {A : Matrix (Fin d) (Fin d) ℤ} {B : Matrix (Fin e) (Fin e) ℤ}
    (f : (Fin d → ℤ) ≃ₗ[ℤ] (Fin e → ℤ)) (h : ∀ a, B.mulVec (f a) = f (A.mulVec a)) :
    (B - 1).det = (A - 1).det := by
  have he : Matrix.toLin' (B - 1) = f.toLinearMap ∘ₗ Matrix.toLin' (A - 1) ∘ₗ
      f.symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    change (B - 1).mulVec (f x) = f ((A - 1).mulVec (f.symm (f x)))
    rw [f.symm_apply_apply,Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      Matrix.one_mulVec,h,map_sub]
  rw [← LinearMap.det_toLin', he, LinearMap.det_conj,LinearMap.det_toLin']

end Langlands.Stabilization.StandardModel.WeylCoordinates
