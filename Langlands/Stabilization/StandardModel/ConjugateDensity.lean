import Langlands.Stabilization.StandardModel.GenericExponential
import Langlands.Stabilization.StandardModel.RegularTorsion
import Langlands.Stabilization.StandardModel.MaximalTorus

/-! Polynomial density of the conjugates of a maximal torus. -/
noncomputable section
open scoped Classical Matrix.Norms.Operator
namespace Langlands.Stabilization.StandardModel.ConjugateDensity

open Endoscopy.Parameter Coefficient TangentExp MatrixTangentLie MvPolynomial
  CentralizerReductive WeylCoordinates LaurentImage

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {a t : ComplexGL n} {p : Pol n}

def saturation (G : Subgroup (ComplexGL n)) (T : Set (ComplexGL n)) : Set (ComplexGL n) :=
  {x | ∃ a ∈ G, ∃ t ∈ T, a*t*a⁻¹ = x}

variable {S : Set (ComplexGL n)}

private def D (p : Pol n) (a t : ComplexGL n) : Mat n →+ ℂ where
  toFun V := first (vec (a*t*a⁻¹).val) (vec (a.val*(t.val*V)*a⁻¹.val)) p
  map_zero' := by
    simp only [mul_zero,zero_mul]
    have h := first_add (vec (a*t*a⁻¹).val) (vec 0) (vec 0) p
    rw [show vec (0 : Mat n) = 0 from rfl,zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_add' := by
    intro X Y
    rw [mul_add,mul_add,add_mul,← first_add]
    rfl

private theorem along (hp : ∀ g ∈ saturation G S, eval (vec g.val) p = 0)
    {F : ℂ → ComplexGL n} {V : Mat n}
    (hf : ∀ z, F z ∈ saturation G S) (h0 : F 0 = a*t*a⁻¹)
    (hd : HasDerivAt (fun z => (F z).val) (a.val*(t.val*V)*a⁻¹.val) 0) :
    D p a t V = 0 := by
  have h := eval_deriv p (f := fun z => vec (F z).val) (entry hd)
  simp only [fun z => hp _ (hf z),h0] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem invariant (ha : Algebraic G) (hu : a ∈ G) (ht : t ∈ S)
    (ht' : t ∈ Subgroup.normalizer (G : Set _))
    (hp : ∀ g ∈ saturation G S, eval (vec g.val) p = 0) {V : Mat n} (hv : Tangent G V) :
    D p a t (adj t V) = D p a t V := by
  let W := adj t V
  let F (z) := a * (curve W z * t * (curve W z)⁻¹) * a⁻¹
  have hf (z) : F z ∈ saturation G S := by
    have hw : Tangent G W := adj_mem ha (fun y => (Subgroup.mem_normalizer_iff.mp ht' y).mp) hv
    refine ⟨a * curve W z,G.mul_mem hu (curve_mem ha hw z),t,ht,?_⟩
    simp [F,mul_assoc]
  apply (sub_eq_zero.mp ?_).symm
  rw [← map_sub]
  refine along hp hf (by simp [F]) ?_
  have h := ((adj_deriv W t.val).const_mul a.val).mul_const a⁻¹.val
  have e : ⁅W,t.val⁆ = t.val*(V - adj t V) := by
    change W * t.val - t.val * W = _
    rw [mul_sub,show W * t.val = t.val * V by
      simp [W,adj,mul_assoc]]
  rw [e] at h
  exact h

private theorem fixed_zero (ha : Algebraic G) (hc : neutral G = G)
    (hu : a ∈ G) (hr : ∀ y ∈ neutral (cent G t), t*y ∈ S)
    (hp : ∀ g ∈ saturation G S, eval (vec g.val) p = 0) {V : Mat n} (hv : Tangent G V)
    (he : adj t V = V) : D p a t V = 0 := by
  have h := tangent ha hc hv he
  have hmem (z) := hr _ (curve_mem (EllipticLift.algebraic_cent ha hc t).neutral h z)
  let F (z) := a * (t * curve V z) * a⁻¹
  exact along hp (F := F) (fun z => ⟨a,hu,_,hmem z,rfl⟩) (by simp [F])
    ((((curve_deriv V).const_mul t.val).const_mul a.val).mul_const a⁻¹.val)

theorem finite_order (ha : Algebraic G) (hc : neutral G = G)
    (hl : t ∈ Subgroup.normalizer (G : Set _))
    (hu : a ∈ G) (ht : t ∈ S) (hf : IsOfFinOrder t)
    (hr : ∀ y ∈ neutral (cent G t), t*y ∈ S)
    (hp : ∀ g ∈ saturation G S, eval (vec g.val) p = 0) {V : Mat n} (hv : Tangent G V) :
    first (vec (a*t*a⁻¹).val) (vec ((a*t*a⁻¹).val * V)) p = 0 := by
  let Y := adj a⁻¹ V
  have hy : Tangent G Y := adj_self ha (G.inv_mem hu) hv
  have htang (i : ℕ) : Tangent G (adj (t^i) Y) :=
    adj_mem ha (fun y => (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ hl i) y).mp) hy
  have h (i : ℕ) : D p a t (adj (t^i) Y) = D p a t Y := by
    induction i with
    | zero => rw [pow_zero,adj_one]
    | succ i ih =>
      rw [pow_succ',adj_mul,invariant ha hu ht hl hp (htang i),ih]
  obtain ⟨k,hk,hpow⟩ := hf.exists_pow_eq_one
  have hs : Tangent G (orbitSum t Y k) :=
    (space ha).sum_mem fun i _ => htang i
  have hz := fixed_zero ha hc hu hr hp hs (fixed_sum hpow Y)
  simp only [orbitSum,map_sum,h,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hz
  have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hz' : D p a t Y = 0 := (mul_eq_zero.mp hz).resolve_left hn
  change first _ (vec (a.val*(t.val*Y)*a⁻¹.val)) p = 0 at hz'
  rw [show a.val*(t.val*Y)*a⁻¹.val = (a*t*a⁻¹).val * V by
    simp [Y,adj,mul_assoc]] at hz'
  exact hz'

theorem laurent (c : TorusChart T) (a : ComplexGL n) (p : Pol n) :
    (fun z => eval (vec (a*(c.coord z).val*a⁻¹).val) p) ∈ functions c.rank := by
  obtain ⟨q,hq⟩ := matrixCoords_translate a a⁻¹ (rename (Prod.mk true) p)
  have he (z) : eval (matrixCoords (c.coord z).val) q =
      eval (vec (a*(c.coord z).val*a⁻¹).val) p := by rw [hq,eval_rename]; rfl
  rw [← funext he]
  exact eval_mem q _ (entries c)

theorem stable (ha : Algebraic G) (hc : neutral G = G) (c : TorusChart T) (hl : T ≤ G)
    (hT : neutral (G ⊓ Subgroup.centralizer (T : Set _)) ≤ T)
    (V : Mat n) (hv : Tangent G V) : Stable (saturation G T) V := by
  rintro p hp _ ⟨a,ha',t,ht,rfl⟩
  obtain ⟨q,hq⟩ := differential V p
  rw [← hq]
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,ht⟩
  have h := RegularTorsion.regular c (laurent c a q) (fun w hf hr =>
    (hq _).trans (finite_order ha hc (Subgroup.le_normalizer (hl (c.coord w).property))
      ha' (c.coord w).property hf
      (fun y hy => T.mul_mem (c.coord w).property (hT (by rwa [cent,hc,hr] at hy))) hp hv)) z
  rwa [hz] at h

theorem dense (ha : Algebraic G) (hc : neutral G = G) (c : TorusChart T) (hl : T ≤ G)
    (hT : neutral (G ⊓ Subgroup.centralizer (T : Set _)) ≤ T)
    (hp : ∀ g ∈ saturation G T, eval (vec g.val) p = 0) :
    ∀ g ∈ G, eval (vec g.val) p = 0 :=
  GenericExponential.polynomial (S := saturation G T) ha hc
    ⟨1,G.one_mem,1,T.one_mem,by simp⟩ (stable ha hc c hl hT) hp

end Langlands.Stabilization.StandardModel.ConjugateDensity
