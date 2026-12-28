import Langlands.Stabilization.StandardModel.WeylIndependence

/-! Root signs at the square of a torus point. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RootParity

open Endoscopy.Parameter Coefficient RootOrientations

variable {n d : ℕ} {G : Subgroup (ComplexGL n)}

abbrev Points (d : ℕ) := Fin d → ℂˣ

def chi (a : Fin d → ℤ) : Points d →* ℂ where
  toFun := torusCharacter a
  map_one' := by simp [torusCharacter]
  map_mul' := by intros; simp [torusCharacter,mul_zpow,Finset.prod_mul_distrib]

theorem ne (a : Fin d → ℤ) (z) : chi a z ≠ 0 := by
  have h := map_mul (chi a) z z⁻¹
  rw [mul_inv_cancel,map_one] at h
  exact left_ne_zero_of_mul (show chi a z * chi a z⁻¹ ≠ 0 by rw [← h]; exact one_ne_zero)

theorem neg (a : Fin d → ℤ) (z) : chi (-a) z = (chi a z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  change torusCharacter (-a) z * torusCharacter a z = 1
  rw [← WeylCoordinates.character_add,neg_add_cancel]
  simp [torusCharacter]

def adjust (x : ℂ) : ℂ := if x^2 = 1 then x else x - x⁻¹

theorem adjust_ne {x : ℂ} (h : x ≠ 0) : adjust x ≠ 0 := by
  unfold adjust
  split
  · exact h
  · next hn =>
      apply sub_ne_zero.mpr
      intro he
      exact hn (by rw [sq,← mul_inv_cancel₀ h]; exact congrArg (x * ·) he)

theorem adjust_inv (x : ℂ) :
    adjust x⁻¹ = (if x^2 = 1 then 1 else -1) * adjust x := by
  by_cases he : x ^ 2 = 1
  · have hi : x⁻¹ = x := (eq_inv_of_mul_eq_one_left (by rwa [← sq] : x*x = 1)).symm
    simp [hi,he]
  · simp [adjust,inv_pow,he]

theorem adjust_mul {v : ℂ} (hv : v^2 = 1) (x : ℂ) : adjust (v*x) = v * adjust x := by
  have hi : v⁻¹ = v := (eq_inv_of_mul_eq_one_left (by rwa [← sq] : v*v = 1)).symm
  unfold adjust
  rw [mul_pow,hv,one_mul]
  split
  · rfl
  · rw [mul_inv,hi,mul_sub]

variable {P : BasedTorus G}

def parity (P : BasedTorus G) : Points P.chart.rank →* ℂ := ∏ a ∈ pairs P, chi a

def flipped (f : RootMap P P) (a : Lattice P) : ℂ := if -f.e a ∈ P.positive then -1 else 1

theorem filtered (f : RootMap P P) (A : Matrix (Fin P.chart.rank) (Fin P.chart.rank) ℤ)
    (hf : ∀ a, f.e a = A.mulVec a) (p : Lattice P → Prop)
    (hp : ∀ a, p a → p (-f.e a)) :
    (rootSign (P.positive.filter p) A : ℂ) =
      ∏ a ∈ pairs P, if p a then flipped f a else 1 := by
  have h : (P.positive.filter p).filter (fun a => -A.mulVec a ∈ P.positive.filter p) =
      ((pairs P).filter p).filter (fun a => -f.e a ∈ P.positive) := by
    ext a
    simp only [Finset.mem_filter,pairs,← hf a]
    constructor
    · rintro ⟨⟨ha,ha'⟩,hn,_⟩
      refine ⟨⟨⟨ha,?_⟩,ha'⟩,hn⟩
      apply (f.roots _).mpr
      rw [map_neg]
      obtain ⟨_,_,hc⟩ := P.chamber
      exact ((hc _).mp hn).1
    · rintro ⟨⟨⟨ha,_⟩,ha'⟩,hn⟩
      exact ⟨⟨ha,ha'⟩,hn,hp a ha'⟩
  rw [rootSign,h,← Finset.prod_filter]
  simp only [flipped,← Finset.prod_filter,Finset.prod_const,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]

theorem total (f : RootMap P P) (A : Matrix (Fin P.chart.rank) (Fin P.chart.rank) ℤ)
    (hf : ∀ a, f.e a = A.mulVec a) :
    (rootSign P.positive A : ℂ) = ∏ a ∈ pairs P, flipped f a := by
  simpa using filtered f A hf (fun _ => True) (fun _ h => h)

theorem local_factor (f : RootMap P P) (z v : Points P.chart.rank)
    (hv : v^2 = 1) (a : Lattice P) (ha : chi (f.e a) z = chi a (v*z)) :
    (if chi a (z^2) = 1 then flipped f a else 1) *
      adjust (chi (if -f.e a ∈ P.positive then -f.e a else f.e a) z) =
    flipped f a * chi a v * adjust (chi a z) := by
  have hs : (chi a v)^2 = 1 := by rw [← map_pow,hv,map_one]
  rw [map_pow]
  by_cases h : -f.e a ∈ P.positive
  · rw [ite_eq_left h,neg,adjust_inv,ha,map_mul,adjust_mul hs,mul_pow,hs,one_mul]
    by_cases he : (chi a z)^2 = 1 <;> simp [flipped,h,he]
  · simp [flipped,h,ha,map_mul,adjust_mul hs]

theorem sign (f : RootMap P P) (A : Matrix (Fin P.chart.rank) (Fin P.chart.rank) ℤ)
    (hf : ∀ a, f.e a = A.mulVec a) (z v : Points P.chart.rank)
    (hv : v^2 = 1) (h : ∀ a, chi (f.e a) z = chi a (v*z)) :
    (rootSign (P.positive.filter fun a => torusCharacter a (z^2) = 1) A : ℂ) =
    (rootSign P.positive A : ℂ) * parity P v := by
  have hp (a) (ha : chi a (z^2) = 1) : chi (-f.e a) (z^2) = 1 := by
    rw [neg,map_pow,h,← map_pow,mul_pow,hv,one_mul,ha,inv_one]
  change (rootSign (P.positive.filter fun a => chi a (z^2) = 1) A : ℂ) = _
  rw [filtered f A hf _ hp,total f A hf,parity,MonoidHom.finsetProd_apply]
  let g (a : Lattice P) := adjust (chi a z)
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr
    (show ∀ a ∈ pairs P, g a ≠ 0 from fun a _ => adjust_ne (ne a z)))
  conv_lhs => rw [← f.permute g]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => local_factor f z v hv a (h a)

theorem weyl (D : WeylFibre G G) (w : D.W) (z v : Points D.base.chart.rank)
    (hv : v^2 = 1)
    (hw : D.rep w * (D.base.chart.coord (v*z)).val = (D.base.chart.coord z).val * D.rep w) :
    (rootSign (D.base.positive.filter fun a => torusCharacter a (z^2) = 1) (D.action w) : ℂ) =
      (rootSign D.base.positive (D.action w) : ℂ) * parity D.base v := by
  obtain ⟨f,hf⟩ := WeylIndependence.action_map D (Set.Subset.refl _) w
  apply sign f _ hf _ _ hv
  intro a
  rw [hf]
  exact D.induced w a _ _ hw

end Langlands.Stabilization.StandardModel.RootParity
