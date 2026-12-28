import Langlands.Stabilization.StandardModel.CyclicGrades
import Langlands.Stabilization.StandardModel.TangentKilling
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! A finite order Lie automorphism with central fixed space. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.FixedLie

open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  (f : L ≃ₗ⁅ℂ⁆ L) {k : ℕ} {x y : L} {a b : ℂ}

abbrev op : Module.End ℂ L := f.toLinearEquiv.toLinearMap

omit [Module.Finite ℂ L] in
theorem power (hp : op f ^ k = 1) (hx : f x = a • x) (hz : x ≠ 0) : a^k = 1 := by
  have aux (i : ℕ) : (op f ^ i) x = a^i • x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,show op f x = a • x from hx,smul_smul,pow_succ]
  have h := aux k
  rw [hp,Module.End.one_apply] at h
  exact smul_left_injective ℂ hz (h.symm.trans (one_smul ℂ x).symm)

theorem span (hk : 0 < k) (hp : op f ^ k = 1) (Z : Submodule ℂ L)
    (h : ∀ (a : ℂ), a^k = 1 → ∀ x, f x = a • x → x ∈ Z) : ⊤ ≤ Z := by
  have hs : (op f).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0)).squarefree
    simp [hp]
  rw [← hs.iSup_eigenspace_eq_top]
  apply iSup_le
  intro a x hx
  by_cases hz : x = 0
  · rw [hz]; exact Z.zero_mem
  have he := Module.End.mem_eigenspace_iff.mp hx
  exact h a (power f hp he hz) x he

omit [Module.Finite ℂ L] in
theorem grade (hx : f x = a • x) (hy : f y = b • y) (i : ℕ) :
    f ((ad ℂ L x ^ i) y) = (a^i * b) • ((ad ℂ L x ^ i) y) := by
  induction i with
  | zero => simpa using hy
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ad_apply,LieEquiv.map_lie,hx,ih,smul_lie,lie_smul,smul_smul,
      pow_succ',mul_assoc]

theorem lowering (hk : 0 < k) (hp : op f ^ k = 1) (ha : a^k = 1) (hx : f x = a • x)
    (h : ∀ b : ℂ, b = 1 ∨ orderOf a < orderOf b → ∀ y, f y = b • y → y ∈ center ℂ L) :
    _root_.IsNilpotent (ad ℂ L x) := by
  have ha' := isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,ha⟩
  suffices hnil : ⊤ ≤ LinearMap.ker (ad ℂ L x ^ orderOf a : Module.End ℂ L) by
    exact ⟨orderOf a,LinearMap.ext fun y => LinearMap.mem_ker.mp (hnil (Submodule.mem_top : y ∈ ⊤))⟩
  apply span f hk hp
  intro b hb y hy
  obtain ⟨i,hi,he⟩ := CyclicGrades.orbit ha' (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,hb⟩)
  have hc := h _ he _ (grade f hx hy i)
  have hz := (LieModule.mem_maxTrivSubmodule ℂ L L _).mp hc x
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ orderOf a from hi)
  rw [LinearMap.mem_ker,hj,add_comm (i+1),pow_add,Module.End.mul_apply,pow_succ',
    Module.End.mul_apply,ad_apply,hz,map_zero]

theorem orthogonal (hk : 0 < k) (hp : op f ^ k = 1)
    (h1 : ∀ z : L, f z = z → z ∈ center ℂ L) (hx : f x = a • x)
    (hn : _root_.IsNilpotent (ad ℂ L x)) : x ∈ LieIdeal.killingCompl ℂ L ⊤ := by
  apply (LieIdeal.mem_killingCompl _ _ _).mpr
  suffices h : ⊤ ≤ LinearMap.ker (killingForm ℂ L x) by
    intro y _
    rw [LieModule.traceForm_comm]
    exact LinearMap.mem_ker.mp (h (Submodule.mem_top : y ∈ ⊤))
  apply span f hk hp
  intro b _ y hy
  rw [LinearMap.mem_ker]
  by_cases he : a*b = 1
  · have hc := h1 ⁅x,y⁆ (by rw [LieEquiv.map_lie,hx,hy,smul_lie,lie_smul,smul_smul,he,one_smul])
    have hz : ad ℂ L ⁅x,y⁆ = 0 := by
      apply LinearMap.ext
      intro z
      rw [ad_apply,← lie_skew,(LieModule.mem_maxTrivSubmodule ℂ L L _).mp hc z,neg_zero]
      rfl
    rw [LieHom.map_lie] at hz
    have hcomm : Commute (ad ℂ L x) (ad ℂ L y) := sub_eq_zero.mp hz
    rw [killingForm_apply_apply]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hcomm.isNilpotent_mul_right hn)).eq_zero
  · have h := killingForm_of_equiv_apply f x y
    rw [hx,hy,map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm b,smul_eq_mul] at h
    by_contra hne
    exact he ((mul_eq_right₀ hne).mp h)

theorem abelian (hk : 0 < k) (hp : op f ^ k = 1)
    (hK : LieIdeal.killingCompl ℂ L ⊤ ≤ center ℂ L)
    (h1 : ∀ z : L, f z = z → z ∈ center ℂ L) : ∀ z : L, z ∈ center ℂ L := by
  have h (d : ℕ) : ∀ a : ℂ, a^k = 1 → k < orderOf a + d → ∀ x, f x = a • x → x ∈ center ℂ L := by
    induction d with
    | zero =>
      intro a ha hlt
      exact absurd hlt (not_lt_of_ge (Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one ha)))
    | succ d ih =>
      intro a ha hlt x hx
      apply hK
      apply orthogonal f hk hp h1 hx
      apply lowering f hk hp ha hx
      intro b hb y hy
      rcases hb with rfl | hb
      · exact h1 _ (by simpa using hy)
      by_cases hz : y = 0
      · rw [hz]; exact (center ℂ L).zero_mem
      exact ih b (power f hp hy hz) (by omega) y hy
  exact fun z => span f hk hp (center ℂ L).toSubmodule
    (fun a ha => h (k+1) a ha (by omega)) (Submodule.mem_top : z ∈ ⊤)

end Langlands.Stabilization.StandardModel.FixedLie
