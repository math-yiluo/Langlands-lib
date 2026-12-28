import Langlands.Stabilization.StandardModel.FixedLie
import Langlands.Stabilization.StandardModel.RegularComparison

/-! A maximal torus in the connected centralizer of a torsion element is regular in the ambient group. -/
noncomputable section
open scoped Classical Matrix.Norms.Operator
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion MatrixTangentLie TangentExp
  TorusCentralizer CentralQuotientReduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G H T : Subgroup (ComplexGL n)} {s : ComplexGL n}

theorem power (ha : Algebraic H) (hn : s ∈ Subgroup.normalizer (H : Set _))
    {k : ℕ} (hp : s^k = 1) : FixedLie.op (TangentKilling.act ha hn) ^ k = 1 := by
  let e := TangentKilling.act ha hn
  have h (i : ℕ) (x : lie ha) : ((FixedLie.op e ^ i) x).val = adj (s^i) x.val := by
    induction i with
    | zero => simp [adj_one]
    | succ i hi =>
      rw [pow_succ',Module.End.mul_apply,pow_succ',adj_mul,← hi]
      rfl
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((h k x).trans (by rw [hp,adj_one]; rfl))

theorem commute (hr : Reductive H) (hh : neutral H = H) (hn : s ∈ Subgroup.normalizer (H : Set _))
    (hf : IsOfFinOrder s) (hc : ∀ a ∈ neutral (cent H s), ∀ b ∈ H, a*b = b*a) :
    ∀ a ∈ H, ∀ b ∈ H, a*b = b*a := by
  let f := TangentKilling.act hr.1 hn
  have h : ∀ x : lie hr.1, f x = x → x ∈ LieAlgebra.center ℂ (lie hr.1) := by
    intro x hx
    have he : adj s x.val = x.val := congrArg Subtype.val hx
    have ht := CentralizerReductive.tangent hr.1 hh x.property he
    apply (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mpr
    intro y
    have ha (z) : adj (curve y.val z) x.val = x.val := by
      apply ExponentialQuotient.curve_inj
      funext u
      rw [adj_curve,mul_inv_eq_iff_eq_mul]
      exact (hc _ (curve_mem (ComponentCentralizer.algebraic hr.1 s).neutral ht u) _
        (curve_mem hr.1 y.property z)).symm
    have hd := adj_deriv y.val x.val
    simp_rw [ha] at hd
    exact Subtype.ext (hd.unique (hasDerivAt_const _ _))
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  have hall := FixedLie.abelian f hk (power hr.1 hn hp) (TangentKilling.central hr) h
  have he (X Y : Mat n) (hx : Tangent H X) (hy : Tangent H Y) :
      curve X 1 * curve Y 1 = curve Y 1 * curve X 1 := by
    have hb := (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp (hall ⟨Y,hy⟩) ⟨X,hx⟩
    have hc' : Commute X Y := sub_eq_zero.mp (congrArg Subtype.val hb)
    apply Units.ext
    simp only [Units.val_mul,curve_val,one_smul]
    exact hc'.exp.eq
  intro a ha b hb
  have h1 (X) (hx : Tangent H X) : curve X 1 * b = b * curve X 1 := by
    exact GenericExponential.dense hr.1 hh (S := {b | curve X 1 * b = b * curve X 1})
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
      (fun Y hy => he X Y hx hy) hb
  exact GenericExponential.dense hr.1 hh (S := {a | a*b = b*a})
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) h1 ha

theorem normalizes (hs : s ∈ G) (hl : T ≤ cent G s) :
    s ∈ Subgroup.normalizer (C G T : Set _) := by
  have hm : s ∈ G ⊓ Subgroup.centralizer (T : Set _) :=
    ⟨hs,Subgroup.mem_centralizer_iff.mpr fun _ ht =>
      Subgroup.mem_centralizer_singleton_iff.mp (hl ht).2⟩
  exact ComponentFamily.norm hm

theorem abelian (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) : ∀ a ∈ C G P.T, ∀ b ∈ C G P.T, a*b = b*a := by
  have hl := P.le.trans (neutral_le_self _)
  have hT : P.T ≤ neutral G := hl.trans inf_le_left
  have hle : C G P.T ≤ neutral G := InfiniteCenter.neutral_mono inf_le_left
  have him : cent (C G P.T) s ≤ cent G s ⊓ Subgroup.centralizer (P.T : Set _) := by
    intro a ha
    have h := neutral_le_self _ ha.1
    exact ⟨⟨hle h,ha.2⟩,(neutral_le_self _ h).2⟩
  have hfix : neutral (cent (C G P.T) s) ≤ P.T := (InfiniteCenter.neutral_mono him).trans
    (MaximalTorus.centralizer (SliceNormalizer.red hr hs hf) P.chart P.le P.maximal)
  apply commute (TorusCentralizer.reductive hr P.chart hT) (neutral_idem _) (normalizes hs hl) hf
  exact fun a ha _ hb => Subgroup.mem_centralizer_iff.mp (neutral_le_self _ hb).2 a (hfix ha)

theorem unique (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T) : C G P.T = Q.T := by
  have hQ : Q.T ≤ C G P.T := by
    apply ComponentSlice.torus_neutral Q.chart
    intro x hx
    exact ⟨neutral_le_self _ (Q.le hx),Subgroup.mem_centralizer_iff.mpr fun _ hy =>
      WeylCoordinates.commutes Q.chart (hl hy) hx⟩
  have hC : C G P.T ≤ G ⊓ Subgroup.centralizer (Q.T : Set _) := fun _ hx =>
    ⟨(neutral_le_self _ hx).1,Subgroup.mem_centralizer_iff.mpr fun y hy =>
      abelian hr hs hf P y (hQ hy) _ hx⟩
  exact le_antisymm ((neutral_idem _).ge.trans ((InfiniteCenter.neutral_mono hC).trans
    (MaximalTorus.centralizer hr Q.chart Q.le Q.maximal))) hQ

theorem ambient (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) : ∃ Q : BasedTorus G, P.T ≤ Q.T ∧ Q.T = C G P.T ∧
      s ∈ Subgroup.normalizer (Q.T : Set _) := by
  have hl := P.le.trans (neutral_le_self _)
  obtain ⟨Q,hQ⟩ := MaximalTorus.exists_over P.chart (show P.T ≤ neutral G from hl.trans inf_le_left)
  have he := unique hr hs hf P Q hQ
  exact ⟨Q,hQ,he.symm,by rw [← he]; exact normalizes hs hl⟩

theorem centralizer_normalizer (hs : s ∈ G) (ht : s ∈ Subgroup.normalizer (T : Set _)) :
    s ∈ Subgroup.normalizer (C G T : Set _) := by
  have hc : s ∈ Subgroup.normalizer
      (Subgroup.centralizer (T : Set (ComplexGL n)) : Set (ComplexGL n)) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    rw [Subgroup.mem_centralizer_iff,Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      have hm : s⁻¹*y*s ∈ T := (Subgroup.mem_normalizer_iff.mp ht _).mpr
        (by simp [mul_assoc]; exact hy)
      have he := congrArg (fun z => s*z*s⁻¹) (h _ hm)
      simpa [mul_assoc] using he
    · intro h y hy
      have he := h _ ((Subgroup.mem_normalizer_iff.mp ht _).mp hy)
      simpa [mul_assoc] using congrArg (fun z => s⁻¹*z*s) he
  apply Subgroup.mem_normalizer_iff.mpr
  apply EllipticIndependence.carries_neutral
  intro x
  exact and_congr (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hs) x)
    (Subgroup.mem_normalizer_iff.mp hc x)

open CommutingPair

theorem fixed (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T) :
    neutral (full Q.T s) = P.T := by
  have he : full Q.T s ≤ cent G s ⊓ Subgroup.centralizer (P.T : Set _) :=
    fun _ hx => ⟨⟨Q.le hx.1,hx.2⟩,Subgroup.mem_centralizer_iff.mpr fun _ hy =>
      WeylCoordinates.commutes Q.chart (hl hy) hx.1⟩
  exact le_antisymm ((InfiniteCenter.neutral_mono he).trans
    (MaximalTorus.centralizer (SliceNormalizer.red hr hs hf) P.chart P.le P.maximal))
    (ComponentSlice.torus_neutral P.chart (fun _ hx => ⟨hl hx,(neutral_le_self _ (P.le hx)).2⟩))

theorem inclusion (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T) :
    SliceNormalizer.group G s P.T ≤ TorusNormalizer.N (neutral G) Q.T := by
  intro x hx
  refine ⟨hx.1,?_⟩
  rw [← unique hr hs hf P Q hl]
  exact centralizer_normalizer (neutral_le_self _ hx.1) hx.2.1

end Langlands.Stabilization.StandardModel.RegularSlice
