import Langlands.Stabilization.StandardModel.TorsionSeparation
import Langlands.Stabilization.StandardModel.CentralizerReductive
import Langlands.Stabilization.StandardModel.TorusNormalizer

/-! # A finite-order representative for the centralizer of a torus -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusCentralizer

open Endoscopy.Parameter Coefficient TangentExp WeylCoordinates LaurentImage

variable {n d : ℕ} {T : Subgroup (ComplexGL n)}

theorem expansion (c : TorusChart T) :
    ∃ s : Finset (Lattice c.rank), ∃ A : Lattice c.rank → Mat n,
      ∀ z, (c.coord z).val.val = ∑ a : s, torusCharacter a.val z • A a.val := by
  have h (i j : Fin n) : (fun z => (c.coord z).val.val i j) ∈ functions c.rank :=
    entries c (true,i,j)
  choose p hp using fun i j => Finsupp.mem_span_range_iff_exists_finsupp.mp (h i j)
  let s := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (p i j).support
  refine ⟨s,fun a => Matrix.of fun i j => p i j a,?_⟩
  intro z
  ext i j
  have he := congrFun (hp i j) z
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  rw [← he,Finset.sum_coe_sort s (fun a => torusCharacter a z * p i j a)]
  simp_rw [mul_comm (torusCharacter _ z)]
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,ha⟩⟩
  · intro a _ ha
    rw [Finsupp.notMem_support_iff.mp ha,zero_mul]

theorem coefficients {s : Finset (Lattice d)} {z : Points d}
    (hz : Set.InjOn (fun a => torusCharacter a z) s) (A : s → Mat n)
    (h : ∀ k : ℕ, (∑ a : s, torusCharacter a.val (z ^ k) • A a) = 0) :
    ∀ a, A a = 0 := by
  let f (a : s) : Multiplicative ℕ →* ℂ :=
    { toFun k := torusCharacter a.val (z ^ k.toAdd)
      map_one' := by simp [torusCharacter]
      map_mul' := by
        intro k l
        change torusCharacter _ (z ^ (k.toAdd + l.toAdd)) = _
        simp [pow_add,torusCharacter,mul_zpow,Finset.prod_mul_distrib] }
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply hz a.property b.property
    have e := DFunLike.congr_fun he (Multiplicative.ofAdd 1)
    change torusCharacter a.val (z ^ (1 : ℕ)) = torusCharacter b.val (z ^ (1 : ℕ)) at e
    rwa [pow_one] at e
  have hl := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp f hi
  intro a
  ext i j
  refine Fintype.linearIndependent_iff.mp hl (fun b => A b i j) ?_ a
  funext k
  have he := congrArg (fun M => M i j) (h k.toAdd)
  simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.zero_apply,mul_comm] using! he

theorem regular_weights (c : TorusChart T) :
    ∃ s : Finset (Lattice c.rank), ∀ z : Points c.rank,
      Set.InjOn (fun a => torusCharacter a z) s →
      Subgroup.centralizer {(c.coord z).val} = Subgroup.centralizer (T : Set _) := by
  obtain ⟨s,A,hA⟩ := expansion c
  refine ⟨s,fun z hi => le_antisymm ?_ ?_⟩
  all_goals let t := (c.coord z).val
  · intro x hx
    have hc : Commute t x := (Subgroup.mem_centralizer_singleton_iff.mp hx).symm
    have h (k : ℕ) : (c.coord (z^k)).val.val * x.val = x.val * (c.coord (z^k)).val.val := by
      rw [map_pow,Subgroup.coe_pow]
      exact congrArg Units.val (hc.pow_left k).eq
    have he (w) : (c.coord w).val.val * x.val - x.val * (c.coord w).val.val =
        ∑ a : s, torusCharacter a.val w • (A a.val * x.val - x.val * A a.val) := by
      rw [hA]
      simp only [Finset.sum_mul,Finset.mul_sum,smul_sub,smul_mul_assoc,mul_smul_comm,
        Finset.sum_sub_distrib]
    have hv := coefficients hi (fun a => A a.val * x.val - x.val * A a.val)
      (fun k => by rw [← he, h,sub_self])
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨w,hw⟩ := c.coord.surjective ⟨y,hy⟩
    have e := he w
    rw [hw] at e
    apply Units.ext
    exact sub_eq_zero.mp (e.trans (Finset.sum_eq_zero fun a _ => by rw [hv,smul_zero]))
  · intro x hx
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_iff.mp hx t (c.coord z).property).symm

theorem representative (c : TorusChart T) :
    ∃ t ∈ T, IsOfFinOrder t ∧ Subgroup.centralizer {t} = Subgroup.centralizer (T : Set _) := by
  obtain ⟨s,hs⟩ := regular_weights c
  obtain ⟨z,hz,hi⟩ := TorsionSeparation.exists_point s
  exact ⟨_,(c.coord z).property,(T.subtype.comp c.coord.toMonoidHom).isOfFinOrder hz,hs z hi⟩

variable {G : Subgroup (ComplexGL n)}

theorem neutral_reductive (hg : Reductive G) : Reductive (neutral G) := by
  refine ⟨hg.1.neutral,?_⟩
  intro U hU hu _ hn un
  apply UnipotentTangent.eq_bot hu un
  intro X hx
  have hxG : Tangent G X := fun p hp => hx p fun y hy =>
    hp y (SigmaRecursion.neutral_le_self _ (hU hy))
  refine TraceRadical.trivial hg ⟨hxG,fun Y hy => ?_⟩ (UnipotentTangent.nilpotent hu un hx)
  exact UnipotentTangent.orthogonal hu hg.1.neutral un hn hx Y
    ((tangent_iff hg.1.neutral).mpr (LoweringMatrices.in_neutral hg.1 hy))

def C (G T : Subgroup (ComplexGL n)) := neutral (G ⊓ Subgroup.centralizer (T : Set _))

theorem reductive (hg : Reductive G) (c : TorusChart T) (ht : T ≤ neutral G) :
    Reductive (C G T) := by
  obtain ⟨t,hm,hf,he⟩ := representative c
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr := CentralizerReductive.reductive (neutral_reductive hg)
    (CentralQuotientReduction.neutral_idem _) (ht hm) hn hp
  rw [cent, CentralQuotientReduction.neutral_idem, he] at hr
  have e : C G T = neutral (neutral G ⊓ Subgroup.centralizer (T : Set _)) := by
    apply le_antisymm
    · unfold C
      rw [← CentralQuotientReduction.neutral_idem (G ⊓ _)]
      exact InfiniteCenter.neutral_mono (le_inf (InfiniteCenter.neutral_mono inf_le_left)
        ((SigmaRecursion.neutral_le_self _).trans inf_le_right))
    · exact InfiniteCenter.neutral_mono
        (inf_le_inf_right _ (SigmaRecursion.neutral_le_self G))
  rwa [e]

end Langlands.Stabilization.StandardModel.TorusCentralizer
