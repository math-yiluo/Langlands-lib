import Langlands.Stabilization.StandardModel.CentralFibres
import Langlands.Stabilization.StandardModel.SigmaReductions
import Langlands.Stabilization.StandardModel.MatrixTangent

/-! # Class representatives and the proper centralizer terms -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CentralClassWeights

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaReductions CentralFibres

variable {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}

def Proper (s : A) : Prop := Elliptic A s.val ∧ cent A s.val ≠ A

def term (σ : Sigma) (s : A) : ℝ :=
  (componentOrder (cent A s.val) : ℝ)⁻¹ * σ (neutral (cent A s.val))

def subset (A : Subgroup (ComplexGL n)) (R : Finset (ComplexGL n)) :=
  R.filter fun s => cent A s ≠ A

variable {R : Finset (ComplexGL n)}

def rep (hR : EllReps A A R) (i : subset A R) : A :=
  ⟨i.val,(hR.1 _ (Finset.mem_filter.mp i.property).1).1⟩

theorem rep_proper (hR : EllReps A A R) (i : subset A R) : Proper (rep hR i) :=
  ⟨(hR.1 _ (Finset.mem_filter.mp i.property).1).2,(Finset.mem_filter.mp i.property).2⟩

theorem sum_rep (σ : Sigma) (hR : EllReps A A R) :
    offDiagonal σ A R = ∑ i : subset A R, term σ (rep hR i) := by
  let f := fun s => (componentOrder (cent A s) : ℝ)⁻¹ * σ (neutral (cent A s))
  have he : offDiagonal σ A R = ∑ s ∈ subset A R, f s := by
    rw [offDiagonal,subset,Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : cent A s = A <;> simp [h,f]
  rw [he, ← Finset.sum_coe_sort]
  rfl

theorem unique_rep (hc : neutral A = A) (hR : EllReps A A R) {s : A} (hs : Proper s) :
    ∃! i, IsConj s (rep hR i) := by
  obtain ⟨r,⟨hr,g,hg,hgr⟩,hu⟩ := hR.2 s.val s.property hs.1
  have hn : cent A r ≠ A := by
    intro h
    have hz := (full_iff hc (⟨r,(hR.1 _ hr).1⟩ : A)).mp h
    have hr' : g * r = r * g := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz
      ⟨g,neutral_le_self _ hg⟩)
    have hs' : s.val = r := by
      apply mul_left_cancel (a := g)
      exact (mul_inv_eq_iff_eq_mul.mp hgr).trans hr'.symm
    exact hs.2 (hs'.symm ▸ h)
  refine ⟨⟨r,Finset.mem_filter.mpr ⟨hr,hn⟩⟩,
    isConj_iff.mpr ⟨⟨g,neutral_le_self _ hg⟩,Subtype.ext hgr⟩,?_⟩
  intro i hi
  obtain ⟨a,ha⟩ := isConj_iff.mp hi
  exact Subtype.ext (hu _ ⟨(Finset.mem_filter.mp i.property).1,a.val,by rw [hc]; exact a.property,
    congrArg Subtype.val ha⟩)

abbrev L (s : A) := (neutral (cent A s.val)).subgroupOf A

theorem le_cent (s : A) : cent A s.val ≤ A := inf_le_left.trans (neutral_le_self A)

theorem L_le (s : A) : L s ≤ C s := by
  intro x hx
  have hm := neutral_le_self (cent A s.val) (show x.val ∈ neutral (cent A s.val) from hx)
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hm.2))

theorem order (hc : neutral A = A) (s : A) :
    componentOrder (cent A s.val) = (L s).relIndex (C s) := by
  have he : (C s).map A.subtype = cent A s.val := by
    rw [cent,hc]
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hu))⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,Subgroup.mem_centralizer_singleton_iff.mpr
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hy)),rfl⟩
  rw [← Subgroup.relIndex_map_map_of_injective (L s) (C s) A.subtype_injective,he,
    L,Subgroup.map_subgroupOf_eq_of_le ((neutral_le_self _).trans (le_cent s)),
    Subgroup.relIndex,neutral,Subgroup.subgroupOf,Subgroup.comap_map_eq_self_of_injective
      (cent A s.val).subtype_injective]
  rfl

theorem ker_finite (ha : Eligible A) {q : A →* B} (hq : CentralQuotient q) : Finite q.ker := by
  have hf := ha.2.2
  exact Finite.of_injective (Subgroup.inclusion hq.2.1) (Subgroup.inclusion_injective _)

theorem proper_iff (ha : Eligible A) (hb : Eligible B) {q : A →* B} (hq : CentralQuotient q)
    (s : A) (he : Elliptic A s.val ↔ Elliptic B (q s).val) : Proper s ↔ Proper (q s) := by
  let _ := ker_finite ha hq
  have hz : s ∈ Subgroup.center A ↔ q s ∈ Subgroup.center B :=
    ⟨fun h => Subgroup.map_center_le_center hq.1 ⟨s,h,rfl⟩, lift_central ha.2.1 q⟩
  simp only [Proper,he,ne_eq,full_iff ha.2.1,full_iff hb.2.1,hz]

theorem restrict {q : A →* B} (hq : CentralQuotient q) (s : A) (he : (L s).map q = L (q s)) :
    ∃ p : neutral (cent A s.val) →* neutral (cent B (q s).val),
      CentralQuotient p ∧ Nat.card p.ker = Nat.card (L s ⊓ q.ker : Subgroup A) := by
  let U := neutral (cent A s.val)
  let V := neutral (cent B (q s).val)
  have hu : U ≤ A := (neutral_le_self _).trans (le_cent s)
  have hv : V ≤ B := (neutral_le_self _).trans (le_cent (q s))
  let i := Subgroup.inclusion hu
  have hi : Function.Injective i := Subgroup.inclusion_injective hu
  let p : U →* V := (B.subtype.comp (q.comp i)).codRestrict V (fun x =>
    show q (i x) ∈ L (q s) from he ▸ (show q (i x) ∈ (L s).map q from ⟨i x,x.property,rfl⟩))
  have hk (x : U) : x ∈ p.ker ↔ i x ∈ q.ker := by
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff,Subtype.ext_iff]
    rfl
  refine ⟨p,⟨?_,?_,?_⟩,?_⟩
  · intro y
    have hy : Subgroup.inclusion hv y ∈ (L s).map q := by rw [he]; exact y.property
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨⟨x.val,hx⟩,Subtype.ext (congrArg (fun z : B => z.val) hxy)⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hi
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp (hq.2.1 ((hk x).mp hx)) _
  · intro k l
    obtain ⟨r,hr⟩ := hq.2.2 k l
    exact ⟨r, fun x => hr (i x)⟩
  · let f (x : p.ker) : (L s ⊓ q.ker : Subgroup A) :=
      ⟨i x.val,x.val.property,(hk x.val).mp x.property⟩
    apply Nat.card_congr
    refine Equiv.ofBijective f ⟨fun x y h => Subtype.ext (hi
      (congrArg (fun z : (L s ⊓ q.ker : Subgroup A) => z.val) h)),?_⟩
    exact fun z => ⟨⟨⟨z.val.val,z.property.1⟩,(hk _).mpr z.property.2⟩,rfl⟩

def post (q : A →* B) (b : B) : A →* B := (MulAut.conj b).toMonoidHom.comp q

theorem post_ker (q : A →* B) (b : B) : (post q b).ker = q.ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  change MulAut.conj b (q x) = 1 ↔ _
  rw [← map_one (MulAut.conj b),(MulAut.conj b).injective.eq_iff,map_one]

theorem post_N (q : A →* B) (b : B) (s : A) : N (post q b) s = N q s := by
  ext x
  simp only [N,C,Subgroup.mem_comap,Subgroup.mem_centralizer_singleton_iff,post,
    MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,← map_mul,(MulAut.conj b).injective.eq_iff]

open MvPolynomial in
theorem post_central {q : A →* B} (hq : CentralQuotient q) (b : B) :
    CentralQuotient (post q b) := by
  refine ⟨(MulAut.conj b).surjective.comp hq.1,by rw [post_ker]; exact hq.2.1,?_⟩
  intro i j
  choose p hp using hq.2.2
  refine ⟨bind₁ (fun k => p k.1 k.2) (Tangent.conjugate b.val (i,j)),?_⟩
  intro x
  let v := fun u : Bool × Fin n × Fin n =>
    (if u.1 then x.val else x.val⁻¹).val u.2.1 u.2.2
  have hv (t : MvPolynomial (Fin m × Fin m) ℂ) :
      eval v (bind₁ (fun k => p k.1 k.2) t) = eval (fun k => (q x).val.val k.1 k.2) t := by
    change aeval v _ = aeval _ _
    rw [aeval_bind₁]
    congr 2
    funext k
    exact hp k.1 k.2 x
  exact (hv _).trans (Tangent.conjugate_eval b.val (q x).val (i,j))

end Langlands.Stabilization.StandardModel.CentralClassWeights
