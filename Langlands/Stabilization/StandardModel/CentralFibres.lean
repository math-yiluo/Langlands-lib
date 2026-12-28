import Langlands.Stabilization.StandardModel.SigmaStatement

/-! # Central fibres and centralizer indices in the elliptic expansion -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CentralFibres

variable {G H : Type} [Group G] [Group H] (q : G →* H)

abbrev C (s : G) := Subgroup.centralizer {s}
abbrev N (s : G) := (C (q s)).comap q

variable {q}

private theorem twist_mem (s : G) (g : N q s) :
    g.val * s * g.val⁻¹ * s⁻¹ ∈ q.ker := by
  have hg : q g.val * q s = q s * q g.val :=
    Subgroup.mem_centralizer_singleton_iff.mp g.property
  rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,hg,mul_inv_cancel_right,
    mul_inv_cancel]

def twist (hc : q.ker ≤ Subgroup.center G) (s : G) : N q s →* q.ker where
  toFun g := ⟨_,twist_mem s g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := by
    apply Subtype.ext
    have he := Subgroup.mem_center_iff.mp (hc (twist_mem s h)) g.val
    change (g.val * h.val) * s * (g.val * h.val)⁻¹ * s⁻¹ =
      g.val * s * g.val⁻¹ * s⁻¹ * (h.val * s * h.val⁻¹ * s⁻¹)
    calc
      _ = g.val * (h.val * s * h.val⁻¹ * s⁻¹) * s * g.val⁻¹ * s⁻¹ := by group
      _ = (h.val * s * h.val⁻¹ * s⁻¹) * (g.val * s * g.val⁻¹ * s⁻¹) := by rw [he]; group
      _ = _ := (Subgroup.mem_center_iff.mp (hc (twist_mem s h)) _).symm

theorem twist_ker (hc : q.ker ≤ Subgroup.center G) (s : G) :
    (twist hc s).ker = (C s).subgroupOf (N q s) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
  change (⟨_,twist_mem s g⟩ : q.ker) = 1 ↔ _
  rw [Subtype.ext_iff]
  change g.val * s * g.val⁻¹ * s⁻¹ = 1 ↔ _
  rw [mul_inv_eq_one,mul_inv_eq_iff_eq_mul]

theorem twist_range (hc : q.ker ≤ Subgroup.center G) (s : G) (z : q.ker) :
    z ∈ (twist hc s).range ↔ IsConj s (z.val * s) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,(inv_mul_cancel_right _ _).symm⟩
  · rintro ⟨a,ha⟩
    have hn : a ∈ N q s := by
      have hm := congrArg q ha
      rw [map_mul,map_mul,map_inv,map_mul,MonoidHom.mem_ker.mp z.property,one_mul] at hm
      exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hm)
    exact ⟨⟨a,hn⟩,Subtype.ext (mul_inv_eq_iff_eq_mul.mpr ha)⟩

private theorem shift (hc : q.ker ≤ Subgroup.center G) (z : q.ker) {x y : G}
    (h : IsConj x y) : IsConj (z.val * x) (z.val * y) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  apply isConj_iff.mpr
  refine ⟨g,?_⟩
  rw [← mul_assoc,Subgroup.mem_center_iff.mp (hc z.property) g,mul_assoc,
    mul_assoc,← mul_assoc g,hg]

theorem fibre_size (hs : Function.Surjective q) (hc : q.ker ≤ Subgroup.center G)
    {s t : G} (he : IsConj (q s) (q t)) :
    Nat.card {z : q.ker // IsConj s (z.val * t)} = (C s).relIndex (N q s) := by
  obtain ⟨b,hb⟩ := isConj_iff.mp he
  obtain ⟨a,rfl⟩ := hs b
  have hm : a * s * a⁻¹ * t⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,hb,mul_inv_cancel]
  let z₀ : q.ker := ⟨_,hm⟩
  have h₀ : IsConj s (z₀.val * t) := isConj_iff.mpr ⟨a,(inv_mul_cancel_right _ _).symm⟩
  let f (u : (twist hc s).range) : {z : q.ker // IsConj s (z.val * t)} :=
    ⟨u.val * z₀,by
      rw [Subgroup.coe_mul,mul_assoc]
      exact ((twist_range hc s _).mp u.property).trans (shift hc u.val h₀)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (mul_right_cancel
      (congrArg (fun z : {z : q.ker // IsConj s (z.val * t)} => z.val) h)),?_⟩
    rintro ⟨z,hz⟩
    have ht : z * z₀⁻¹ ∈ (twist hc s).range := by
      apply (twist_range hc s _).mpr
      have h' := shift hc (z * z₀⁻¹) h₀
      rw [← mul_assoc,← Subgroup.coe_mul,inv_mul_cancel_right] at h'
      exact hz.trans h'.symm
    exact ⟨⟨_,ht⟩,Subtype.ext (inv_mul_cancel_right _ _)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),← Subgroup.index_ker,twist_ker]
  rfl

theorem index_relation (hs : Function.Surjective q) (hc : q.ker ≤ Subgroup.center G)
    {s : G} {L : Subgroup G} (hl : L ≤ C s) :
    Nat.card q.ker * (L.map q).relIndex (C (q s)) =
      Nat.card (L ⊓ q.ker : Subgroup G) * L.relIndex (C s) * (C s).relIndex (N q s) := by
  have hcn : C s ≤ N q s := by
    intro a ha
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← map_mul,← map_mul,Subgroup.mem_centralizer_singleton_iff.mp ha]
  have hkn : q.ker ≤ N q s := hc.trans ((Subgroup.center_le_centralizer _).trans hcn)
  have hsup : L.relIndex (L ⊔ q.ker) = L.relIndex q.ker := by
    rw [sup_comm]
    have hn : q.ker ≤ Subgroup.normalizer (L : Set G) :=
      hc.trans (Subgroup.center_le_normalizer _)
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hn
    let _ := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn
    exact Nat.card_congr
      (QuotientGroup.quotientInfEquivProdNormalizerQuotient q.ker L hn).toEquiv.symm
  have he : (L ⊔ q.ker).relIndex (N q s) = (L.map q).relIndex (C (q s)) := by
    rw [← Subgroup.comap_map_eq,Subgroup.relIndex_comap]
    unfold N
    rw [Subgroup.map_comap_eq_self_of_surjective hs]
  rw [mul_assoc (Nat.card _) (L.relIndex _),Subgroup.relIndex_mul_relIndex _ _ _ hl hcn,
    ← Subgroup.relIndex_mul_relIndex _ _ _ (show L ≤ L ⊔ q.ker from le_sup_left)
      (sup_le (hl.trans hcn) hkn),hsup,he,← mul_assoc,mul_comm _ (L.relIndex q.ker),
      Subgroup.relIndex_mul_card]

theorem weighted_index (hs : Function.Surjective q) (hc : q.ker ≤ Subgroup.center G)
    [Finite q.ker] {s : G} {L : Subgroup G} (hl : L ≤ C s) (b : ℝ) :
    (Nat.card q.ker : ℝ) * ((L.relIndex (C s) : ℝ)⁻¹ *
      (b * (Nat.card (L ⊓ q.ker : Subgroup G) : ℝ)⁻¹)) =
    ((C s).relIndex (N q s) : ℝ) * (((L.map q).relIndex (C (q s)) : ℝ)⁻¹ * b) := by
  have hk : (Nat.card q.ker : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := q.ker)).ne'
  have hr : ((C s).relIndex (N q s) : ℝ) ≠ 0 := by
    rw [Subgroup.relIndex,← twist_ker hc,Subgroup.index_ker]
    exact_mod_cast (Nat.card_pos (α := (twist hc s).range)).ne'
  have hd : ((L.map q).relIndex (C (q s)) : ℝ) =
      ((Nat.card (L ⊓ q.ker : Subgroup G) : ℝ) * L.relIndex (C s) *
        (C s).relIndex (N q s)) / Nat.card q.ker := by
    rw [eq_div_iff hk,mul_comm]
    exact_mod_cast index_relation hs hc hl
  rw [hd,inv_div,div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  field_simp

theorem sum_classes (hs : Function.Surjective q) (hc : q.ker ≤ Subgroup.center G)
    [Finite q.ker] {I J : Type} [Fintype I] [Fintype J] (x : I → G) (y : J → G)
    (a : I → ℝ) (b : J → ℝ)
    (down : ∀ i, ∃! j, IsConj (q (x i)) (q (y j)))
    (up : ∀ j, ∀ z : q.ker, ∃! i, IsConj (x i) (z.val * y j))
    (mass : ∀ i j, IsConj (q (x i)) (q (y j)) →
      (Nat.card q.ker : ℝ) * a i = ((C (x i)).relIndex (N q (x i)) : ℝ) * b j) :
    ∑ i, a i = ∑ j, b j := by
  let _ := Fintype.ofFinite q.ker
  let F (i : I) (j : J) (z : q.ker) := if IsConj (x i) (z.val * y j) then b j else (0 : ℝ)
  have col (j : J) (z : q.ker) : ∑ i, F i j z = b j := by
    obtain ⟨i,hi,hu⟩ := up j z
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact ite_eq_left hi
    · exact fun l _ hl => ite_eq_right (fun h => hl (hu l h))
  have row (i) : ∑ j, ∑ z, F i j z = (Nat.card q.ker : ℝ) * a i := by
    obtain ⟨j,hj,hu⟩ := down i
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [mass i j hj, ← fibre_size hs hc hj, Nat.card_eq_fintype_card,Fintype.card_subtype]
      unfold F
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    · intro l _ hl
      refine Finset.sum_eq_zero (fun z _ => ite_eq_right ?_)
      intro h
      apply hl
      apply hu
      simpa only [map_mul,MonoidHom.mem_ker.mp z.property,one_mul] using q.map_isConj h
  apply mul_left_cancel₀ (show (Nat.card q.ker : ℝ) ≠ 0 by
    exact_mod_cast (Nat.card_pos (α := q.ker)).ne')
  rw [Finset.mul_sum,Finset.mul_sum]
  simp_rw [← row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [col,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

end Langlands.Stabilization.StandardModel.CentralFibres
