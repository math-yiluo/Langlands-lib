import Langlands.Stabilization.StandardModel.WeylIndependence
import Langlands.Stabilization.StandardModel.MatrixImage
import Mathlib.Algebra.Group.Semiconj.Units

/-! # Changing representatives of elliptic conjugacy classes -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.EllipticIndependence

open Endoscopy.Parameter Coefficient SigmaUnionReduction

variable {n : ℕ} {A B G : Subgroup (ComplexGL n)} {b : ComplexGL n}

def transport (h : Carries A B b) : A ≃* B where
  toFun x := ⟨b * x * b⁻¹,(h x).mp x.property⟩
  invFun x := ⟨b⁻¹ * x * b,(h _).mpr (by simp [mul_assoc])⟩
  left_inv x := Subtype.ext (by change b⁻¹ * (b * x.val * b⁻¹) * b = _; group)
  right_inv x := Subtype.ext (by change b * (b⁻¹ * x.val * b) * b⁻¹ = _; group)
  map_mul' x y := Subtype.ext (by
    change b * (x.val * y.val) * b⁻¹ = b * x.val * b⁻¹ * (b * y.val * b⁻¹)
    group)

theorem neutral_map (h : Carries A B b) :
    (Subgroup.connectedComponentOfOne A).map (transport h).toMonoidHom =
      Subgroup.connectedComponentOfOne B := by
  have hf : Continuous (transport h) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hg : Continuous (transport h).symm :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hm := hf.mapsTo_connectedComponent 1 hx
    rw [map_one] at hm
    exact hm
  · intro y hy
    have hm := hg.mapsTo_connectedComponent 1 hy
    rw [map_one] at hm
    exact ⟨_,hm,(transport h).apply_symm_apply y⟩

theorem order (h : Carries A B b) : componentOrder A = componentOrder B := by
  rw [componentOrder,componentOrder,← neutral_map h]
  exact (Subgroup.index_map_equiv (Subgroup.connectedComponentOfOne A) (transport h)).symm

theorem carries_neutral (h : Carries A B b) : Carries (neutral A) (neutral B) b := by
  intro x
  unfold neutral
  rw [← neutral_map h]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,he⟩
    change b * u.val * b⁻¹ = b * x * b⁻¹ at he
    exact ⟨u,hu,mul_left_cancel (mul_right_cancel he)⟩

theorem quotient (h : Carries A B b) : CentralQuotient (transport h).toMonoidHom := by
  refine ⟨(transport h).surjective,?_,?_⟩
  · rw [(transport h).toMonoidHom.ker_eq_bot (transport h).injective]
    exact bot_le
  intro i j
  obtain ⟨p,hp⟩ := matrixCoords_translate b b⁻¹ (MvPolynomial.X (true,i,j))
  refine ⟨p,fun x => ?_⟩
  have hx := hp x.val
  rw [MvPolynomial.eval_X] at hx
  exact hx

theorem algebraic (h : Carries A B b) (ha : Algebraic A) : Algebraic B := by
  let f := B.subtype.comp (transport h).toMonoidHom
  have he : f.range = B := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (transport h y).property
    · intro hx
      obtain ⟨y,hy⟩ := (transport h).surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  exact he ▸ ha.range f (quotient h).2.2

theorem connected (h : Carries A B b) (hc : neutral A = A) : neutral B = B := by
  ext y
  have he := carries_neutral h (b⁻¹ * y * b)
  rw [hc] at he
  simpa [mul_assoc] using he.symm.trans (h (b⁻¹ * y * b))

private theorem unipotent (b x : ComplexGL n) (hx : IsNilpotent (x.val - 1)) :
    IsNilpotent ((b * x * b⁻¹).val - 1) := by
  obtain ⟨k,hk⟩ := hx
  have he : (b * x * b⁻¹).val - 1 = b.val * (x.val - 1) * (b⁻¹).val := by
    rw [mul_sub,sub_mul,mul_one,Units.mul_inv]
    rfl
  exact ⟨k,by rw [he,Units.conj_pow,hk,mul_zero,zero_mul]⟩

theorem reductive (h : Carries A B b) (ha : Reductive A) : Reductive B := by
  refine ⟨algebraic h ha.1,?_⟩
  intro U hu hal hc hn hp
  let V := U.comap (MulAut.conj b).toMonoidHom
  have hV : Carries V U b := fun _ => Iff.rfl
  have he : V = ⊥ := by
    apply ha.2 V (fun x hx => (h x).mpr (hu ((hV x).mp hx)))
      (algebraic (inverse_carries hV) hal) (connected (inverse_carries hV) hc)
    · intro a ha' v hv
      apply (hV _).mpr
      have hm := hn _ ((h a).mp ha') _ ((hV v).mp hv)
      simpa [mul_assoc] using hm
    · intro v hv
      simpa [mul_assoc] using unipotent b⁻¹ _ (hp _ ((hV v).mp hv))
  apply bot_unique
  intro u hx
  have hm := (inverse_carries hV u).mp hx
  rw [he,Subgroup.mem_bot] at hm
  simpa [mul_assoc] using congrArg (fun z => b * z * b⁻¹) hm

theorem sigma_conj {σ : Sigma} (hs : SigmaSupport σ) (hq : SigmaQuotient σ)
    (h : Carries A B b) : σ A = σ B := by
  have aux {X Y : Subgroup (ComplexGL n)} {a} (he : Carries X Y a) (hn : σ X ≠ 0) :
      σ X = σ Y := by
    obtain ⟨hr,hc,_⟩ := hs X hn
    have hv := hq X Y hr hc (reductive he hr) (connected he hc) _ (quotient he)
    rwa [(transport he).toMonoidHom.ker_eq_bot (transport he).injective, Subgroup.card_bot, Nat.cast_one,
      inv_one,mul_one] at hv
  by_cases hn : σ A = 0
  · by_cases hn' : σ B = 0
    · exact hn.trans hn'.symm
    exact (aux (inverse_carries h) hn').symm
  exact aux h hn

theorem carries_cent (hb : b ∈ neutral G) (x : ComplexGL n) :
    Carries (cent G x) (cent G (b * x * b⁻¹)) b := by
  intro y
  simp only [cent,Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff]
  have he : y ∈ neutral G ↔ b * y * b⁻¹ ∈ neutral G := by
    refine ⟨fun h => (neutral G).mul_mem ((neutral G).mul_mem hb h) ((neutral G).inv_mem hb),
      fun h => ?_⟩
    simpa [mul_assoc] using
      (neutral G).mul_mem ((neutral G).mul_mem ((neutral G).inv_mem hb) h) hb
  rw [← he]
  simp [mul_assoc]
  intro _
  rw [← mul_assoc, ← mul_assoc,mul_left_inj]

theorem independent {σ : Sigma} (hs : SigmaSupport σ) (hq : SigmaQuotient σ)
    {S : Set (ComplexGL n)} {R R' : Finset (ComplexGL n)}
    (hR : EllReps G S R) (hR' : EllReps G S R') :
    eWeight σ G R = eWeight σ G R' := by
  have match' {L M : Finset (ComplexGL n)} (hl : EllReps G S L) (hm : EllReps G S M)
      (s : ComplexGL n) (hs : s ∈ L) :=
    hm.2 s (hl.1 s hs).1 (hl.1 s hs).2
  choose f hf hu using fun s hs => match' hR hR' s hs
  choose g hg hv using fun s hs => match' hR' hR s hs
  refine Finset.sum_bij' f g (fun s hs => (hf s hs).1) (fun s hs => (hg s hs).1) ?_ ?_ ?_
  · intro s h
    apply Eq.symm
    apply hv
    obtain ⟨a,ha,he⟩ := (hf s h).2
    exact ⟨h,a⁻¹,(neutral G).inv_mem ha,by rw [← he]; group⟩
  · intro s h
    apply Eq.symm
    apply hu
    obtain ⟨a,ha,he⟩ := (hg s h).2
    exact ⟨h,a⁻¹,(neutral G).inv_mem ha,by rw [← he]; group⟩
  · intro s h
    obtain ⟨a,ha,he⟩ := (hf s h).2
    rw [← he, order (carries_cent ha s)]
    exact congrArg (_ * ·) (sigma_conj hs hq (carries_neutral (carries_cent ha s)))

end Langlands.Stabilization.StandardModel.EllipticIndependence
