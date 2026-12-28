import Langlands.Stabilization.StandardModel.TorusIsogeny
import Langlands.Stabilization.StandardModel.ExponentialQuotient

/-! # Pullback of roots for a finite central quotient -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.QuotientRoots

open Endoscopy.Parameter Coefficient WeylCoordinates SigmaRecursion ExponentialQuotient

variable {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}

def point (P : BasedTorus A) : (Fin P.chart.rank → ℂˣ) →* A :=
  (Subgroup.inclusion (P.le.trans (neutral_le_self A))).comp P.chart.coord.toMonoidHom

theorem point_inj (P : BasedTorus A) : Function.Injective (point P) :=
  (Subgroup.inclusion_injective (P.le.trans (neutral_le_self A))).comp P.chart.coord.injective

theorem mem_iff (P : BasedTorus A) (x : A) : x.val ∈ P.T ↔ ∃ z, point P z = x := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := P.chart.coord.surjective ⟨x.val,h⟩
    exact ⟨z,Subtype.ext (congrArg (fun t : P.T => t.val) hz)⟩
  · rintro ⟨z,rfl⟩
    exact (P.chart.coord z).property

def Aligned (q : A →* B) (P : BasedTorus A) (Q : BasedTorus B) : Prop :=
  (P.T.subgroupOf A).map q = Q.T.subgroupOf B

variable {q : A →* B} {P : BasedTorus A} {Q : BasedTorus B}

private theorem coord_pull (hq : CentralQuotient q)
    (f : (Fin P.chart.rank → ℂˣ) →* (Fin Q.chart.rank → ℂˣ))
    (hf : ∀ z, q (point P z) = point Q (f z)) (i : Fin Q.chart.rank) :
    ∃ a, ∀ z, torusCharacter a z = (f z i).val := by
  have he (j k) : (fun z => (Q.chart.coord (f z)).val.val j k) ∈ functions P.chart.rank := by
    obtain ⟨p,hp⟩ := hq.2.2 j k
    have h (z) : MvPolynomial.eval (matrixCoords (P.chart.coord z).val) p =
        (Q.chart.coord (f z)).val.val j k :=
      (hp (point P z)).trans (congrArg (fun x : B => x.val.val j k) (hf z))
    rw [← funext h]
    exact eval_mem p _ (entries P.chart)
  have hc (u) : (fun z => matrixCoords (Q.chart.coord (f z)).val u) ∈
      functions P.chart.rank := by
    rcases u with ⟨_|_,j,k⟩
    · have h := invert (he j k)
      simp only [map_inv,Subgroup.coe_inv] at h
      exact h
    · exact he j k
  let g : (Fin P.chart.rank → ℂˣ) →* ℂ :=
    { toFun z := (f z i).val
      map_one' := by simp
      map_mul' x y := by simp }
  apply monomial g
  obtain ⟨p,hp⟩ := Q.chart.inverse_regular i
  have h (z) : MvPolynomial.eval (matrixCoords (Q.chart.coord (f z)).val) p = g z := by
    specialize hp (Q.chart.coord (f z))
    simp only [MulEquiv.symm_apply_apply] at hp
    exact hp
  rw [← funext h]
  exact eval_mem p _ hc

theorem isogeny [Finite q.ker] (hq : CentralQuotient q) (h : Aligned q P Q) :
    ∃ F : TorusIsogeny P.chart.rank Q.chart.rank, ∀ z, q (point P z) = point Q (F.points z) := by
  have hex (z) : ∃ u, point Q u = q (point P z) := by
    apply (mem_iff _ _).mp
    change q (point P z) ∈ Q.T.subgroupOf B
    rw [← h]
    exact ⟨_,(P.chart.coord z).property,rfl⟩
  choose g hg using hex
  let f : (Fin P.chart.rank → ℂˣ) →* (Fin Q.chart.rank → ℂˣ) :=
    { toFun := g
      map_one' := point_inj Q (by rw [hg,map_one,map_one,map_one])
      map_mul' x y := point_inj Q (by rw [hg,map_mul,map_mul,map_mul,hg,hg]) }
  have hf (z) : q (point P z) = point Q (f z) := (hg z).symm
  have ho : Function.Surjective f := by
    intro y
    have hy : point Q y ∈ Q.T.subgroupOf B := (Q.chart.coord y).property
    rw [← h] at hy
    obtain ⟨x,hx,he⟩ := hy
    obtain ⟨z,rfl⟩ := (mem_iff P x).mp hx
    exact ⟨z,point_inj Q ((hf z).symm.trans he)⟩
  let k (z : f.ker) : q.ker := ⟨point P z.val,by
    rw [MonoidHom.mem_ker,hf,MonoidHom.mem_ker.mp z.property,map_one]⟩
  have hk : Finite f.ker := Finite.of_injective k fun _ _ he =>
    Subtype.ext (point_inj P (congrArg (fun u : q.ker => u.val) he))
  choose l hl using pull_of_coordinates f (coord_pull hq f hf)
  let L : (Fin Q.chart.rank → ℤ) →+ (Fin P.chart.rank → ℤ) :=
    { toFun := l
      map_zero' := character_inj fun z => by rw [hl]; simp [torusCharacter]
      map_add' a b := character_inj fun z => by rw [hl,character_add,character_add,hl,hl] }
  exact ⟨⟨f,ho,hk,L.toIntLinearMap,hl⟩,hf⟩

variable {F : TorusIsogeny P.chart.rank Q.chart.rank}

theorem roots (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q)
    (hf : ∀ z, q (point P z) = point Q (F.points z)) (a : Fin P.chart.rank → ℤ) :
    IsRoot (neutral A) P.chart a ↔
      ∃ b, IsRoot (neutral B) Q.chart b ∧ F.lattice b = a := by
  let _ := CentralClassWeights.ker_finite ha hq
  rw [ha.2.1,hb.2.1]
  constructor
  · rintro ⟨ha0,V,hv0,hv,he⟩
    obtain ⟨W,hw⟩ := forward ha.1.1 hq hv
    have hw0 : W ≠ 0 := mt (hw.zero_iff ha.1.1 hb.1.1).mpr hv0
    have he' (z) : (point Q (F.points z)).val.val * W =
        torusCharacter a z • (W * (point Q (F.points z)).val.val) := by
      rw [← hf]
      exact (hw.weight ha.1.1 hb.1.1 (point P z) _).mp (he z)
    obtain ⟨b,hb'⟩ := F.descend a (by
      intro z hz
      have h := he' z
      rw [hz,map_one,Subgroup.coe_one,Units.val_one,one_mul,mul_one] at h
      exact smul_left_injective ℂ hw0 (h.symm.trans (one_smul ℂ W).symm))
    refine ⟨b,⟨fun h => ha0 (hb'.symm.trans (by rw [h,map_zero])),W,hw0,hw.target,?_⟩,hb'⟩
    intro u
    obtain ⟨z,rfl⟩ := F.onto u
    rw [← F.pairing,hb']
    exact he' z
  · rintro ⟨b,⟨hb0,W,hw0,hw,he⟩,rfl⟩
    obtain ⟨V,hv⟩ := backward ha hb hq hw
    refine ⟨fun h => hb0 (F.inj (h.trans (map_zero F.lattice).symm)),V,
      mt (hv.zero_iff ha.1.1 hb.1.1).mp hw0,hv.source,?_⟩
    intro z
    rw [F.pairing]
    apply (hv.weight ha.1.1 hb.1.1 (point P z) _).mpr
    rw [hf]
    exact he _

private theorem transpose_pair {d e : ℕ} (L : (Fin e → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (v : Fin d → ℝ) :
    ∃ w : Fin e → ℝ, ∀ b, (∑ j, (b j : ℝ) * w j) = ∑ i, (L b i : ℝ) * v i := by
  refine ⟨fun j => ∑ i, (L (Pi.single j 1) i : ℝ) * v i,fun b => ?_⟩
  have hb : ∑ j, b j • (Pi.single j 1 : Fin e → ℤ) = b := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [← hb]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,
    Int.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem orient (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q)
    (D : WeylFibre A A) (E : WeylFibre B B) (h : Aligned q D.base E.base) :
    ∃ (E' : WeylFibre B B) (F : TorusIsogeny D.base.chart.rank E'.base.chart.rank),
      (∀ z, q (point D.base z) = point E'.base (F.points z)) ∧
      ∀ b, b ∈ E'.base.positive ↔ F.lattice b ∈ D.base.positive := by
  let _ := CentralClassWeights.ker_finite ha hq
  obtain ⟨F,hf⟩ := isogeny hq h
  let U := D.base.positive.preimage F.lattice F.inj.injOn
  obtain ⟨v,hr,hv⟩ := D.base.chamber
  obtain ⟨w,hw⟩ := transpose_pair F.lattice v
  have he (b) : IsRoot (neutral A) D.base.chart (F.lattice b) ↔
      IsRoot (neutral B) E.base.chart b := by
    rw [roots ha hb hq hf]
    exact ⟨fun ⟨c,hc,he⟩ => F.inj he ▸ hc,fun h => ⟨b,h,rfl⟩⟩
  let Q' : BasedTorus B := { E.base with
    positive := U
    chamber := by
      refine ⟨w,fun b h => ?_,fun b => ?_⟩
      · rw [hw]; exact hr _ ((he b).mpr h)
      · rw [hw,Finset.mem_preimage,hv,he] }
  let E' : WeylFibre B B :=
    { base := Q'
      W := E.W
      finite := E.finite
      rep := E.rep
      mem := E.mem
      complete := E.complete
      action := E.action
      induced := E.induced }
  exact ⟨E',F,hf,fun _ => Finset.mem_preimage (hf := F.inj.injOn)⟩

theorem signs (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q)
    (hf : ∀ z, q (point P z) = point Q (F.points z))
    (hp : ∀ b, b ∈ Q.positive ↔ F.lattice b ∈ P.positive)
    {M : Matrix (Fin P.chart.rank) (Fin P.chart.rank) ℤ}
    {N : Matrix (Fin Q.chart.rank) (Fin Q.chart.rank) ℤ}
    (hm : ∀ b, M.mulVec (F.lattice b) = F.lattice (N.mulVec b)) :
    rootSign P.positive M = rootSign Q.positive N := by
  unfold rootSign
  congr 1
  symm
  refine Finset.card_bij (fun b _ => F.lattice b) ?_ (fun _ _ _ _ h => F.inj h) ?_
  · intro b h
    simpa only [Finset.mem_filter,hp,map_neg,hm] using h
  · intro a h
    obtain ⟨v,_,hv⟩ := P.chamber
    have hr := ((hv a).mp (Finset.mem_filter.mp h).1).1
    obtain ⟨b,_,rfl⟩ := (roots ha hb hq hf a).mp hr
    exact ⟨b,by simpa only [Finset.mem_filter,hp,map_neg,hm] using h,rfl⟩

end Langlands.Stabilization.StandardModel.QuotientRoots
