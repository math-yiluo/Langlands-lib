import Langlands.Stabilization.StandardModel.SliceFixed

/-! The nonzero weights of a torus together with the eigenvalue of an inverse translate. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceSpectrum

open Endoscopy.Parameter Coefficient SigmaRecursion CentralQuotientReduction MatrixTangentLie
  WeylCoordinates RootParity
open WeylDisplacement (point)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s t b : ComplexGL n}

abbrev Label (P : BasedTorus A) := (Fin P.chart.rank → ℤ) × ℂ

def occurs (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (t : ComplexGL n) (p : Label P) : Prop :=
  p.1 ≠ 0 ∧ ∃ X : TangentExp.Mat n, X ≠ 0 ∧ Tangent (neutral G) X ∧
    (∀ z, (P.chart.coord z).val.val * X = torusCharacter p.1 z • (X * (P.chart.coord z).val.val)) ∧
    adj t⁻¹ X = p.2 • X

def positive (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (a : Fin P.chart.rank → ℤ) : Prop :=
  0 < ∑ i, (a i : ℝ) * (TorusChamber.chamber (neutral G) P.chart).choose i

variable {P : BasedTorus A} {p : Label P}

theorem occurs.root (h : occurs G P t p) : IsRoot (neutral G) P.chart p.1 := by
  obtain ⟨hn,X,hx,ht,hw,_⟩ := h
  exact ⟨hn,X,hx,ht,hw⟩

theorem adj_smul (t : ComplexGL n) (c : ℂ) (X : TangentExp.Mat n) :
    adj t (c • X) = c • adj t X := by rw [adj,Matrix.mul_smul,Matrix.smul_mul,adj]

theorem occurs.pow (h : occurs G P t p) {k : ℕ} (hp : t^k = 1) : p.2^k = 1 := by
  obtain ⟨_,X,hx,_,_,he⟩ := h
  have aux (i : ℕ) : adj (t⁻¹^i) X = p.2^i • X := by
    induction i with
    | zero => simp [adj_one]
    | succ i ih => rw [pow_succ,adj_mul,he,adj_smul,ih,smul_smul,mul_comm,pow_succ]
  apply smul_left_injective ℂ hx
  change p.2^k • X = (1 : ℂ) • X
  rw [← aux,inv_pow,hp,inv_one,adj_one,one_smul]

theorem occurs.ne (h : occurs G P t p) : p.2 ≠ 0 := by
  obtain ⟨_,X,hx,_,_,he⟩ := h
  intro hz
  have h := congrArg (adj t) he
  rw [← adj_mul,mul_inv_cancel,adj_one,hz,zero_smul] at h
  exact hx (by simpa [adj] using h)

theorem finite (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (hf : IsOfFinOrder t) :
    {p | occurs G P t p}.Finite := by
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  have ha : Set.Finite {a | IsRoot (neutral G) P.chart a} :=
    Set.finite_coe_iff.mp (TorusChamber.finite_roots _ _)
  refine (ha.prod (Polynomial.nthRootsFinset k (1 : ℂ)).finite_toSet).subset ?_
  exact fun _ h => ⟨occurs.root h,(Polynomial.mem_nthRootsFinset hk _).mpr (occurs.pow h hp)⟩

theorem weight (ha : Algebraic G) (P : BasedTorus A) (t) (z) (a) :
    IsRoot (neutral (cent G (t*point P z))) P.chart a ↔ occurs G P t (a,chi a z) := by
  have h1 : neutral (cent G (t*point P z)) ≤ neutral G := (neutral_le_self _).trans inf_le_left
  have he : cent G (t*point P z) = cent (neutral G) (t*point P z) :=
    (ComponentCentralizer.cent_neutral G _).symm
  constructor
  · rintro ⟨hn,X,hx,ht,hw⟩
    refine ⟨hn,X,hx,fun p hp => ht p (fun x h => hp x (h1 h)),hw,?_⟩
    rw [he] at ht
    have h := congrArg (adj t⁻¹) (CentralizerReductive.fixed ha.neutral (neutral_idem G) ht).symm
    rw [← adj_mul,inv_mul_cancel_left] at h
    exact h.trans (WeylRestriction.adj_weight P hw z)
  · rintro ⟨hn,X,hx,ht,hw,hx'⟩
    rw [he]
    refine ⟨hn,X,hx,CentralizerReductive.tangent ha.neutral (neutral_idem G) ht ?_,hw⟩
    have h : adj (point P z) X = adj t⁻¹ X := (WeylRestriction.adj_weight P hw z).trans hx'.symm
    rw [adj_mul,h,← adj_mul,mul_inv_cancel,adj_one]

theorem roots (ha : Algebraic G) (D : WeylFibre A A) (t) (z) (a) :
    a ∈ SliceNormalizer.roots G D (t * point D.base z) ↔
      occurs G D.base t (a,chi a z) ∧ positive G D.base a := by
  simp only [SliceNormalizer.roots,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  rw [weight ha]
  rfl

theorem forward (hb : b ∈ G) (hc : b*t = t*b) (F : Change P.chart P.chart b)
    (h : occurs G P t p) : occurs G P t (F.lattice p.1,p.2) := by
  obtain ⟨hn,X,hx,ht,hw,he⟩ := h
  refine ⟨fun hz => hn (F.lattice.injective (hz.trans (map_zero F.lattice).symm)),
    adj b X,?_,WeylIndependence.tangent_conj hb ht,?_,?_⟩
  · intro h
    have h' := congrArg (adj b⁻¹) h
    rw [← adj_mul,inv_mul_cancel,adj_one] at h'
    exact hx (by simpa [adj] using h')
  · intro y
    obtain ⟨z,rfl⟩ := F.points.surjective y
    dsimp only
    rw [F.pairing,F.conjugate]
    simp only [adj,Units.val_mul,Matrix.mul_assoc,Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (P.chart.coord z).val.val X,hw z,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  · rw [← adj_mul,← (show Commute b t from hc).inv_right.eq,adj_mul,he,adj_smul]

theorem transform (hb : b ∈ G) (hc : b*t = t*b) (F : Change P.chart P.chart b) (p : Label P) :
    occurs G P t p ↔ occurs G P t (F.lattice p.1,p.2) := by
  refine ⟨forward hb hc F,fun h => ?_⟩
  have h' := forward (G.inv_mem hb) (show Commute b t from hc).inv_left.eq F.symm h
  change occurs G P t (F.lattice.symm (F.lattice p.1),p.2) at h'
  rwa [F.lattice.symm_apply_apply] at h'

def pairs (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (t : ComplexGL n)
    (hf : IsOfFinOrder t) : Finset (Label P) :=
  (finite G P hf).toFinset.filter fun p => occurs G P t (-p.1,p.2⁻¹) ∧ positive G P p.1

theorem mem {hf : IsOfFinOrder t} :
    p ∈ pairs G P t hf ↔ occurs G P t p ∧ occurs G P t (-p.1,p.2⁻¹) ∧ positive G P p.1 := by
  rw [pairs,Finset.mem_filter,Set.Finite.mem_toFinset]; rfl

theorem opposite {a} (h : positive G P a) : ¬positive G P (-a) := by
  unfold positive at *
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_pos]
  exact not_lt_of_ge h.le

theorem dichotomy (h : occurs G P t p) : positive G P p.1 ∨ positive G P (-p.1) := by
  have hn := (TorusChamber.chamber (neutral G) P.chart).choose_spec _ h.root
  unfold positive
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_pos]
  exact (lt_or_gt_of_ne hn).symm

def orient (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (F : Change P.chart P.chart b)
    (p : Label P) : Label P :=
  if positive G P (-F.lattice p.1) then (-F.lattice p.1,p.2⁻¹) else (F.lattice p.1,p.2)

variable {hf : IsOfFinOrder t}

theorem orient_mem (hb : b ∈ G) (hc : b*t = t*b) (F : Change P.chart P.chart b)
    (h : p ∈ pairs G P t hf) : orient G P F p ∈ pairs G P t hf := by
  obtain ⟨h,h',_⟩ := mem.mp h
  have ha := forward hb hc F h
  have ha' := forward hb hc F h'
  simp only [map_neg] at ha'
  rw [mem,orient]
  split
  · exact ⟨ha',by simpa using ha,by assumption⟩
  · exact ⟨ha,ha',(dichotomy ha).resolve_right (by assumption)⟩

theorem orient_inv (F : Change P.chart P.chart b) (h : p ∈ pairs G P t hf) :
    orient G P F.symm (orient G P F p) = p := by
  have hp := (mem.mp h).2.2
  have he : F.symm.lattice = F.lattice.symm := rfl
  by_cases hn : positive G P (-F.lattice p.1) <;> simp [orient,he,hn,hp,opposite hp]

theorem permute (hb : b ∈ G) (hc : b*t = t*b) (F : Change P.chart P.chart b)
    (hf : IsOfFinOrder t) (g : Label P → ℂ) :
    ∏ p ∈ pairs G P t hf, g (orient G P F p) = ∏ p ∈ pairs G P t hf, g p :=
  Finset.prod_bij' (fun p _ => orient G P F p) (fun p _ => orient G P F.symm p)
    (fun _ h => orient_mem hb hc F h)
    (fun _ h => orient_mem (G.inv_mem hb) (show Commute b t from hc).inv_left.eq F.symm h)
    (fun _ h => orient_inv F h) (fun _ h => orient_inv F.symm h) (fun _ _ => rfl)

def parity (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (t : ComplexGL n)
    (hf : IsOfFinOrder t) : Points P.chart.rank →* ℂ :=
  ∏ p ∈ pairs G P t hf, chi p.1

end Langlands.Stabilization.StandardModel.SliceSpectrum
