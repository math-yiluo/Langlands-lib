import Langlands.Stabilization.StandardModel.TorsionExtension

/-! # Coherent vectors in simple root spaces -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.Pinning

open Endoscopy.Parameter Coefficient CentralQuotientReduction WeylCoordinates
  MatrixTangentLie TangentExp MatrixRootLine
open WeylDisplacement (point)
open RootOrientations (Lattice)
open ChartWeyl (Data)

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s : ComplexGL n}
  (Q : BasedTorus G) (F : Change Q.chart Q.chart s)

theorem adj_mem (ha : Algebraic G) (hs : s ∈ G) {a : Lattice Q} {X : Mat n}
    (hx : X ∈ weight ha.neutral Q.chart a) : adj s X ∈ weight ha.neutral Q.chart (F.lattice a) := by
  refine ⟨WeylIndependence.tangent_conj hs hx.1,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := F.points.surjective y
  rw [F.pairing,F.conjugate,adj]
  simp only [Units.val_mul,Matrix.mul_assoc,Units.inv_mul_cancel_left]
  rw [← Matrix.mul_assoc (Q.chart.coord z).val.val X,hx.2 z,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem adj_ne {X : Mat n} (hx : X ≠ 0) (g : ComplexGL n) : adj g X ≠ 0 := by
  intro he
  have h := congrArg (adj g⁻¹) he
  rw [← adj_mul,inv_mul_cancel,adj_one] at h
  exact hx (by simpa [adj] using h)

theorem adj_pow_mem (ha : Algebraic G) (hs : s ∈ G) {a : Lattice Q} {X : Mat n}
    (hx : X ∈ weight ha.neutral Q.chart a) (k : ℕ) :
    adj (s^k) X ∈ weight ha.neutral Q.chart ((F.lattice^k) a) := by
  induction k with
  | zero => simpa [adj_one]
  | succ k ih => rw [pow_succ',pow_succ',adj_mul]; exact adj_mem Q F ha hs ih

theorem scalar_torsion {X : Mat n} (hx : X ≠ 0) (hf : IsOfFinOrder s) {c : ℂ}
    (he : c • X = adj s X) : ∃ u : Roots, u.val.val = c := by
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  have h (j : ℕ) : adj (s^j) X = c^j • X := by
    induction j with
    | zero => simp [adj_one]
    | succ j ih => rw [pow_succ,adj_mul,← he,SliceSpectrum.adj_smul,ih,smul_smul,pow_succ']
  have e : c^k = 1 := smul_left_injective ℂ hx (by
    change c^k • X = (1 : ℂ) • X
    rw [← h,hp,adj_one,one_smul])
  have hc : c ≠ 0 := by rintro rfl; simp [hk.ne'] at e
  exact ⟨⟨Units.mk0 c hc,isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k,hk,Units.ext (by simpa using e)⟩⟩,rfl⟩

def orbit (a : Lattice Q) : Set (Lattice Q) := {b | ∃ k : ℕ, (F.lattice^k) b = a}

theorem orbit_eq (hf : IsOfFinOrder s) (a : Lattice Q) :
    orbit Q F (F.lattice a) = orbit Q F a := by
  obtain ⟨k,hk,hp⟩ := (RegularSlice.change_order Q F hf).exists_pow_eq_one
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  ext b
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨m+j,by rw [pow_add,LinearEquiv.mul_apply,hj,← LinearEquiv.mul_apply,← pow_succ,hp]; rfl⟩
  · rintro ⟨j,hj⟩
    exact ⟨j+1,by rw [pow_succ',LinearEquiv.mul_apply,hj]⟩

variable (U : Data Q)

abbrev simple (i : U.base.support) := U.Φ.root i

theorem vectors (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (σ : Equiv.Perm U.base.support) (he : ∀ i, F.lattice (simple Q U i) = simple Q U (σ i)) :
    ∃ X : U.base.support → Mat n, ∀ i, X i ≠ 0 ∧
      X i ∈ weight hr.1.neutral Q.chart (simple Q U i) ∧
      ∃ c : Roots, c.val.val • X (σ i) = adj s (X i) := by
  let α := simple Q U
  let W := weight hr.1.neutral Q.chart
  let Z (S : Set (Lattice Q)) (Y : Mat n) := Y ≠ 0 ∧ ∃ b ∈ S, Y ∈ W b
  let Y (S : Set (Lattice Q)) := Classical.epsilon (Z S)
  let S (i) := orbit Q F (α i)
  have ha (i) : IsRoot (neutral G) Q.chart (α i) := (U.roots _).mp (Set.mem_range_self _)
  have h (i) : Z (S i) (Y (S i)) := by
    apply Classical.epsilon_spec
    obtain ⟨_,X,hx,ht,he⟩ := ha i
    exact ⟨X,hx,α i,⟨0,by simp⟩,ht,he⟩
  have hm' (i) : ∃ k : ℕ, adj (s^k) (Y (S i)) ∈ W (α i) := by
    obtain ⟨b,⟨k,hk⟩,hb⟩ := (h i).2
    exact ⟨k,hk ▸ adj_pow_mem Q F hr.1 hs hb k⟩
  choose k hX using hm'
  let X (i) := adj (s^k i) (Y (S i))
  have hn (i) : X i ≠ 0 := adj_ne (h i).1 _
  refine ⟨X,fun i => ⟨hn i,hX i,?_⟩⟩
  have hd : Module.finrank ℂ (W (α (σ i))) = 1 := (MatrixRootLine.line hm hw
    (TorusCentralizer.neutral_reductive hr) (neutral_idem _) Q.chart Q.le Q.maximal (ha _)).2
  have ht : adj s (X i) ∈ W (α (σ i)) := by
    have e := adj_mem Q F hr.1 hs (hX i)
    rw [show F.lattice (α i) = α (σ i) from he i] at e
    exact e
  let v : W (α (σ i)) := ⟨X (σ i),hX _⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v
    (fun e => hn (σ i) (congrArg Subtype.val e))).mp hd ⟨_,ht⟩
  have hc' : c • X (σ i) = adj s (X i) := congrArg Subtype.val hc
  have hs' : S (σ i) = S i := by
    unfold S α
    rw [← he,orbit_eq Q F hf]
  let g := s ^ (k i + 1) * (s ^ k (σ i))⁻¹
  have hg : IsOfFinOrder g := ((Commute.refl s).pow_pow _ _).inv_right.isOfFinOrder_mul
    hf.pow hf.pow.inv
  have hgv : c • X (σ i) = adj g (X (σ i)) := by
    rw [hc']
    unfold g X
    rw [hs',← adj_mul,← adj_mul,inv_mul_cancel_right,pow_succ']
  obtain ⟨u,hu⟩ := scalar_torsion (hn _) hg hgv
  exact ⟨u,hu.symm ▸ hc'⟩

end Langlands.Stabilization.StandardModel.Pinning
