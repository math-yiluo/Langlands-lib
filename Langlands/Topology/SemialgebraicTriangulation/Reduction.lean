import Langlands.Topology.CompactRealAlgebraicTriangulation
import Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivision
import Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacency
import Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShear
import Langlands.Topology.SemialgebraicTriangulation.SectionLift
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Finite triangulation of compact real algebraic sets from four statements

This module proves that `CylindricalAdjacencyStatement`, `BarycentricSubdivisionStatement`,
`QuasiMonicShearStatement` and `SectionLiftTriangulationStatement` together imply
`Langlands.Topology.CompactRealAlgebraicTriangulationStatement`: the proposition
`CompactRealAlgebraicTriangulationReductionStatement` and its proof
`compactRealAlgebraicTriangulationReduction`, at the end of the file.

The proof follows Coste's proof of the triangulation theorem (M. Coste, *An introduction to
semialgebraic geometry*, 2002, Theorem 3.12), by induction on the dimension: a compact set
`S ⊆ ℝ^n` that is saturated for a finite family `P` of polynomials (every preconnected set
on which each member of `P` has constant sign and which meets `S` lies in `S`) is
homeomorphic to the realization of a finite simplicial complex such that each member of `P`
has constant sign on the image of every open simplex (`signTriangulable`). -/

noncomputable section

open scoped BigOperators
open MvPolynomial AbstractSimplicialComplex Topology Filter

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

/-! ### Derivatives in the fibre variable -/

/-- `finSuccEquiv` turns the partial derivative `∂/∂X 0` into the derivative of polynomials
in `X 0` over the polynomials in the remaining variables. -/
theorem finSuccEquiv_pderiv_zero {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℝ) :
    finSuccEquiv ℝ n (pderiv 0 q) = Polynomial.derivative (finSuccEquiv ℝ n q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, show (C a : MvPolynomial (Fin (n + 1)) ℝ) = algebraMap ℝ _ a from rfl,
      AlgEquiv.commutes, Polynomial.algebraMap_apply, Polynomial.derivative_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul, hp]
    cases i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero]; ring
    | succ j =>
      simp [finSuccEquiv_X_succ, pderiv_X, Fin.succ_ne_zero]
      exact mul_comm _ _

theorem finSuccEquiv_iterate_pderiv_zero {n : ℕ} (k : ℕ) (q : MvPolynomial (Fin (n + 1)) ℝ) :
    finSuccEquiv ℝ n ((⇑(pderiv (0 : Fin (n + 1))))^[k] q) =
      Polynomial.derivative^[k] (finSuccEquiv ℝ n q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, finSuccEquiv_pderiv_zero]

/-- A polynomial in `X 0, …, X n` is quasi-monic in `X 0` when, as a polynomial in `X 0` with
coefficients in the polynomials of the remaining variables, its leading coefficient is a
nonzero constant. -/
def IsQuasiMonic {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ (finSuccEquiv ℝ n q).leadingCoeff = C c

theorem IsQuasiMonic.ne_zero {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : IsQuasiMonic q) :
    q ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc, h⟩ := hq
  have h' : C c = (0 : MvPolynomial (Fin n) ℝ) := by rw [← h]; simp
  exact hc (by simpa using h')

theorem IsQuasiMonic.pderiv_zero {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℝ}
    (hq : IsQuasiMonic q) (h0 : pderiv 0 q ≠ 0) : IsQuasiMonic (pderiv 0 q) := by
  obtain ⟨c, hc, hlc⟩ := hq
  have hd : (finSuccEquiv ℝ n q).natDegree ≠ 0 := by
    intro hd
    apply h0
    apply (finSuccEquiv ℝ n).injective
    rw [finSuccEquiv_pderiv_zero, map_zero, Polynomial.derivative_of_natDegree_zero hd]
  set f := finSuccEquiv ℝ n q with hf
  set d := f.natDegree with hdd
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)
  have hcd : c * (d : ℝ) ≠ 0 := mul_ne_zero hc (Nat.cast_ne_zero.mpr hd)
  have hcoeff : (Polynomial.derivative f).coeff (d - 1) = C (c * (d : ℝ)) := by
    have hcast : ((d - 1 : ℕ) : MvPolynomial (Fin n) ℝ) + 1 = (d : MvPolynomial (Fin n) ℝ) := by
      rw [← Nat.cast_add_one, hd1]
    rw [Polynomial.coeff_derivative, hcast, hd1]
    change f.leadingCoeff * (d : MvPolynomial (Fin n) ℝ) = _
    rw [hlc, map_mul, map_natCast]
  have hne : (Polynomial.derivative f).coeff (d - 1) ≠ 0 := by
    rw [hcoeff]
    exact fun h => hcd (MvPolynomial.C_eq_zero.mp h)
  have hnd : (Polynomial.derivative f).natDegree = d - 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_derivative_le f) hne
  refine ⟨c * (d : ℝ), hcd, ?_⟩
  rw [finSuccEquiv_pderiv_zero, ← hf, Polynomial.leadingCoeff, hnd, hcoeff]

theorem IsQuasiMonic.iterate_pderiv_zero {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℝ}
    (hq : IsQuasiMonic q) (k : ℕ) (h0 : (⇑(pderiv (0 : Fin (n + 1))))^[k] q ≠ 0) :
    IsQuasiMonic ((⇑(pderiv (0 : Fin (n + 1))))^[k] q) := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h0 ⊢
    refine (ih fun h => h0 ?_).pderiv_zero h0
    rw [h, map_zero]

/-- A finite family of quasi-monic polynomials lies in a finite family of quasi-monic
polynomials closed under `∂/∂X 0` (apart from the zero polynomial). -/
theorem exists_pderiv_closed {n : ℕ} (P : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    (hP : ∀ p ∈ P, IsQuasiMonic p) :
    ∃ Q : Finset (MvPolynomial (Fin (n + 1)) ℝ), (∀ q ∈ Q, IsQuasiMonic q) ∧
      (∀ q ∈ Q, pderiv 0 q ≠ 0 → pderiv 0 q ∈ Q) ∧ P ⊆ Q := by
  classical
  set D : ℕ := P.sup fun p => (finSuccEquiv ℝ n p).natDegree
  refine ⟨((Finset.range (D + 1)).biUnion fun k =>
      P.image (⇑(pderiv (0 : Fin (n + 1))))^[k]).filter (· ≠ 0), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hq
    obtain ⟨⟨k, -, p, hp, rfl⟩, hne⟩ := hq
    exact (hP p hp).iterate_pderiv_zero k hne
  · intro q hq hq0
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range] at hq ⊢
    obtain ⟨⟨k, hk, p, hp, rfl⟩, -⟩ := hq
    refine ⟨⟨k + 1, ?_, p, hp, Function.iterate_succ_apply' _ _ _⟩, hq0⟩
    by_contra hlt
    apply hq0
    rw [← Function.iterate_succ_apply' (⇑(pderiv (0 : Fin (n + 1)))) k p]
    apply (finSuccEquiv ℝ n).injective
    rw [finSuccEquiv_iterate_pderiv_zero, map_zero]
    apply Polynomial.iterate_derivative_eq_zero
    have : (finSuccEquiv ℝ n p).natDegree ≤ D :=
      Finset.le_sup (f := fun p => (finSuccEquiv ℝ n p).natDegree) hp
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact ⟨⟨0, Nat.succ_pos _, p, hp, rfl⟩, (hP p hp).ne_zero⟩

/-! ### Cells over a preconnected base -/

theorem sign_sub_eq_of_strictMono {l : ℕ} {f g : Fin l → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (i j : Fin l) :
    SignType.sign (f i - f j) = SignType.sign (g i - g j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sign_neg (sub_neg.mpr (hf h)), sign_neg (sub_neg.mpr (hg h))]
  · simp
  · rw [sign_pos (sub_pos.mpr (hf h)), sign_pos (sub_pos.mpr (hg h))]

theorem sign_sub_of_mem_uIcc {a b c r : ℝ} (hr : r ∈ Set.uIcc a b)
    (h : SignType.sign (a - c) = SignType.sign (b - c)) :
    SignType.sign (r - c) = SignType.sign (a - c) := by
  have key : ∀ {u v : ℝ}, u ≤ r → r ≤ v → SignType.sign (u - c) = SignType.sign (v - c) →
      SignType.sign (r - c) = SignType.sign (u - c) := by
    intro u v hu hv huv
    rcases lt_trichotomy u c with h' | h' | h'
    · have hv' : v < c := by
        rw [sign_neg (sub_neg.mpr h')] at huv
        exact sub_neg.mp (sign_eq_neg_one_iff.mp huv.symm)
      rw [sign_neg (sub_neg.mpr h'), sign_neg (sub_neg.mpr (by linarith))]
    · have hv' : v = c := by
        rw [h', sub_self, sign_zero] at huv
        exact sub_eq_zero.mp (sign_eq_zero_iff.mp huv.symm)
      have : r = c := by linarith
      rw [this, h']
    · rw [sign_pos (sub_pos.mpr h'), sign_pos (sub_pos.mpr (by linarith))]
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key h1 h2 h
  · rw [key h1 h2 h.symm]
    exact h.symm

/-- Over a set on which finitely many continuous functions are strictly ordered, every sign
pattern relative to them that occurs over one point occurs along a continuous section. -/
theorem exists_continuousOn_section {X : Type*} [TopologicalSpace X] {Z : Set X} {l : ℕ}
    {ξ : Fin l → X → ℝ} (hc : ∀ j, ContinuousOn (ξ j) Z)
    (hm : ∀ x ∈ Z, StrictMono fun j => ξ j x) {x₀ : X} (hx₀ : x₀ ∈ Z) (t₀ : ℝ) :
    ∃ s : X → ℝ, ContinuousOn s Z ∧
      ∀ x ∈ Z, ∀ j, SignType.sign (s x - ξ j x) = SignType.sign (t₀ - ξ j x₀) := by
  classical
  by_cases hE : ∃ i, ξ i x₀ = t₀
  · obtain ⟨i, rfl⟩ := hE
    exact ⟨ξ i, hc i, fun x hx j => sign_sub_eq_of_strictMono (hm x hx) (hm x₀ hx₀) i j⟩
  push Not at hE
  by_cases hA : ∃ a, ξ a x₀ < t₀
  · by_cases hB : ∃ b, t₀ < ξ b x₀
    · let A := Finset.univ.filter fun j => ξ j x₀ < t₀
      let B := Finset.univ.filter fun j => t₀ < ξ j x₀
      have hAn : A.Nonempty := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      have hBn : B.Nonempty := by
        obtain ⟨b, hb⟩ := hB
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
      set a := A.max' hAn
      set b := B.min' hBn
      have ha : ξ a x₀ < t₀ := (Finset.mem_filter.mp (A.max'_mem hAn)).2
      have hb : t₀ < ξ b x₀ := (Finset.mem_filter.mp (B.min'_mem hBn)).2
      have hab : a < b := (hm x₀ hx₀).lt_iff_lt.mp (ha.trans hb)
      refine ⟨fun x => (ξ a x + ξ b x) / 2, ((hc a).add (hc b)).div_const 2,
        fun x hx j => ?_⟩
      have hmx := hm x hx
      have hab' : ξ a x < ξ b x := hmx hab
      rcases lt_or_gt_of_ne (hE j) with hj | hj
      · have hja : j ≤ a := A.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have := hmx.monotone hja
        rw [sign_pos (sub_pos.mpr hj), sign_pos (sub_pos.mpr (by simp only; linarith))]
      · have hbj : b ≤ j := B.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have := hmx.monotone hbj
        rw [sign_neg (sub_neg.mpr hj), sign_neg (sub_neg.mpr (by simp only; linarith))]
    · push Not at hB
      obtain ⟨a, -⟩ := hA
      have hl : 0 < l := Fin.pos a
      let last : Fin l := ⟨l - 1, by omega⟩
      refine ⟨fun x => ξ last x + 1, (hc last).add continuousOn_const, fun x hx j => ?_⟩
      have hjl : j ≤ last := Fin.le_def.mpr (by simp only [last]; omega)
      have := (hm x hx).monotone hjl
      rw [sign_pos (sub_pos.mpr (lt_of_le_of_ne (hB j) (hE j))),
        sign_pos (sub_pos.mpr (by simp only; linarith))]
  · push Not at hA
    by_cases hl : l = 0
    · exact ⟨fun _ => 0, continuousOn_const, fun x _ j => absurd j.isLt (by omega)⟩
    · let first : Fin l := ⟨0, by omega⟩
      refine ⟨fun x => ξ first x - 1, (hc first).sub continuousOn_const, fun x hx j => ?_⟩
      have hfj : first ≤ j := Fin.le_def.mpr (Nat.zero_le _)
      have := (hm x hx).monotone hfj
      rw [sign_neg (sub_neg.mpr (lt_of_le_of_ne (hA j) (hE j).symm)),
        sign_neg (sub_neg.mpr (by simp only; linarith))]

/-- The cell over `Z` of the points of `ℝ^(n+1)` whose first coordinate has, relative to the
functions `ξ j` at the remaining coordinates, the same signs as `t₀` relative to the `ξ j x₀`. -/
def cellOver {n l : ℕ} (Z : Set (Fin n → ℝ)) (ξ : Fin l → (Fin n → ℝ) → ℝ)
    (x₀ : Fin n → ℝ) (t₀ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {w | Fin.tail w ∈ Z ∧ ∀ j, SignType.sign (w 0 - ξ j (Fin.tail w)) =
    SignType.sign (t₀ - ξ j x₀)}

theorem cons_mem_cellOver {n l : ℕ} {Z : Set (Fin n → ℝ)} {ξ : Fin l → (Fin n → ℝ) → ℝ}
    {x₀ : Fin n → ℝ} {t₀ : ℝ} {x : Fin n → ℝ} {t : ℝ} :
    (Fin.cons t x : Fin (n + 1) → ℝ) ∈ cellOver Z ξ x₀ t₀ ↔
      x ∈ Z ∧ ∀ j, SignType.sign (t - ξ j x) = SignType.sign (t₀ - ξ j x₀) := by
  simp only [cellOver, Set.mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero]

theorem isPreconnected_cellOver {n l : ℕ} {Z : Set (Fin n → ℝ)} (hZ : IsPreconnected Z)
    {ξ : Fin l → (Fin n → ℝ) → ℝ} (hc : ∀ j, ContinuousOn (ξ j) Z)
    (hm : ∀ x ∈ Z, StrictMono fun j => ξ j x) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Z) (t₀ : ℝ) :
    IsPreconnected (cellOver Z ξ x₀ t₀) := by
  obtain ⟨s, hs, hsm⟩ := exists_continuousOn_section hc hm hx₀ t₀
  set G := (fun x => (Fin.cons (s x) x : Fin (n + 1) → ℝ)) '' Z
  have hGc : IsPreconnected G := hZ.image _ (ContinuousOn.finCons hs continuousOn_id)
  have hGW : G ⊆ cellOver Z ξ x₀ t₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact cons_mem_cellOver.mpr ⟨hx, hsm x hx⟩
  have hseg : ∀ w ∈ cellOver Z ξ x₀ t₀, ∃ T ⊆ cellOver Z ξ x₀ t₀,
      IsPreconnected T ∧ w ∈ T ∧ (T ∩ G).Nonempty := by
    intro w hw
    obtain ⟨hwZ, hwsign⟩ := hw
    refine ⟨(fun r : ℝ => (Fin.cons r (Fin.tail w) : Fin (n + 1) → ℝ)) ''
      Set.uIcc (w 0) (s (Fin.tail w)), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      refine cons_mem_cellOver.mpr ⟨hwZ, fun j => ?_⟩
      rw [sign_sub_of_mem_uIcc hr ((hwsign j).trans (hsm _ hwZ j).symm)]
      exact hwsign j
    · exact isPreconnected_uIcc.image _
        (Continuous.finCons (A := fun _ => ℝ) continuous_id continuous_const).continuousOn
    · exact ⟨w 0, Set.left_mem_uIcc, Fin.cons_self_tail w⟩
    · exact ⟨_, ⟨s (Fin.tail w), Set.right_mem_uIcc, rfl⟩, ⟨Fin.tail w, hwZ, rfl⟩⟩
  apply isPreconnected_of_forall_pair
  intro w hw w' hw'
  obtain ⟨T, hTW, hT, hwT, hTG⟩ := hseg w hw
  obtain ⟨T', hTW', hT', hwT', hTG'⟩ := hseg w' hw'
  refine ⟨T ∪ G ∪ T', Set.union_subset (Set.union_subset hTW hGW) hTW',
    Or.inl (Or.inl hwT), Or.inr hwT', ?_⟩
  refine (hT.union' hTG hGc).union' ?_ hT'
  obtain ⟨p, hpT', hpG⟩ := hTG'
  exact ⟨p, Or.inr hpG, hpT'⟩

theorem exists_mem_cellOver {n l : ℕ} {Z : Set (Fin n → ℝ)}
    {ξ : Fin l → (Fin n → ℝ) → ℝ} (hc : ∀ j, ContinuousOn (ξ j) Z)
    (hm : ∀ x ∈ Z, StrictMono fun j => ξ j x) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Z) (t₀ : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Z) : ∃ w ∈ cellOver Z ξ x₀ t₀, Fin.tail w = x := by
  obtain ⟨s, -, hsm⟩ := exists_continuousOn_section hc hm hx₀ t₀
  exact ⟨Fin.cons (s x) x, cons_mem_cellOver.mpr ⟨hx, hsm x hx⟩, Fin.tail_cons _ _⟩

/-! ### Open simplices of a barycentric realization -/

theorem isPreconnected_openSimplex {m : ℕ} (L : AbstractSimplicialComplex (Fin m))
    (τ : Finset (Fin m)) :
    IsPreconnected {x : L.FiniteRealization | positiveCoordinates x.1 = τ} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  apply Convex.isPreconnected
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hx : positiveCoordinates x.1 = τ := hx
  have hy : positiveCoordinates y.1 = τ := hy
  have hpc : positiveCoordinates (a • x.1 + b • y.1) = τ := by
    ext v
    rw [mem_positiveCoordinates]
    have hxv := x.2.1 v
    have hyv := y.2.1 v
    have hx' : 0 < x.1 v ↔ v ∈ τ := by rw [← hx, mem_positiveCoordinates]
    have hy' : 0 < y.1 v ↔ v ∈ τ := by rw [← hy, mem_positiveCoordinates]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h
      by_contra hv
      have h1 : x.1 v = 0 := le_antisymm (not_lt.mp (mt hx'.mp hv)) hxv
      have h2 : y.1 v = 0 := le_antisymm (not_lt.mp (mt hy'.mp hv)) hyv
      rw [h1, h2] at h
      simp at h
    · intro hv
      have h1 := hx'.mpr hv
      have h2 := hy'.mpr hv
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this
        simpa using h2
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb hyv)
  refine ⟨⟨a • x.1 + b • y.1, fun v => ?_, ?_, ?_⟩, hpc, rfl⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (x.2.1 v)) (mul_nonneg hb (y.2.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, x.2.2.1, y.2.2.1]
    linarith
  · rw [hpc, ← hx]
    exact x.2.2.2

theorem mem_closure_openSimplex {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
    {τ : Finset (Fin m)} (hτ : τ ∈ L) (x : L.FiniteRealization)
    (hx : positiveCoordinates x.1 ⊆ τ) :
    x ∈ closure {y : L.FiniteRealization | positiveCoordinates y.1 = τ} := by
  classical
  have hne : τ.Nonempty := (L.isRelLowerSet_faces hτ).1
  have hcard : (0 : ℝ) < τ.card := by exact_mod_cast hne.card_pos
  set b : Fin m → ℝ := fun v => if v ∈ τ then (τ.card : ℝ)⁻¹ else 0 with hb
  have hb0 : ∀ v, 0 ≤ b v := fun v => by
    simp only [hb]
    split_ifs <;> positivity
  have hbsum : ∑ v, b v = 1 := by
    rw [hb, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 →
      (1 - s) • x.1 + s • b ∈ realizationSet L ∧
        positiveCoordinates ((1 - s) • x.1 + s • b) = τ := by
    intro s hs0 hs1
    have hpc : positiveCoordinates ((1 - s) • x.1 + s • b) = τ := by
      ext v
      rw [mem_positiveCoordinates]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · intro h
        by_contra hv
        have hxv : x.1 v = 0 := by
          refine le_antisymm (not_lt.mp fun hpos => hv (hx ?_)) (x.2.1 v)
          exact (mem_positiveCoordinates _ _).mpr hpos
        simp [hxv, hb, hv] at h
      · intro hv
        have hbv : b v = (τ.card : ℝ)⁻¹ := by simp [hb, hv]
        have : 0 < b v := by rw [hbv]; positivity
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (x.2.1 v)) (mul_pos hs0 this)
    refine ⟨⟨fun v => ?_, ?_, ?_⟩, hpc⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (x.2.1 v)) (mul_nonneg hs0.le (hb0 v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, x.2.2.1, hbsum]
      ring
    · rw [hpc]
      exact hτ
  have hs : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
  let f : ℕ → L.FiniteRealization := fun k =>
    ⟨(1 - 1 / ((k : ℝ) + 1)) • x.1 + (1 / ((k : ℝ) + 1)) • b, (key _ (hs k).1 (hs k).2).1⟩
  apply mem_closure_of_tendsto (f := f) (b := atTop)
  · rw [tendsto_subtype_rng]
    have hcont : Continuous fun s : ℝ => (1 - s) • x.1 + s • b := by fun_prop
    have h0 := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [f, Function.comp_def] using h0
  · exact Eventually.of_forall fun k => (key _ (hs k).1 (hs k).2).2

/-! ### Saturated sets and triangulations adapted to a family of polynomials -/

/-- A set `S ⊆ ℝ^n` is saturated for a finite family `P` of polynomials when every
preconnected set on which each member of `P` has constant sign and which meets `S` lies
in `S`. -/
def SignSaturated {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℝ)) (S : Set (Fin n → ℝ)) :
    Prop :=
  ∀ Z : Set (Fin n → ℝ), IsPreconnected Z →
    (∀ p ∈ P, ∀ x ∈ Z, ∀ y ∈ Z, SignType.sign (eval x p) = SignType.sign (eval y p)) →
    (Z ∩ S).Nonempty → Z ⊆ S

/-- A set `S ⊆ ℝ^n` has a finite triangulation adapted to `P` when it is homeomorphic to the
barycentric realization of a finite simplicial complex such that every member of `P` has
constant sign on the image of each open simplex. -/
def SignTriangulable {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℝ)) (S : Set (Fin n → ℝ)) :
    Prop :=
  ∃ (N : ℕ) (K : AbstractSimplicialComplex (Fin N)) (h : K.FiniteRealization ≃ₜ S),
    ∀ y y' : K.FiniteRealization, positiveCoordinates y.1 = positiveCoordinates y'.1 →
      ∀ p ∈ P, SignType.sign (eval (h y).1 p) = SignType.sign (eval (h y').1 p)

/-- A homeomorphism between subsingleton spaces, given maps in both directions. -/
def homeomorphOfSubsingleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton X] [Subsingleton Y] (f : X → Y) (g : Y → X) : X ≃ₜ Y where
  toFun := f
  invFun := g
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_of_const fun _ _ => Subsingleton.elim _ _
  continuous_invFun := continuous_of_const fun _ _ => Subsingleton.elim _ _

/-- In `ℝ^0` every set has an adapted triangulation: a point or the empty complex. -/
theorem signTriangulable_zero (P : Finset (MvPolynomial (Fin 0) ℝ)) (S : Set (Fin 0 → ℝ)) :
    SignTriangulable P S := by
  have hS : Subsingleton S := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have hsign : ∀ {N : ℕ} {K : AbstractSimplicialComplex (Fin N)}
      (h : K.FiniteRealization ≃ₜ S), ∀ y y' : K.FiniteRealization,
      positiveCoordinates y.1 = positiveCoordinates y'.1 →
      ∀ p ∈ P, SignType.sign (eval (h y).1 p) = SignType.sign (eval (h y').1 p) := by
    intro N K h y y' _ p _
    rw [Subsingleton.elim (h y).1 (h y').1]
  rcases S.eq_empty_or_nonempty with hS0 | ⟨s₀, hs₀⟩
  · have hK : Subsingleton (⊤ : AbstractSimplicialComplex (Fin 0)).FiniteRealization :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact ⟨0, ⊤, homeomorphOfSubsingleton (fun x => absurd x.2.2.1 (by simp))
      (fun s => absurd s.2 (by simp [hS0])), hsign _⟩
  · have hK : Subsingleton (⊤ : AbstractSimplicialComplex (Fin 1)).FiniteRealization := by
      refine ⟨fun a b => Subtype.ext (funext fun v => ?_)⟩
      have ha : a.1 v = 1 := by
        have := a.2.2.1
        rwa [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) v] at this
      have hb : b.1 v = 1 := by
        have := b.2.2.1
        rwa [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) v] at this
      rw [ha, hb]
    let pt : (⊤ : AbstractSimplicialComplex (Fin 1)).FiniteRealization :=
      ⟨fun _ => 1, fun _ => zero_le_one, by simp,
        show (positiveCoordinates fun _ : Fin 1 => (1 : ℝ)).Nonempty from
          ⟨0, (mem_positiveCoordinates _ _).mpr zero_lt_one⟩⟩
    exact ⟨1, ⊤, homeomorphOfSubsingleton (fun _ => ⟨s₀, hs₀⟩) (fun _ => pt), hsign _⟩

/-! ### Lifting over the projection to the base -/

/-- The projection of `S ⊆ ℝ^(n+1)` to the base `ℝ^n`, forgetting the first coordinate. -/
def baseProj {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) : Set (Fin n → ℝ) :=
  (fun w => Fin.tail w) '' S

theorem tail_mem_baseProj {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} {w : Fin (n + 1) → ℝ}
    (hw : w ∈ S) : Fin.tail w ∈ baseProj S :=
  ⟨w, hw, rfl⟩

theorem continuous_tail {n : ℕ} :
    Continuous fun w : Fin (n + 1) → ℝ => (Fin.tail w : Fin n → ℝ) :=
  continuous_pi fun _ => continuous_apply _

theorem isCompact_baseProj {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) :
    IsCompact (baseProj S) :=
  hS.image continuous_tail

/-- Given a homeomorphism `g` from `X` onto the projection of `S ⊆ ℝ^(n+1)` to the base, the
pairs `(x, t)` with `Fin.cons t (g x) ∈ S` form a space homeomorphic to `S`. -/
def liftHomeomorph {X : Type*} [TopologicalSpace X] {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (g : X ≃ₜ baseProj S) :
    {p : X × ℝ | (Fin.cons p.2 (g p.1 : Fin n → ℝ) : Fin (n + 1) → ℝ) ∈ S} ≃ₜ S where
  toFun p := ⟨Fin.cons p.1.2 (g p.1.1 : Fin n → ℝ), p.2⟩
  invFun w := ⟨(g.symm ⟨Fin.tail w.1, tail_mem_baseProj w.2⟩, w.1 0), by
    show (Fin.cons (w.1 0) ((g (g.symm ⟨Fin.tail w.1, tail_mem_baseProj w.2⟩) : baseProj S) :
      Fin n → ℝ) : Fin (n + 1) → ℝ) ∈ S
    simpa only [Homeomorph.apply_symm_apply, Fin.cons_self_tail] using w.2⟩
  left_inv p := by
    obtain ⟨⟨x, t⟩, hp⟩ := p
    apply Subtype.ext
    apply Prod.ext
    · show g.symm _ = x
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      show Fin.tail (Fin.cons t (g x : Fin n → ℝ) : Fin (n + 1) → ℝ) = (g x : Fin n → ℝ)
      exact Fin.tail_cons (α := fun _ => ℝ) _ _
    · show (Fin.cons t (g x : Fin n → ℝ) : Fin (n + 1) → ℝ) 0 = t
      exact Fin.cons_zero _ _
  right_inv w := by
    apply Subtype.ext
    show (Fin.cons (w.1 0) ((g (g.symm ⟨Fin.tail w.1, tail_mem_baseProj w.2⟩) : baseProj S) :
      Fin n → ℝ) : Fin (n + 1) → ℝ) = w.1
    simp only [Homeomorph.apply_symm_apply, Fin.cons_self_tail]
  continuous_toFun :=
    (Continuous.finCons (A := fun _ => ℝ) (continuous_snd.comp continuous_subtype_val)
      (continuous_subtype_val.comp (g.continuous.comp
        (continuous_fst.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun :=
    (Continuous.prodMk (g.symm.continuous.comp
      ((continuous_tail.comp continuous_subtype_val).subtype_mk _))
      ((continuous_apply 0).comp continuous_subtype_val)).subtype_mk _

/-- If a point of a saturated set lies over `Z`, so does the whole cell through it cut out by
the functions `ξ j`, provided the members of a larger family `Q` have constant sign on
cells. -/
theorem cellOver_subset_of_signSaturated {n l : ℕ}
    {P Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)} (hPQ : P ⊆ Q) {S : Set (Fin (n + 1) → ℝ)}
    (hsat : SignSaturated P S) {Z : Set (Fin n → ℝ)} (hZ : IsPreconnected Z)
    {ξ : Fin l → (Fin n → ℝ) → ℝ} (hc : ∀ j, ContinuousOn (ξ j) Z)
    (hm : ∀ x ∈ Z, StrictMono fun j => ξ j x)
    (hi : ∀ q ∈ Q, ∀ x ∈ Z, ∀ y ∈ Z, ∀ s t : ℝ,
      (∀ j, SignType.sign (s - ξ j x) = SignType.sign (t - ξ j y)) →
      SignType.sign (eval (Fin.cons s x : Fin (n + 1) → ℝ) q) =
        SignType.sign (eval (Fin.cons t y : Fin (n + 1) → ℝ) q))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Z) {t₀ : ℝ} (h₀ : (Fin.cons t₀ x₀ : Fin (n + 1) → ℝ) ∈ S) :
    cellOver Z ξ x₀ t₀ ⊆ S := by
  apply hsat _ (isPreconnected_cellOver hZ hc hm hx₀ t₀)
  · intro p hp w hw w' hw'
    obtain ⟨hwZ, hws⟩ := hw
    obtain ⟨hwZ', hws'⟩ := hw'
    have := hi p (hPQ hp) _ hwZ _ hwZ' (w 0) (w' 0) fun j => (hws j).trans (hws' j).symm
    rwa [Fin.cons_self_tail, Fin.cons_self_tail] at this
  · exact ⟨_, cons_mem_cellOver.mpr ⟨hx₀, fun j => rfl⟩, h₀⟩

/-! ### The inductive step -/

/-- The inductive step for a family of quasi-monic polynomials. -/
theorem signTriangulable_succ_of_isQuasiMonic (hG : CylindricalAdjacencyStatement)
    (hD : BarycentricSubdivisionStatement) (hF : SectionLiftTriangulationStatement) {n : ℕ}
    (ih : ∀ (P : Finset (MvPolynomial (Fin n) ℝ)) (S : Set (Fin n → ℝ)), IsCompact S →
      SignSaturated P S → SignTriangulable P S)
    (P : Finset (MvPolynomial (Fin (n + 1)) ℝ)) (hP : ∀ p ∈ P, IsQuasiMonic p)
    (S : Set (Fin (n + 1) → ℝ)) (hS : IsCompact S) (hsat : SignSaturated P S) :
    SignTriangulable P S := by
  classical
  obtain ⟨Q, hQ, hQd, hPQ⟩ := exists_pderiv_closed P hP
  obtain ⟨P', hP'⟩ := hG n Q hQ hQd
  -- the projection of `S` to the base is saturated for `P'`
  have hSbsat : SignSaturated P' (baseProj S) := by
    rintro Z hZ hZi ⟨_, hx₀Z, w₀, hw₀, rfl⟩ x hx
    obtain ⟨l, ξ, hc, hm, -, hi⟩ := hP' Z hZ hZi
    have hcZ : ∀ j, ContinuousOn (ξ j) Z := fun j => (hc j).mono subset_closure
    have hsub := cellOver_subset_of_signSaturated hPQ hsat hZ hcZ hm hi hx₀Z
      (t₀ := w₀ 0) (by rwa [Fin.cons_self_tail])
    obtain ⟨w, hw, rfl⟩ := exists_mem_cellOver hcZ hm hx₀Z (w₀ 0) hx
    exact tail_mem_baseProj (hsub hw)
  obtain ⟨m₀, L₀, g₀, hg₀⟩ := ih P' (baseProj S) (isCompact_baseProj hS) hSbsat
  -- the images of the open simplices of the base triangulation
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Finset (Fin m₀) → Set (Fin n → ℝ), ∀ τ₀, C₀ τ₀ =
      (fun y => ((g₀ y : baseProj S) : Fin n → ℝ)) ''
        {y : L₀.FiniteRealization | positiveCoordinates y.1 = τ₀} := ⟨_, fun _ => rfl⟩
  have hg₀c : Continuous fun y => ((g₀ y : baseProj S) : Fin n → ℝ) :=
    continuous_subtype_val.comp g₀.continuous
  have hC₀pre : ∀ τ₀, IsPreconnected (C₀ τ₀) := fun τ₀ => by
    rw [hC₀]
    exact (isPreconnected_openSimplex L₀ τ₀).image _ hg₀c.continuousOn
  have hC₀mem : ∀ y : L₀.FiniteRealization,
      ((g₀ y : baseProj S) : Fin n → ℝ) ∈ C₀ (positiveCoordinates y.1) := fun y => by
    rw [hC₀]
    exact ⟨y, rfl, rfl⟩
  have hC₀inv : ∀ τ₀, ∀ p ∈ P', ∀ x ∈ C₀ τ₀, ∀ y ∈ C₀ τ₀,
      SignType.sign (eval x p) = SignType.sign (eval y p) := by
    intro τ₀ p hp x hx y hy
    rw [hC₀] at hx hy
    obtain ⟨a, ha : positiveCoordinates a.1 = τ₀, rfl⟩ := hx
    obtain ⟨b, hb : positiveCoordinates b.1 = τ₀, rfl⟩ := hy
    exact hg₀ a b (ha.trans hb.symm) p hp
  choose l₀ ξ₀ hc₀ hm₀ hr₀ hi₀ using fun τ₀ => hP' (C₀ τ₀) (hC₀pre τ₀) (hC₀inv τ₀)
  -- the subdivision of the base triangulation
  obtain ⟨m, L, φ, hφ⟩ := hD m₀ L₀
  have hφ' : ∀ σ : Finset (Fin m), ∃ τ₀ : Finset (Fin m₀), σ ∈ L →
      (∀ x : L.FiniteRealization, positiveCoordinates x.1 = σ →
        positiveCoordinates (φ x).1 = τ₀) ∧
      ∃ v ∈ σ, ∀ x : L.FiniteRealization, x.1 = Pi.single v 1 →
        positiveCoordinates (φ x).1 = τ₀ := by
    intro σ
    by_cases hσ : σ ∈ L
    · obtain ⟨τ₀, h⟩ := hφ σ hσ
      exact ⟨τ₀, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hσ⟩
  choose τf hτf using hφ'
  obtain ⟨g, hg⟩ : ∃ g : L.FiniteRealization ≃ₜ baseProj S, ∀ x, g x = g₀ (φ x) :=
    ⟨φ.trans g₀, fun _ => rfl⟩
  have hgc : Continuous fun x : L.FiniteRealization => ((g x : baseProj S) : Fin n → ℝ) :=
    continuous_subtype_val.comp g.continuous
  have hgC : ∀ τ ∈ L, ∀ x : L.FiniteRealization, positiveCoordinates x.1 = τ →
      ((g x : baseProj S) : Fin n → ℝ) ∈ C₀ (τf τ) := by
    intro τ hτ x hx
    have := hC₀mem (φ x)
    rwa [(hτf τ hτ).1 x hx, ← hg] at this
  have hgcl : ∀ τ ∈ L, ∀ x ∈ closure {y : L.FiniteRealization | positiveCoordinates y.1 = τ},
      ((g x : baseProj S) : Fin n → ℝ) ∈ closure (C₀ (τf τ)) :=
    fun τ hτ x hx => map_mem_closure
      (f := fun x : L.FiniteRealization => ((g x : baseProj S) : Fin n → ℝ)) hgc hx
      fun y hy => hgC τ hτ y hy
  -- `S` is a union of cells over the images of the open simplices
  have hcell : ∀ τ ∈ L, ∀ x y : L.FiniteRealization, positiveCoordinates x.1 = τ →
      positiveCoordinates y.1 = τ → ∀ s t : ℝ,
      (∀ j, SignType.sign (s - ξ₀ (τf τ) j (g x : Fin n → ℝ)) =
        SignType.sign (t - ξ₀ (τf τ) j (g y : Fin n → ℝ))) →
      (Fin.cons s (g x : Fin n → ℝ) : Fin (n + 1) → ℝ) ∈ S →
      (Fin.cons t (g y : Fin n → ℝ) : Fin (n + 1) → ℝ) ∈ S := by
    intro τ hτ x y hx hy s t hst hxS
    have hsub := cellOver_subset_of_signSaturated hPQ hsat (hC₀pre (τf τ))
      (fun j => (hc₀ (τf τ) j).mono subset_closure) (hm₀ (τf τ)) (hi₀ (τf τ))
      (hgC τ hτ x hx) hxS
    exact hsub (cons_mem_cellOver.mpr ⟨hgC τ hτ y hy, fun j => (hst j).symm⟩)
  have hStc : IsCompact
      {p : L.FiniteRealization × ℝ | (Fin.cons p.2 (g p.1 : Fin n → ℝ) : Fin (n + 1) → ℝ) ∈ S} := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS
    exact isCompact_iff_compactSpace.mpr (liftHomeomorph g).symm.compactSpace
  -- lift the subdivided base triangulation
  obtain ⟨N, K, h, hh⟩ := hF m L (fun τ => l₀ (τf τ))
    (fun τ j x => ξ₀ (τf τ) j (g x : Fin n → ℝ))
    {p | (Fin.cons p.2 (g p.1 : Fin n → ℝ) : Fin (n + 1) → ℝ) ∈ S}
    (fun τ hτ j => (hc₀ (τf τ) j).comp hgc.continuousOn fun x hx => hgcl τ hτ x hx)
    (fun τ hτ x hx => hm₀ (τf τ) _ (hgC τ hτ x hx))
    (fun τ hτ ρ hρ hρτ x hx => by
      have hxτ : x ∈ closure {y : L.FiniteRealization | positiveCoordinates y.1 = τ} :=
        mem_closure_openSimplex hτ x (by rw [hx]; exact hρτ)
      ext t
      simp only [Set.mem_range]
      rw [← hr₀ (τf τ) _ (hgcl τ hτ x hxτ) t, ← hr₀ (τf ρ) _ (subset_closure (hgC ρ hρ x hx)) t])
    (fun τ hτ j k hjk => by
      obtain ⟨v, hv, hvτ⟩ := (hτf τ hτ).2
      refine ⟨v, hv, fun x hx => ?_⟩
      have hmem : ((g x : baseProj S) : Fin n → ℝ) ∈ C₀ (τf τ) := by
        have := hC₀mem (φ x)
        rwa [hvτ x hx, ← hg] at this
      exact (hm₀ (τf τ) _ hmem).injective.ne hjk)
    hStc
    (fun τ hτ x y hx hy s t hst =>
      ⟨hcell τ hτ x y hx hy s t hst, hcell τ hτ y x hy hx t s fun j => (hst j).symm⟩)
  refine ⟨N, K, h.trans (liftHomeomorph g), fun y y' hyy' p hp => ?_⟩
  obtain ⟨τ, hτ⟩ := hh _ y.2.2.2
  obtain ⟨hyτ, hsign⟩ := hτ y y' rfl hyy'.symm
  obtain ⟨hy'τ, -⟩ := hτ y' y hyy'.symm rfl
  have hτL : τ ∈ L := hyτ ▸ (h y).1.1.2.2.2
  show SignType.sign (eval (Fin.cons (h y).1.2 (g (h y).1.1 : Fin n → ℝ) : Fin (n + 1) → ℝ) p) =
    SignType.sign (eval (Fin.cons (h y').1.2 (g (h y').1.1 : Fin n → ℝ) : Fin (n + 1) → ℝ) p)
  exact hi₀ (τf τ) p (hPQ hp) _ (hgC τ hτL _ hyτ) _ (hgC τ hτL _ hy'τ) _ _ hsign

/-! ### Shears of points -/

/-- The shear of points matching `shear a`: `p` evaluated at `shearPoint a x` is `shear a p`
evaluated at `x`. -/
def shearPoint {n : ℕ} (a : Fin n → ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (x 0) fun j => x j.succ + a j * x 0

theorem eval_shear {n : ℕ} (a : Fin n → ℝ) (x : Fin (n + 1) → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) : eval x (shear a p) = eval (shearPoint a x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shear]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rw [shear, aeval_X, eval_X]
    cases i using Fin.cases with
    | zero => simp [shearVariables, shearPoint]
    | succ j => simp [shearVariables, shearPoint]

theorem shearPoint_neg_shearPoint {n : ℕ} (a : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    shearPoint (-a) (shearPoint a x) = x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [shearPoint]
  | succ j =>
    simp only [shearPoint, Fin.cons_succ, Fin.cons_zero, Pi.neg_apply]
    ring

theorem continuous_shearPoint {n : ℕ} (a : Fin n → ℝ) : Continuous (shearPoint a) :=
  Continuous.finCons (A := fun _ => ℝ) (continuous_apply 0)
    (continuous_pi fun j => (continuous_apply j.succ).add
      (continuous_const.mul (continuous_apply 0)))

/-- The shear of points as a homeomorphism of `ℝ^(n+1)`. -/
def shearHomeomorph {n : ℕ} (a : Fin n → ℝ) : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) where
  toFun := shearPoint a
  invFun := shearPoint (-a)
  left_inv x := shearPoint_neg_shearPoint a x
  right_inv x := by simpa only [neg_neg] using shearPoint_neg_shearPoint (-a) x
  continuous_toFun := continuous_shearPoint a
  continuous_invFun := continuous_shearPoint (-a)

theorem shearHomeomorph_apply {n : ℕ} (a : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    shearHomeomorph a x = shearPoint a x :=
  rfl

/-- The inductive step. -/
theorem signTriangulable_succ (hG : CylindricalAdjacencyStatement)
    (hD : BarycentricSubdivisionStatement) (hE : QuasiMonicShearStatement)
    (hF : SectionLiftTriangulationStatement) {n : ℕ}
    (ih : ∀ (P : Finset (MvPolynomial (Fin n) ℝ)) (S : Set (Fin n → ℝ)), IsCompact S →
      SignSaturated P S → SignTriangulable P S)
    (P : Finset (MvPolynomial (Fin (n + 1)) ℝ)) (S : Set (Fin (n + 1) → ℝ))
    (hS : IsCompact S) (hsat : SignSaturated P S) : SignTriangulable P S := by
  classical
  obtain ⟨a, ha⟩ := hE n (P.filter (· ≠ 0)) fun p hp => (Finset.mem_filter.mp hp).2
  have hP₁ : ∀ q ∈ (P.filter (· ≠ 0)).image (shear a), IsQuasiMonic q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact ha p hp
  have hsat₁ : SignSaturated ((P.filter (· ≠ 0)).image (shear a))
      (shearHomeomorph a ⁻¹' S) := by
    intro Z hZ hZi hZS
    have hVZ : shearHomeomorph a '' Z ⊆ S := by
      apply hsat _ (hZ.image _ (shearHomeomorph a).continuous.continuousOn)
      · rintro p hp _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hq : shear a p ∈ (P.filter (· ≠ 0)).image (shear a) :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp0⟩)
          have := hZi _ hq x hx y hy
          rwa [eval_shear, eval_shear] at this
      · obtain ⟨x, hxZ, hxS⟩ := hZS
        exact ⟨shearHomeomorph a x, ⟨x, hxZ, rfl⟩, hxS⟩
    exact fun x hx => hVZ ⟨x, hx, rfl⟩
  obtain ⟨N, K, h, hh⟩ := signTriangulable_succ_of_isQuasiMonic hG hD hF ih _ hP₁ _
    ((shearHomeomorph a).isCompact_preimage.mpr hS) hsat₁
  refine ⟨N, K, h.trans ((shearHomeomorph a).subtype fun _ => Iff.rfl),
    fun y y' hyy' p hp => ?_⟩
  show SignType.sign (eval (shearPoint a (h y).1) p) =
    SignType.sign (eval (shearPoint a (h y').1) p)
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hq : shear a p ∈ (P.filter (· ≠ 0)).image (shear a) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp0⟩)
    have := hh y y' hyy' _ hq
    rwa [eval_shear, eval_shear] at this

/-- Every compact set saturated for a finite family of polynomials has an adapted finite
triangulation. -/
theorem signTriangulable (hG : CylindricalAdjacencyStatement)
    (hD : BarycentricSubdivisionStatement) (hE : QuasiMonicShearStatement)
    (hF : SectionLiftTriangulationStatement) :
    ∀ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)) (S : Set (Fin n → ℝ)), IsCompact S →
      SignSaturated P S → SignTriangulable P S := by
  intro n
  induction n with
  | zero => exact fun P S _ _ => signTriangulable_zero P S
  | succ n ih => exact signTriangulable_succ hG hD hE hF ih

/-- The four statements on cylindrical decompositions, barycentric subdivisions, shears and
lifts of triangulations imply that compact real algebraic sets are finitely triangulable. -/
def CompactRealAlgebraicTriangulationReductionStatement : Prop :=
  CylindricalAdjacencyStatement → BarycentricSubdivisionStatement →
    QuasiMonicShearStatement → SectionLiftTriangulationStatement →
    CompactRealAlgebraicTriangulationStatement

theorem compactRealAlgebraicTriangulationReduction :
    CompactRealAlgebraicTriangulationReductionStatement := by
  intro hG hD hE hF ι _ I hI
  classical
  obtain ⟨s, hs'⟩ := (IsNoetherian.noetherian I : I.FG)
  have hs : Ideal.span (s : Set (MvPolynomial ι ℝ)) = I := hs'
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → ℝ) ≃ₜ (ι → ℝ) :=
    { toFun := fun y => y ∘ e
      invFun := fun x => x ∘ e.symm
      left_inv := fun y => by funext i; simp
      right_inv := fun x => by funext i; simp
      continuous_toFun := continuous_pi fun _ => continuous_apply _
      continuous_invFun := continuous_pi fun _ => continuous_apply _ }
  have hE' : ∀ y p, eval y (rename e p) = eval (E y) p := fun y p => eval_rename _ _ _
  have hmem : ∀ x : ι → ℝ, x ∈ zeroLocus ℝ I ↔ ∀ p ∈ s, eval x p = 0 := by
    intro x
    rw [mem_zeroLocus_iff]
    constructor
    · intro hx p hp
      exact hx p (hs ▸ Ideal.subset_span hp)
    · intro hx p hp
      have hle : I ≤ RingHom.ker (eval x) := by
        rw [← hs, Ideal.span_le]
        exact fun q hq => RingHom.mem_ker.mpr (hx q hq)
      exact RingHom.mem_ker.mp (hle hp)
  have hsat : SignSaturated (s.image (rename e)) (E ⁻¹' zeroLocus ℝ I) := by
    rintro Z - hZi ⟨y₀, hy₀Z, hy₀⟩ z hz
    have hy₀' : E y₀ ∈ zeroLocus ℝ I := hy₀
    show E z ∈ zeroLocus ℝ I
    rw [hmem] at hy₀' ⊢
    intro p hp
    have h₁ := hZi _ (Finset.mem_image_of_mem _ hp) y₀ hy₀Z z hz
    rw [hE', hE', hy₀' p hp, sign_zero, eq_comm, sign_eq_zero_iff] at h₁
    exact h₁
  obtain ⟨N, K, h, -⟩ := signTriangulable hG hD hE hF _ _ _
    (E.isCompact_preimage.mpr hI) hsat
  exact ⟨⟨N, K, h.trans (E.subtype fun _ => Iff.rfl)⟩⟩

end Langlands.Topology.SemialgebraicTriangulation
