import Langlands.Stabilization.StandardModel.QuotientRoots
import Langlands.Stabilization.StandardModel.WeylIndependence
import Langlands.Stabilization.StandardModel.EllipticLift

/-! # Weyl averages under a central quotient -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylQuotient

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction
  WeylCoordinates QuotientRoots

variable {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}
  {q : A →* B} {P : BasedTorus A} {Q : BasedTorus B}

private theorem power (P : BasedTorus A) (k : ℕ) (hk : 0 < k) (x : A) (hx : x.val ∈ P.T) :
    ∃ y : A, y.val ∈ P.T ∧ y ^ k = x := by
  obtain ⟨z,rfl⟩ := (mem_iff P x).mp hx
  choose u hu using fun i => TorusLattice.zpow_surjective
    (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne') (z i)
  refine ⟨point P u,(P.chart.coord u).property,?_⟩
  rw [← map_pow,show u ^ k = z by ext i : 1; simpa using hu i]

private theorem mapped {F : TorusIsogeny P.chart.rank Q.chart.rank}
    (hf : ∀ z, q (point P z) = point Q (F.points z)) (x : A) (hx : x.val ∈ P.T) :
    (q x).val ∈ Q.T := by
  obtain ⟨z,rfl⟩ := (mem_iff P x).mp hx
  rw [hf]
  exact (Q.chart.coord _).property

private theorem onto {F : TorusIsogeny P.chart.rank Q.chart.rank}
    (hf : ∀ z, q (point P z) = point Q (F.points z)) (y : B) (hy : y.val ∈ Q.T) :
    ∃ x : A, x.val ∈ P.T ∧ q x = y := by
  obtain ⟨z,rfl⟩ := (mem_iff Q y).mp hy
  obtain ⟨u,rfl⟩ := F.onto z
  exact ⟨_,(P.chart.coord u).property,hf u⟩

private theorem normalizes (T : Subgroup (ComplexGL n)) (x : ComplexGL n)
    (h : ∀ y ∈ T, x * y * x⁻¹ ∈ T) (h' : ∀ y ∈ T, x⁻¹ * y * x⁻¹⁻¹ ∈ T) :
    x ∈ Subgroup.normalizer (T : Set _) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  exact ⟨h y,fun hy => by simpa [mul_assoc] using h' _ hy⟩

variable {F : TorusIsogeny P.chart.rank Q.chart.rank}

private theorem normal_forward (hf : ∀ z, q (point P z) = point Q (F.points z))
    (x : A) (hx : x.val ∈ Subgroup.normalizer (P.T : Set _)) :
    (q x).val ∈ Subgroup.normalizer (Q.T : Set _) := by
  have h (u : A) (hu : u.val ∈ Subgroup.normalizer (P.T : Set _)) :
      ∀ y ∈ Q.T, (q u).val * y * (q u).val⁻¹ ∈ Q.T := by
    intro y hy
    let y' : B := ⟨y,neutral_le_self _ (Q.le hy)⟩
    obtain ⟨z,hz,he⟩ := onto hf y' hy
    have hm := mapped hf (u * z * u⁻¹) ((Subgroup.mem_normalizer_iff.mp hu _).mp hz)
    rw [map_mul,map_mul,map_inv,he] at hm
    exact hm
  apply normalizes _ _ (h x hx)
  simpa only [map_inv,Subgroup.coe_inv] using h x⁻¹ (Subgroup.inv_mem _ hx)

theorem lift_normalizer [Finite q.ker] (hq : CentralQuotient q) {T : Subgroup (ComplexGL m)}
    (hm : ∀ v : A, v.val ∈ P.T → (q v).val ∈ T)
    (ho : ∀ y : B, y.val ∈ T → ∃ v : A, v.val ∈ P.T ∧ q v = y) (x : A)
    (hx : (q x).val ∈ Subgroup.normalizer (T : Set _)) :
    x.val ∈ Subgroup.normalizer (P.T : Set _) := by
  have h (u : A) (hu : (q u).val ∈ Subgroup.normalizer (T : Set _)) :
      ∀ y ∈ P.T, u.val * y * u.val⁻¹ ∈ P.T := by
    intro y hy
    let y' : A := ⟨y,neutral_le_self _ (P.le hy)⟩
    let k := Nat.card q.ker
    obtain ⟨v,hv,hk⟩ := power P k Nat.card_pos y' hy
    let w := u * v * u⁻¹
    have hw : (q w).val ∈ T := by
      unfold w
      rw [map_mul,map_mul,map_inv]
      exact (Subgroup.mem_normalizer_iff.mp hu _).mp (hm v hv)
    obtain ⟨z,hz,he⟩ := ho (q w) hw
    let a : q.ker := ⟨z⁻¹ * w,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]⟩
    have hc : Commute z a.val := Subgroup.mem_center_iff.mp (hq.2.1 a.property) z
    have ha : a.val ^ k = 1 := congrArg (fun b : q.ker => b.val) (pow_card_eq_one' (x := a))
    have hp := hc.mul_pow k
    rw [ha,mul_one,show z * a.val = w by simp [a]] at hp
    unfold w at hp
    rw [conj_pow,hk] at hp
    change (u * y' * u⁻¹).val ∈ P.T
    rw [hp,Subgroup.coe_pow]
    exact P.T.pow_mem hz _
  apply normalizes _ _ (h x hx)
  exact h x⁻¹ (by rw [map_inv,Subgroup.coe_inv]; exact Subgroup.inv_mem _ hx)

def representative (D : WeylFibre A A) (w : D.W) : A := ⟨_,(D.mem w).1⟩

private theorem left (D : WeylFibre A A) (x : A)
    (hx : x.val ∈ Subgroup.normalizer (D.base.T : Set _)) :
    ∃ f : D.W → D.W, Function.Bijective f ∧
      ∀ w, (D.rep (f w))⁻¹ * (x.val * D.rep w) ∈ D.base.T := by
  let _ := D.finite
  choose f hf using fun w =>
    (D.complete _ (A.mul_mem x.property (D.mem w).1)
      (Subgroup.mul_mem _ hx (D.mem w).2)).exists
  refine ⟨f,Finite.injective_iff_bijective.mp ?_,hf⟩
  intro i j h
  have hi := hf i
  rw [h] at hi
  have hh := D.base.T.mul_mem (D.base.T.inv_mem hi) (hf j)
  have hm : (D.rep i)⁻¹ * D.rep j ∈ D.base.T := by simpa [mul_assoc] using hh
  exact (D.complete _ (D.mem j).1 (D.mem j).2).unique hm (by simp)

private theorem right (D : WeylFibre A A) (x : A)
    (hx : x.val ∈ Subgroup.normalizer (D.base.T : Set _)) :
    ∃ f : D.W → D.W, Function.Bijective f ∧
      ∀ w, (D.rep (f w))⁻¹ * (D.rep w * x.val) ∈ D.base.T := by
  let _ := D.finite
  choose f hf using fun w =>
    (D.complete _ (A.mul_mem (D.mem w).1 x.property)
      (Subgroup.mul_mem _ (D.mem w).2 hx)).exists
  refine ⟨f,Finite.injective_iff_bijective.mp ?_,hf⟩
  intro i j h
  have hi := hf i
  rw [h] at hi
  have hh := D.base.T.mul_mem (D.base.T.inv_mem hi) (hf j)
  have hm : (D.rep i)⁻¹ * D.rep j ∈ D.base.T := by
    apply (Subgroup.mem_normalizer_iff''.mp hx _).mpr
    simpa [mul_assoc] using hh
  exact (D.complete _ (D.mem j).1 (D.mem j).2).unique hm (by simp)

variable {D : WeylFibre A A} {E : WeylFibre B B}
  {J : TorusIsogeny D.base.chart.rank E.base.chart.rank}

private theorem match_reps [Finite q.ker] (hq : CentralQuotient q)
    (hf : ∀ z, q (point D.base z) = point E.base (J.points z)) :
    ∃ (g : E.W → D.W → D.W) (h : D.W → E.W → E.W),
      (∀ j, Function.Bijective (g j)) ∧ (∀ i, Function.Bijective (h i)) ∧
      ∀ j i, (E.rep (h i j))⁻¹ * (q (representative D (g j i))).val ∈ E.base.T := by
  choose x hx using fun j => hq.1 (representative E j)
  have hn (j) := lift_normalizer hq (mapped hf) (onto hf) (x j)
    (by rw [hx]; exact (E.mem j).2)
  choose g hg hg' using fun j => left D (x j) (hn j)
  choose h hh hh' using fun i => right E (q (representative D i))
    (normal_forward hf _ (D.mem i).2)
  refine ⟨g,h,hg,hh,fun j i => ?_⟩
  have hm := mapped hf ((representative D (g j i))⁻¹ * (x j * representative D i))
    (hg' j i)
  rw [map_mul,map_inv,map_mul,hx,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_mul] at hm
  have he := E.base.T.mul_mem (hh' i j) (E.base.T.inv_mem hm)
  simpa [representative,mul_assoc] using he

theorem intertwined (hf : ∀ z, q (point D.base z) = point E.base (J.points z))
    (i : D.W) (j : E.W) (hm : (E.rep j)⁻¹ * (q (representative D i)).val ∈ E.base.T)
    (b) : (D.action i).mulVec (J.lattice b) = J.lattice ((E.action j).mulVec b) := by
  apply character_inj
  intro z
  obtain ⟨u,hu⟩ := acts D i z
  have ha : representative D i * point D.base u = point D.base z * representative D i :=
    Subtype.ext hu
  have hq := congrArg q ha
  rw [map_mul,map_mul,hf,hf] at hq
  let y := (q (representative D i)).val
  let t := (E.rep j)⁻¹ * y
  have hy : y * (E.base.chart.coord (J.points u)).val =
      (E.base.chart.coord (J.points z)).val * y := congrArg Subtype.val hq
  have hc := commutes E.base.chart hm (E.base.chart.coord (J.points u)).property
  have he : E.rep j * (E.base.chart.coord (J.points u)).val =
      (E.base.chart.coord (J.points z)).val * E.rep j := by
    apply mul_right_cancel (b := t)
    calc
      _ = E.rep j * (t * (E.base.chart.coord (J.points u)).val) := by rw [mul_assoc,← hc]
      _ = y * (E.base.chart.coord (J.points u)).val := by unfold t; group
      _ = _ := by rw [hy]; unfold t; group
  rw [D.induced _ _ _ _ hu,J.pairing,J.pairing,E.induced _ _ _ _ he]

private theorem average {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → ℚ) (p : Y → ℚ) (g : Y → X → X) (h : X → Y → Y)
    (hg : ∀ j, Function.Bijective (g j)) (hh : ∀ i, Function.Bijective (h i))
    (he : ∀ j i, f (g j i) = p (h i j)) :
    (Fintype.card X : ℚ)⁻¹ * ∑ i, f i = (Fintype.card Y : ℚ)⁻¹ * ∑ j, p j := by
  have hl : (Fintype.card Y : ℚ) * ∑ i, f i = ∑ j, ∑ i, f (g j i) := by
    simp_rw [fun j => Fintype.sum_bijective (g j) (hg j) (fun i => f (g j i)) f (fun _ => rfl)]
    simp
  have hr : (Fintype.card X : ℚ) * ∑ j, p j = ∑ i, ∑ j, p (h i j) := by
    simp_rw [fun i => Fintype.sum_bijective (h i) (hh i) (fun j => p (h i j)) p (fun _ => rfl)]
    simp
  simp_rw [he] at hl
  rw [Finset.sum_comm,← hr] at hl
  have hx : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hy : (Fintype.card Y : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← div_eq_inv_mul,← div_eq_inv_mul,div_eq_div_iff hx hy,mul_comm,hl,mul_comm]

private theorem inhabited (D : WeylFibre A A) : Nonempty D.W := by
  obtain ⟨i,_⟩ := (D.complete 1 A.one_mem (Subgroup.one_mem _)).exists
  exact ⟨i⟩

theorem oriented (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q)
    (hf : ∀ z, q (point D.base z) = point E.base (J.points z))
    (hp : ∀ b, b ∈ E.base.positive ↔ J.lattice b ∈ D.base.positive) :
    iWeight D = iWeight E := by
  let _ := CentralClassWeights.ker_finite ha hq
  let _ := D.finite
  let _ := E.finite
  let _ := inhabited D
  let _ := inhabited E
  obtain ⟨g,h,hg,hh,he⟩ := match_reps hq hf
  simp only [iWeight,weylWeight,Finset.sum_filter]
  congr 1
  refine average _ _ g h hg hh (fun j i => ?_)
  have hw := intertwined hf _ _ (he j i)
  rw [J.det_equal hw,QuotientRoots.signs ha hb hq hf hp hw]

theorem aligned (ht : TorusConjugacy) (ha : Eligible A) (hb : Eligible B)
    (hq : CentralQuotient q) (h : Aligned q D.base E.base) : iWeight D = iWeight E := by
  obtain ⟨E',J,hf,hp⟩ := orient ha hb hq D E h
  exact (oriented ha hb hq hf hp).trans
    (WeylIndependence.independent ht hb.1 (full_union B) E' E).2

def TorusImage : Prop :=
  ∀ {k l : ℕ} {U : Subgroup (ComplexGL k)} {V : Subgroup (ComplexGL l)},
    Eligible U → Eligible V → ∀ q : U →* V, CentralQuotient q →
      ∃ (D : WeylFibre U U) (E : WeylFibre V V), Aligned q D.base E.base

theorem comparison (ht : TorusConjugacy) (hi : TorusImage)
    (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q)
    (D : WeylFibre A A) (E : WeylFibre B B) : iWeight D = iWeight E := by
  obtain ⟨D',E',h⟩ := hi ha hb q hq
  exact (WeylIndependence.independent ht ha.1 (full_union A) D D').2.trans
    ((aligned ht ha hb hq h).trans (WeylIndependence.independent ht hb.1 (full_union B) E' E).2)

def CentralizerReductivity : Prop :=
  ∀ {k : ℕ} {U : Subgroup (ComplexGL k)}, Eligible U →
    ∀ s : U, CentralClassWeights.Proper s → Reductive (neutral (cent U s.val))

theorem reduce (ht : TorusConjugacy) (he : SigmaReductions.EnumerationInput)
    (t : TorusComparisonStatement) (r : CentralQuotientRealizations)
    (hi : TorusImage) (hr : CentralizerReductivity) (C : Choices)
    (hd : SigmaConnected.Disconnected (value C)) : SigmaStatement := by
  apply CentralQuotientReduction.reduce ht he t r C _ hd
  exact EllipticLift.geometry he C
    (fun ha hb _ hq => comparison ht hi ha hb hq _ _) hr

end Langlands.Stabilization.StandardModel.WeylQuotient
