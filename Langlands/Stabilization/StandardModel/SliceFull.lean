import Langlands.Stabilization.StandardModel.RegularSlice
import Langlands.Stabilization.StandardModel.MatrixSubtorusCentralizerStatement

/-! # Translations in the normalizer of a regular slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair
  TorusCentralizer CentralQuotientReduction

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {s x y : ComplexGL n}

theorem full_centralizer (hm : MatrixSchemeStatement) (hc : MatrixSubtorusCentralizerStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T) :
    neutral G ⊓ Subgroup.centralizer (P.T : Set _) = Q.T := by
  have h := (hc hm (neutral G) P.T (neutral_reductive hr) (neutral_idem _)
    ⟨P.chart⟩ (hl.trans Q.le)).1
  refine le_antisymm (h.ge.trans ((InfiniteCenter.neutral_mono
    (inf_le_inf_right _ (neutral_le_self G))).trans (unique hr hs hf P Q hl).le)) ?_
  exact fun _ hx => ⟨Q.le hx,Subgroup.mem_centralizer_iff.mpr fun _ hy =>
    WeylCoordinates.commutes Q.chart (hl hy) hx⟩

theorem slice_kernel (hm : MatrixSchemeStatement) (hc : MatrixSubtorusCentralizerStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T) :
    SliceNormalizer.group G s P.T ⊓ Subgroup.centralizer (P.T : Set _) =
      SliceNormalizer.group G s P.T ⊓ Q.T := by
  rw [← full_centralizer hm hc hr hs hf P Q hl,← inf_assoc,
    inf_eq_left.mpr (show SliceNormalizer.group G s P.T ≤ neutral G from fun _ hx => hx.1)]

/-- The displacement of the base point `s`, written in right coordinates. -/
def delta (s x : ComplexGL n) := s⁻¹*x*s*x⁻¹

theorem mul_delta (s x : ComplexGL n) : s * delta s x = x*s*x⁻¹ := by
  simp [delta,mul_assoc]

theorem delta_one : delta s x = 1 ↔ x ∈ Subgroup.centralizer {s} := by
  rw [← mul_left_cancel_iff (a := s),mul_delta,mul_one,mul_inv_eq_iff_eq_mul,
    Subgroup.mem_centralizer_singleton_iff]

theorem delta_mem (hn : s ∈ Subgroup.normalizer (T : Set _)) (hx : x ∈ T) :
    delta s x ∈ T := by
  have hi : s⁻¹ ∈ Subgroup.normalizer (T : Set _) := Subgroup.inv_mem _ hn
  have h := (Subgroup.mem_normalizer_iff.mp hi _).mp hx
  rw [inv_inv] at h
  exact T.mul_mem h (T.inv_mem hx)

theorem delta_mul (c : TorusChart T) (hn : s ∈ Subgroup.normalizer (T : Set _))
    (hx : x ∈ T) (hy : y ∈ T) : delta s (x*y) = delta s x * delta s y := by
  calc
    delta s (x*y) = s⁻¹*x*s*delta s y*x⁻¹ := by unfold delta; group
    _ = delta s x * delta s y := by
      rw [mul_assoc, WeylCoordinates.commutes c (delta_mem hn hy) (T.inv_mem hx),
        ← mul_assoc]
      rfl

def displacement (c : TorusChart T) (hn : s ∈ Subgroup.normalizer (T : Set _)) :
    T →* ComplexGL n where
  toFun x := delta s x.val
  map_one' := by simp [delta]
  map_mul' x y := delta_mul c hn x.property y.property

theorem displacement_kernel (c : TorusChart T) (hn : s ∈ Subgroup.normalizer (T : Set _)) :
    (displacement c hn).ker = (full T s).subgroupOf T := by
  ext x
  exact delta_one.trans ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩

variable (P : BasedTorus (cent G s)) (Q : BasedTorus G)

theorem mem_slice_iff (hl : P.T ≤ Q.T) (hx : x ∈ Q.T) :
    x ∈ SliceNormalizer.group G s P.T ↔ delta s x ∈ P.T := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := SliceNormalizer.mem h (SliceNormalizer.self P.T s)
    rw [← mul_delta,mul_left_cancel_iff] at he
    rwa [← he]
  · intro h
    have hc : x ∈ Subgroup.centralizer (P.T : Set _) :=
      Subgroup.mem_centralizer_iff.mpr fun _ hy => WeylCoordinates.commutes Q.chart (hl hy) hx
    exact SliceNormalizer.of_normalizes (Q.le hx) (Subgroup.centralizer_le_normalizer _ hc)
      (SliceNormalizer.self P.T s) ⟨_,h,mul_delta s x⟩

theorem translations (hl : P.T ≤ Q.T) (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) :
    ((SliceNormalizer.group G s P.T).subgroupOf Q.T).map (displacement Q.chart hn) =
      P.T ⊓ (displacement Q.chart hn).range := by
  ext d
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(mem_slice_iff P Q hl x.property).mp hx,⟨x,rfl⟩⟩
  · rintro ⟨h,x,rfl⟩
    exact ⟨x,(mem_slice_iff P Q hl x.property).mpr h,rfl⟩

theorem range_le (c : TorusChart T) (hn : s ∈ Subgroup.normalizer (T : Set _)) :
    (displacement c hn).range ≤ T := by
  rintro _ ⟨x,rfl⟩
  exact delta_mem hn x.property

theorem power_mod_range (c : TorusChart T) (hn : s ∈ Subgroup.normalizer (T : Set _))
    (hx : x ∈ T) (k : ℕ) :
    ∃ y ∈ (displacement c hn).range, (s*x)^k = s^k*y*x^k := by
  induction k with
  | zero => exact ⟨1,Subgroup.one_mem _,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,e⟩ := ih
    have h := T.mul_mem (range_le c hn hy) (T.pow_mem hx k)
    refine ⟨delta s (y*x^k)*y,Subgroup.mul_mem _ ⟨⟨_,h⟩,rfl⟩ hy,?_⟩
    rw [pow_succ,e,pow_succ,pow_succ]
    unfold delta
    group

theorem norm_mem (c : TorusChart T) (hn : s ∈ Subgroup.normalizer (T : Set _))
    {k : ℕ} (hp : s^k = 1) (hx : x ∈ T) : (s*x)^k ∈ full T s := by
  have h : (s*x)^k ∈ T := by
    obtain ⟨y,hy,e⟩ := power_mod_range c hn hx k
    rw [e,hp,one_mul]
    exact T.mul_mem (range_le c hn hy) (T.pow_mem hx _)
  refine ⟨h,Subgroup.mem_centralizer_singleton_iff.mpr (mul_right_cancel (b := x) ?_)⟩
  rw [mul_assoc,mul_assoc,← WeylCoordinates.commutes c hx h,← mul_assoc s x,
    ← pow_succ,← pow_succ']

theorem norm_neutral (c : TorusChart T) (hn : s ∈ Subgroup.normalizer (T : Set _))
    {k : ℕ} (hp : s^k = 1) (hx : x ∈ T) : (s*x)^k ∈ neutral (full T s) := by
  let f (z) : full T s := ⟨_,norm_mem c hn hp (c.coord z).property⟩
  have hcont : Continuous f := (continuous_const.mul (TorusTransport.continuous c) |>.pow k).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (by simp [f,hp])
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨x,hx⟩
  have h := hcont.mapsTo_connectedComponent 1 (show z ∈ connectedComponent
      (1 : LaurentImage.Points c.rank) by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [h1] at h
  exact ⟨f z,h,by simp [f,hz]⟩

theorem root (c : TorusChart T) {k : ℕ} (hk : 0 < k) (hx : x ∈ T) :
    ∃ y ∈ T, y^k = x := by
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨x,hx⟩
  choose u hu using fun i => TorusLattice.zpow_surjective
    (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne') (z i)
  refine ⟨_,(c.coord u).property,?_⟩
  rw [← Subgroup.coe_pow,← map_pow,show u ^ k = z by ext i : 1; simpa using hu i,hz]

theorem decompose (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) (hl : P.T ≤ Q.T)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (hx : x ∈ Q.T) :
    ∃ a ∈ P.T, ∃ b ∈ (displacement Q.chart hn).range, b*a = x := by
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  obtain ⟨z,hz,rfl⟩ := root Q.chart hk hx
  have h := norm_neutral Q.chart hn hp hz
  rw [fixed hr hs hf P Q hl] at h
  obtain ⟨y,hy,e⟩ := power_mod_range Q.chart hn hz k
  refine ⟨_,h,y⁻¹,Subgroup.inv_mem _ hy,?_⟩
  rw [e,hp,one_mul,inv_mul_cancel_left]

theorem translations_finite (hf : IsOfFinOrder s) (hl : P.T ≤ Q.T)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) :
    Set.Finite (↑(P.T ⊓ (displacement Q.chart hn).range) : Set (ComplexGL n)) := by
  refine ((SliceNormalizer.finite hf P.chart P.le).image (s⁻¹ * ·)).subset ?_
  rintro _ ⟨h,x,rfl⟩
  refine ⟨x.val*s*x.val⁻¹,⟨⟨_,(mem_slice_iff P Q hl x.property).mpr h⟩,rfl⟩,?_⟩
  change s⁻¹ * (x.val*s*x.val⁻¹) = delta s x.val
  simp [delta,mul_assoc]

end Langlands.Stabilization.StandardModel.RegularSlice
