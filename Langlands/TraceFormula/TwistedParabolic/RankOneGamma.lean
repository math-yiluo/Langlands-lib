import Langlands.TraceFormula.TwistedParabolic.Cutoff

/-! # The translated dual cone for a single orbit of simple roots -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic.RankOne

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation

/-- Signed characteristic function in the real orbit-weight coordinate. -/
def gamma (x h : ℝ) : ℝ := (if 0 < h then 1 else 0) - (if x < h then 1 else 0)

theorem gamma_indicator (x : ℝ) : gamma x =
    (Set.Ioc 0 x).indicator (fun _ => (1 : ℝ)) - (Set.Ioc x 0).indicator (fun _ => 1) := by
  funext h
  by_cases a : 0 < h <;> by_cases b : x < h <;>
    simp [gamma, Set.indicator, Set.mem_Ioc, a, b, ← not_lt]

theorem gamma_ne_zero {x h : ℝ} (hn : gamma x h ≠ 0) :
    min 0 x < h ∧ h ≤ max 0 x := by
  rw [gamma_indicator, Pi.sub_apply] at hn
  by_contra he
  have ha : h ∉ Set.Ioc 0 x := fun ha => he
    ⟨lt_of_le_of_lt (min_le_left _ _) ha.1, ha.2.trans (le_max_right _ _)⟩
  have hb : h ∉ Set.Ioc x 0 := fun hb => he
    ⟨lt_of_le_of_lt (min_le_right _ _) hb.1, hb.2.trans (le_max_left _ _)⟩
  exact hn (by rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, sub_zero])

private theorem interval_integrable (a b : ℝ) :
    Integrable ((Set.Ioc a b).indicator (fun _ => (1 : ℝ))) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

theorem gamma_integrable (x : ℝ) : Integrable (gamma x) := by
  rw [gamma_indicator]
  exact (interval_integrable 0 x).sub (interval_integrable x 0)

theorem integral_gamma (x : ℝ) : (∫ h, gamma x h) = x := by
  simp only [gamma_indicator, Pi.sub_apply]
  rw [integral_sub (interval_integrable 0 x) (interval_integrable x 0),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, Real.volume_real_Ioc, Real.volume_real_Ioc,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem gamma_add (x y h : ℝ) : gamma (x + y) h = gamma x h + gamma y (h - x) := by
  have hxy : y < h - x ↔ x + y < h := by rw [lt_sub_iff_add_lt, add_comm y x]
  simp only [gamma, sub_pos, hxy]
  ring

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) {σ : Equiv.Perm (simpleRelativeRoots i ν)}
  (hσ : Nat.card (Orbit σ) = 1) (o : Orbit σ)

local notation "w" => orbitWeight hG hi D σ o

include hσ in
theorem tauHat_empty (v : V T) :
    tauHat hG hi D σ ∅ v = if 0 < w v then 1 else 0 := by
  have := (Nat.card_eq_one_iff_unique.mp hσ).1
  have he : (∀ j : ↥((∅ : Index σ)ᶜ), 0 < project hG hi D σ ∅ v j) ↔ 0 < w v := by
    refine ⟨fun h => h ⟨o, by simp⟩, ?_⟩
    intro h j
    change 0 < orbitWeight hG hi D σ j.val v
    rwa [Subsingleton.elim j.val o]
  rw [tauHat, strict, if_congr he rfl rfl]

theorem tauHat_univ (σ : Equiv.Perm (simpleRelativeRoots i ν)) (v : V T) :
    tauHat hG hi D σ Set.univ v = 1 := by
  rw [tauHat, strict, ite_eq_left]
  exact fun j => (j.property (Set.mem_univ _)).elim

include hσ in
theorem tauHat_sub (H X : V T) :
    (tauHat hG hi D σ ∅ (H - X) : ℂ) = (tauHat hG hi D σ ∅ H : ℂ) - gamma (w X) (w H) := by
  simp only [tauHat_empty hG hi D hσ o, map_sub, sub_pos, gamma]
  split_ifs <;> norm_num

variable [NumberField F] {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "ht" => height hi hK hρ

/-- The shift in the signed interval at a point of the ambient group. -/
def shift (g z : A) : ℝ := w (ht g - ht (g * z))

theorem shift_eq (g z : A) {k : A} (hk : k ∈ K)
    {p : AdelicGroupPoints F (Standard.parabolicScheme i ν ∅)}
    (hg : AdelicGroupPoints.map F _ G (Standard.parabolicHom i ν ∅) p * k = g) :
    shift hG hi D o hK hρ g z = -w (ht (k * z)) := by
  unfold shift height
  have hadd (a b' : RealCharacterDual F (Standard.parabolicScheme i ν ∅)) :
      toA0 hi.isSplitSubtorus.1 hρ (a + b') =
        toA0 hi.isSplitSubtorus.1 hρ a + toA0 hi.isSplitSubtorus.1 hρ b' := by
    unfold toA0
    rw [map_add, LinearMap.add_comp, map_add]
  rw [hK.height_eq hk hg, ← hg, mul_assoc, hK.height_map_mul, hadd,
    sub_add_cancel_left, map_neg]

include hσ in
theorem tauHat_mul (t : V T) (g z : A) :
    (tauHat hG hi D σ ∅ (ht (g * z) - t) : ℂ) = (tauHat hG hi D σ ∅ (ht g - t) : ℂ) -
      gamma (shift hG hi D o hK hρ g z) (w (ht g - t)) := by
  have he := tauHat_sub hG hi D hσ o (ht g - t) (ht g - ht (g * z))
  rw [show ht g - t - (ht g - ht (g * z)) = ht (g * z) - t by abel] at he
  exact he

end Langlands.TraceFormula.TwistedParabolic.RankOne
