import Langlands.Stabilization.Global.Hecke
import Langlands.Global.AdelicTestFunctionCompactAverage
import Langlands.Global.AdelicSplitCenterHaar

/-! # Restriction of ordinary adelic Hecke tests to the norm-one group -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Stabilization.Global
open Langlands.HarmonicAnalysis Langlands.Hecke

namespace Langlands.TraceFormula.Ordinary

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "A∞" => InfiniteAdelicGroupPoints F G

/-- The compact subgroups for the two archimedean type bounds and the finite levels. -/
structure TestCompacts where
  K : Subgroup A∞
  compact : IsCompact (K : Set A∞)
  Kf : OpenSubgroup (FiniteAdelicGroupPoints F G)
  compact_finite : IsCompact (Kf : Set (FiniteAdelicGroupPoints F G))

namespace TestCompacts

variable {F G} (D : TestCompacts F G)

/-- Ordinary ambient Hecke data, before projecting to a central character. -/
def ordinary : HeckeData F G where
  θ := ContinuousMulEquiv.refl _
  X := ⊥
  closed := isClosed_singleton
  central := bot_le
  fixed _ := rfl
  χ := 1
  K := D.K
  compact := D.compact
  Kf := D.Kf
  compact_finite := D.compact_finite

/-- The ambient test can be used directly in the adelic kernel. -/
theorem isTest (f : D.ordinary.space) : IsAdelicTestFunction F G f.val := by
  obtain ⟨hs, ⟨C, hC, hc⟩, _, b, _, _, hl, _⟩ := f.property
  refine ⟨hs, HasCompactSupport.of_support_subset_isCompact hC ?_,
    b.level.toSubgroup, b.level.isOpen, hl⟩
  intro x hx
  obtain ⟨y, hy, z, rfl⟩ := hc x hx
  have hz : z.val = 1 := z.property
  rwa [hz, mul_one]

/-- Restriction to the joint kernel of the adelic character norms. -/
def restrict : D.ordinary.space →ₗ[ℂ] C_c(H, ℂ) where
  toFun f := ⟨⟨fun x => f.val x.val, (D.isTest f).1.1.comp continuous_subtype_val⟩,
    (D.isTest f).2.1.comp_isClosedEmbedding
      (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem restrict_apply (f : D.ordinary.space) (x : H) :
    D.restrict f x = f.val x.val := rfl

/-- A norm-one test is a function on the norm-one group. Different ambient lifts
with the same restriction yield the same element. -/
def normOne : Submodule ℂ C_c(H, ℂ) := D.restrict.range

def toNormOne : D.ordinary.space →ₗ[ℂ] D.normOne := D.restrict.rangeRestrict

@[simp] theorem toNormOne_apply (f : D.ordinary.space) (x : H) :
    (D.toNormOne f).val x = f.val x.val := rfl

theorem toNormOne_surjective : Function.Surjective D.toNormOne := by
  intro f
  obtain ⟨g, hg⟩ := f.property
  exact ⟨g, Subtype.ext hg⟩

theorem toNormOne_eq_iff (f g : D.ordinary.space) :
    D.toNormOne f = D.toNormOne g ↔ Set.EqOn f.val g.val (H : Set A) := by
  constructor
  · intro he x hx
    exact congrArg (fun t : D.normOne => t.val ⟨x, hx⟩) he
  · intro he
    apply Subtype.ext
    ext x
    exact he x.property

variable {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)

include hd in
theorem translate_mem (f : D.ordinary.space) (z : A) (hz : ∀ x, Commute z x) :
    (fun x => f.val (z * x)) ∈ D.ordinary.space := by
  have ht : IsAdelicTestFunction F G (fun x => f.val (z * x)) := by
    simpa only [mul_one] using isAdelicTestFunction_comp_mul_mul hd (D.isTest f) z 1
  obtain ⟨_, _, he, b, l, r, i, j⟩ := f.property
  refine ⟨ht.1, ⟨_, ht.2.1, ?_⟩, ?_, b, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨x, subset_tsupport _ hx, 1, mul_one _⟩
  · intro x a
    simpa only [mul_assoc] using he (z * x) a
  · intro x
    have aux (y : A) : z * (y * x) = y * (z * x) := by
      rw [← mul_assoc, (hz y).eq, mul_assoc]
    simpa only [aux] using l (z * x)
  · intro x
    simpa only [mul_assoc] using r (z * x)
  · intro k hk x
    dsimp only
    rw [← mul_assoc, (hz _).eq, mul_assoc, i k hk]
  · intro k hk x
    simpa only [mul_assoc] using j k hk (z * x)

/-- Central translation of an ambient lift followed by restriction. -/
def slice (f : D.ordinary.space) (z : A) (hz : ∀ x, Commute z x) : D.normOne :=
  D.toNormOne ⟨_, D.translate_mem hd f z hz⟩

@[simp] theorem slice_apply (f : D.ordinary.space) (z : A) (hz : ∀ x, Commute z x) (x : H) :
    (D.slice hd f z hz).val x = f.val (z * x.val) := rfl

/-- Translation by a norm-one central point is independent of the lift. -/
theorem slice_congr (f g : D.ordinary.space) (he : D.toNormOne f = D.toNormOne g)
    (z : H) (hz : ∀ x, Commute z.val x) : D.slice hd f z.val hz = D.slice hd g z.val hz := by
  apply Subtype.ext
  ext x
  exact (D.toNormOne_eq_iff f g).mp he ((normOneSubgroup F G).mul_mem z.property x.property)

/-- Translation inside the norm-one group, as a linear map on actual tests. -/
def translate (z : H) (hz : ∀ x, Commute z.val x) : D.normOne →ₗ[ℂ] D.normOne where
  toFun t := ⟨⟨⟨fun x => t.val (z * x), t.val.continuous.comp (continuous_const.mul continuous_id)⟩,
    t.val.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z)⟩, by
      obtain ⟨f, rfl⟩ := D.toNormOne_surjective t
      exact (D.slice hd f z.val hz).property⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem translate_apply (z : H) (hz : ∀ x, Commute z.val x) (t : D.normOne) (x : H) :
    (D.translate hd z hz t).val x = t.val (z * x) := rfl

local notation "Fp" => Langlands.Global.FinitePlace F
local notation "Gp" => fun p : Fp => PlaceGroupPoints F G (Sum.inr p)

/-- For trivial central datum, adjoining omitted unit factors does not change the
norm-one test, even if the ambient lifts are only specified along that subgroup. -/
theorem unit_enlarge (U : ∀ p : Fp, OpenSubgroup (Gp p))
    (hU : ∀ p, IsCompact (U p : Set (Gp p))) {S T : Finset Fp} (hST : S ⊆ T)
    (finf : A∞ → ℂ) (fs : ∀ p : Fp, SchwartzBruhat (Gp p))
    (f g : D.ordinary.space)
    (hf : Set.EqOn f.val (restrictedAdelicTest U S finf fs) (H : Set A))
    (hg : Set.EqOn g.val (restrictedAdelicTest U T finf
      (fun p => if p ∈ S then fs p else TestFunction.subgroupIndicator (U p) (hU p)))
      (H : Set A)) : D.toNormOne f = D.toNormOne g := by
  rw [restrictedAdelicTest_enlarge U hU hST finf fs] at hg
  exact (D.toNormOne_eq_iff f g).mpr (hf.trans hg.symm)

variable [LocallyOfFiniteType G.X.hom]

/-- The norm-one inner integral of each split translate uses the same norm-one Haar. -/
theorem integral_slices (f : D.ordinary.space)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral i) :
    (∫ x : A, f.val x ∂Measure.haar) =
      ∫ a : intrinsicSubgroup F T, ∫ n : H,
        (D.slice hd f (positivePointMap F G T i a) (positivePointMap_commute F G T i hc a)).val n
        ∂Measure.haar ∂normalizedPositiveHaarMeasure F G T i hi I e hc :=
  integral_normOneDecomposition_fubini F G T i hi I e hc f.val
    ((D.isTest f).1.1.integrable_of_hasCompactSupport (D.isTest f).2.1)

end TestCompacts
end Langlands.TraceFormula.Ordinary
