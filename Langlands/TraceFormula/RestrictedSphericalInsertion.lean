import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.PaddedSphericalTraceWeights

/-! # Finite spherical insertions in restricted spectral tests -/

noncomputable section

open AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Hecke
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula

universe u v

variable (F : Type u) [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

variable (U : ∀ p : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (hU : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
  (s : Finset (Global.FinitePlace F))

/-- The finite places carrying the fixed tests or an inserted spherical test. -/
def restrictedSphericalLevel (t : Finset {p : Global.FinitePlace F // p ∉ s}) :
    Finset (Global.FinitePlace F) :=
  s ∪ t.map ⟨Subtype.val, Subtype.val_injective⟩

variable {H : {p : Global.FinitePlace F // p ∉ s} → Type v}
  (spherical : ∀ p, H p → SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)))

/-- Restrict the family of fixed, inserted and unit tests to the enlarged finite level. -/
def restrictedSphericalFiniteTests
    (fixed : ∀ p : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (t : Finset {p : Global.FinitePlace F // p ∉ s}) (h : ∀ p, H p) :
    ∀ p : restrictedSphericalLevel F s t, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)) :=
  fun p => paddedSphericalTests s fixed
    (fun q => TestFunction.characteristic (U q).isClopen (hU q)) spherical t h p.1

/-- A product of local traces with padding by the integral indicators uses the same
tests as the total family with units off the enlarged level. -/
def RestrictedSphericalInsertionStatement : Prop :=
  ∀ (fixed : ∀ p : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (D : ∀ p : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)) → ℂ)
    (e : Finset (Global.FinitePlace F)) (t : Finset {p : Global.FinitePlace F // p ∉ s})
    (h : ∀ p, H p),
    (∏ p : (restrictedSphericalLevel F s t ∪ e : Finset (Global.FinitePlace F)),
      D p.1 (padRestrictedFiniteTests F U hU
        (restrictedSphericalFiniteTests F U hU s spherical fixed t h) p)) =
    ∏ p ∈ s ∪ e ∪ t.map ⟨Subtype.val, Subtype.val_injective⟩,
      D p (paddedSphericalTests s fixed
        (fun q => TestFunction.characteristic (U q).isClopen (hU q)) spherical t h p)

theorem restrictedSphericalInsertion :
    RestrictedSphericalInsertionStatement F U hU s spherical := by
  intro fixed D e t h
  let unit (p : Global.FinitePlace F) := TestFunction.characteristic (U p).isClopen (hU p)
  have hpadded (p : (restrictedSphericalLevel F s t ∪ e : Finset (Global.FinitePlace F))) :
      padRestrictedFiniteTests F U hU (restrictedSphericalFiniteTests F U hU s spherical fixed t h) p =
        paddedSphericalTests s fixed unit spherical t h p.1 := by
    by_cases hp : p.1 ∈ restrictedSphericalLevel F s t
    · rw [padRestrictedFiniteTests, dite_eq_left hp]
      rfl
    · have hps : p.1 ∉ s := fun hs => hp (Finset.mem_union_left _ hs)
      have hpt : (⟨p.1, hps⟩ : {q : Global.FinitePlace F // q ∉ s}) ∉ t := fun ht =>
        hp (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨p.1, hps⟩, ht, rfl⟩))
      simp only [padRestrictedFiniteTests, dite_eq_right hp, paddedSphericalTests,
        dite_eq_right hps, ite_eq_right hpt, unit]
  calc
    _ = ∏ p : (restrictedSphericalLevel F s t ∪ e : Finset (Global.FinitePlace F)),
        D p.1 (paddedSphericalTests s fixed unit spherical t h p.1) :=
      Finset.prod_congr rfl fun p _ => congrArg (D p.1) (hpadded p)
    _ = ∏ p ∈ restrictedSphericalLevel F s t ∪ e,
        D p (paddedSphericalTests s fixed unit spherical t h p) :=
      Finset.prod_coe_sort (restrictedSphericalLevel F s t ∪ e)
        (fun p => D p (paddedSphericalTests s fixed unit spherical t h p))
    _ = _ := by rw [restrictedSphericalLevel, Finset.union_right_comm]

end Langlands.TraceFormula
