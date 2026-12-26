import Langlands.Stabilization.TwistedElliptic.ConormRatio
import Mathlib.GroupTheory.IndexNSmul

/-! # Integral coordinates from a finite-index conorm pullback -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints

universe u

section Lattice

variable {X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]
  [Module.IsTorsionFree ℤ X] [Finite T] {n : ℕ}

/-- A torsion-free subgroup of finite index has the rank of the free coordinates. -/
private theorem source_basis (B : ((Fin n → ℤ) × T) ≃+ Y)
    (f : X →+ Y) (hf : Function.Injective f) (hi : f.range.index ≠ 0) :
    Nonempty ((Fin n → ℤ) ≃+ X) := by
  let p := (AddMonoidHom.fst (Fin n → ℤ) T).comp B.symm.toAddMonoidHom
  have hp : Function.Surjective p := by
    intro z
    refine ⟨B (z, 0), ?_⟩
    change (B.symm (B (z, 0))).1 = z
    rw [B.symm_apply_apply]
  let g := p.comp f
  have hg : Function.Injective g := by
    apply (AddMonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz : (B.symm (f x)).1 = 0 := hx
    change x = 0
    apply (smul_eq_zero_iff_right (show (Nat.card T : ℤ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')).mp
    rw [natCast_zsmul]
    apply hf
    apply B.symm.injective
    rw [map_zero, map_zero, map_nsmul, map_nsmul]
    exact Prod.ext ((congrArg (Nat.card T • ·) hz).trans (smul_zero _)) card_nsmul_eq_zero'
  let _ : g.range.FiniteIndex := by
    rw [show g.range = f.range.map p from AddMonoidHom.range_comp _ _]
    exact ⟨ne_zero_of_dvd_ne_zero hi (f.range.index_map_dvd hp)⟩
  let _ : Module.Free ℤ g.range := inferInstanceAs (Module.Free ℤ g.range.toIntSubmodule)
  let _ : Module.Finite ℤ g.range := inferInstanceAs (Module.Finite ℤ g.range.toIntSubmodule)
  let e := LinearEquiv.ofFinrankEq (Fin n → ℤ) g.range
    (AddSubgroup.finrank_eq_of_finiteIndex g.range).symm
  have hb : Function.Bijective g.rangeRestrict := by
    refine ⟨fun _ _ h => hg (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  exact ⟨e.toAddEquiv.trans (AddEquiv.ofBijective g.rangeRestrict hb).symm⟩

end Lattice

variable {F : Type u} [Field F] [NumberField F]
  {I H : GroupScheme (Spec (CommRingCat.of F))}

namespace IsCharacterBasis

variable {n : ℕ} {χ : Fin n → rationalCharacters I}

omit [NumberField F] in
/-- Write characters in the free coordinates and the torsion summand. -/
def equiv (hχ : IsCharacterBasis χ) :
    ((Fin n → ℤ) × characterTorsion I) ≃+ rationalCharacters I :=
  AddEquiv.ofBijective
    (show ((Fin n → ℤ) × characterTorsion I) →+ rationalCharacters I from
      { toFun := fun b => (∑ j : Fin n, b.1 j • χ j) + b.2.val
        map_zero' := by simp
        map_add' := by
          intro a b
          simp only [Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.snd_add,
            AddSubgroup.coe_add]
          abel }) hχ

omit [NumberField F] in
theorem equiv_torsion (hχ : IsCharacterBasis χ) (t : characterTorsion I) :
    hχ.equiv (0, t) = t.val := by
  change (∑ j : Fin n, (0 : Fin n → ℤ) j • χ j) + t.val = t.val
  simp

end IsCharacterBasis

namespace ConormCharacters

variable [Module.IsTorsionFree ℤ (rationalCharacters H)] {ν : SplitMeasure I}
  {φ : positiveCentre I → positiveCentre H}

/-- The target Haar normalization supplies a basis modulo torsion.
Finite index determines the rank on the connected source. -/
def ofFiniteIndex (hν : IsSplitHaar ν)
    (f : rationalCharacters H →+ rationalCharacters I)
    (hf : Function.Injective f) (hi : f.range.index ≠ 0)
    (he : ∀ z : positiveCentre I, ∀ χ : rationalCharacters H,
      characterLog F H (φ z).val χ = characterLog F I z.val (f χ)) :
    ConormCharacters φ := by
  let _ := hν.2.1
  let n := hν.2.2.1.choose
  let χ := hν.2.2.1.choose_spec.choose
  have hχ : IsCharacterBasis χ := hν.2.2.1.choose_spec.choose_spec
  exact ⟨f, hf, n, ⟨(source_basis hχ.equiv f hf hi).some, hχ.equiv⟩, hχ.equiv_torsion, he⟩

theorem ratio_eq_index_of_finiteIndex (hs : SplitCentreStatement.{u}) (hH : IsConnectedReductive H)
    {μ : SplitMeasure H} (hμ : IsSplitHaar μ) (hν : IsSplitHaar ν)
    (hφ : Measurable φ) {c : ℝ≥0} (hc : μ = c • ν.map φ)
    (f : rationalCharacters H →+ rationalCharacters I)
    (hf : Function.Injective f) (hi : f.range.index ≠ 0)
    (he : ∀ z : positiveCentre I, ∀ χ : rationalCharacters H,
      characterLog F H (φ z).val χ = characterLog F I z.val (f χ)) :
    (c : ℝ) = (f.range.index : ℝ) :=
  (ofFiniteIndex hν f hf hi he).ratio_eq_index hs hH hμ hν hφ hc

end ConormCharacters

end Langlands.Stabilization.TwistedElliptic
