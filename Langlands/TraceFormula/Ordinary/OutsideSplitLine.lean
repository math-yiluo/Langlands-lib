import Langlands.Stabilization.Spectral.SelectionAgreement
import Langlands.Shimura.LevelHeckeAlgebra

/-! # The level Hecke character of a one-dimensional representation -/

noncomputable section
set_option autoImplicit false
open Classical Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable {G : Type*} [Group G] (ψ : G →* ℂ)

/-- The complex line with the given multiplicative action. -/
def lineAction : Representation ℂ G ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ψ

theorem line_apply (g : G) (z : ℂ) : lineAction ψ g z = ψ g * z := rfl

variable (U : Subgroup G) (h : ∀ g ∈ U, ψ g = 1)

private def generator (h : ∀ g ∈ U, ψ g = 1) : fixedVectors (lineAction ψ) U :=
  ⟨1, fun u => by
    change lineAction ψ u.val 1 = 1
    rw [line_apply, h _ u.property, one_mul]⟩

private def lineValue (h : ∀ g ∈ U, ψ g = 1) : LevelHeckeAlgebra ℂ U →ₗ[ℂ] ℂ where
  toFun a := (a • generator ψ U h).val
  map_add' a b := by rw [add_smul]; rfl
  map_smul' r a := by rw [smul_assoc]; rfl

private theorem smul_lineValue (v : fixedVectors (lineAction ψ) U)
    (a : LevelHeckeAlgebra ℂ U) : a • v = lineValue ψ U h a • v := by
  have e : v = v.val • generator ψ U h := Subtype.ext (show v.val = v.val * 1 by simp)
  conv_lhs => rw [e]
  change heckeAct (lineAction ψ) U U a (v.val • generator ψ U h) = _
  rw [map_smul]
  exact Subtype.ext (mul_comm v.val (lineValue ψ U h a))

/-- The eigencharacter on the fixed line, in volume-one normalization. -/
def lineCharacter (h : ∀ g ∈ U, ψ g = 1) : LevelHeckeAlgebra ℂ U →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap (lineValue ψ U h) (by
    change ((1 : LevelHeckeAlgebra ℂ U) • generator ψ U h).val = 1
    rw [one_smul]
    rfl) (by
    intro a b
    change ((a * b) • generator ψ U h).val = _
    rw [mul_smul, smul_lineValue ψ U h (b • generator ψ U h) a]
    rfl)

theorem lineCharacter_smul (v : fixedVectors (lineAction ψ) U) (a : LevelHeckeAlgebra ℂ U) :
    a • v = lineCharacter ψ U h a • v :=
  smul_lineValue ψ U h v a

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem lineCharacter_doubleCoset (L : CompactOpenLevel G) (hL : ∀ g ∈ L.subgroup, ψ g = 1)
    (g : G) (hg : ∀ k ∈ L.subgroup, k * g = g * k) :
    lineCharacter ψ L.subgroup hL (doubleCoset L g) = ψ g := by
  have he : (heckeElement ℂ L L g : G ⧸ L.subgroup →₀ ℂ) =
      Finsupp.single (g : G ⧸ L.subgroup) 1 := by
    ext q
    rw [heckeElement_apply, Finsupp.single_apply]
    have ho : q ∈ MulAction.orbit L.subgroup (g : G ⧸ L.subgroup) ↔
        (g : G ⧸ L.subgroup) = q := by
      constructor
      · rintro ⟨k, rfl⟩
        change (g : G ⧸ L.subgroup) = (↑(k.val * g) : G ⧸ L.subgroup)
        rw [hg _ k.property]
        exact QuotientGroup.eq.mpr (by simp)
      · rintro rfl
        exact MulAction.mem_orbit_self _
    simp only [ho]
  change (heckeAct (lineAction ψ) _ _ (heckeElement ℂ L L g)
    (generator ψ L.subgroup hL)).val = ψ g
  rw [heckeAct_coe, frobenius_apply, he, Finsupp.linearCombination_single,
    one_smul, cosetVector_mk, line_apply]
  exact mul_one _

omit [IsTopologicalGroup G] in
theorem line_hasAway (A : Subgroup G) (L : CompactOpenLevel A)
    (hL : ∀ g ∈ L.subgroup, ψ g.val = 1) :
    HasAwayHeckeCharacter (lineAction ψ) A L
      (lineCharacter (ψ.comp A.subtype) L.subgroup hL) ⊤ :=
  fun v _ a => lineCharacter_smul (ψ.comp A.subtype) L.subgroup hL v a

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
