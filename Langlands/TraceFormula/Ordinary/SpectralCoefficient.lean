import Langlands.TraceFormula.Ordinary.InducingWeights
import Mathlib.GroupTheory.Coset.Card

/-! # The coefficient by adjoint restriction and its regular-orbit formula -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open MeasureTheory Langlands.GroupScheme CategoryTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary

universe w

variable {F : Type} [Field F] {S : LeviSystem F} {M N : S.Levi}

namespace LeviSystem

theorem weyl_mono (h : M ≤ N) :
    semistandardLeviRelativeWeylSubgroup S.i M ≤ semistandardLeviRelativeWeylSubgroup S.i N := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := (mem_semistandardLeviRelativeWeylSubgroup S.i M x).mp hx
  have hm : M.val ≤ N.val := h
  exact ⟨n, hm (Over.mk (𝟙 _)) hn, rfl⟩

/-- Right multiplication by the smaller Weyl group identifies the
representatives in the larger one. -/
abbrev WeylCosets (_h : M ≤ N) :=
  ↥(semistandardLeviRelativeWeylSubgroup S.i N) ⧸
    (semistandardLeviRelativeWeylSubgroup S.i M).subgroupOf
      (semistandardLeviRelativeWeylSubgroup S.i N)

instance finiteWeylCosets (h : M ≤ N) : Finite (WeylCosets h) := by
  have := S.reductive.finite_relativeWeylGroup S.i S.maximal
  unfold WeylCosets
  infer_instance

theorem card_weylCosets (h : M ≤ N) :
    Nat.card (WeylCosets h) * S.weylOrder M = S.weylOrder N := by
  have he := Nat.card_congr (Subgroup.subgroupOfEquivOfLe (weyl_mono h)).toEquiv
  unfold weylOrder
  rw [← he]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

theorem card_mul_weight (h : M ≤ N) :
    (Nat.card (WeylCosets h) : ℂ) * S.weight N M = 1 := by
  rw [weight, ← mul_div_assoc, ← Nat.cast_mul, card_weylCosets h, div_self (S.weylOrder_ne _)]

end LeviSystem

variable [NumberField F] {B : LeviInputs S} {L : B.Level}
  [∀ M, MeasurableSpace (L.Rep.{0} M)] (P : L.InducingFamilies.{0})

namespace LeviInputs.Level.InducingFamilies

/-- One occurrence in the transpose of the induction matrix, restricted
to the discrete inducing families. -/
structure Occurrence (N : S.Levi) (π : L.Rep.{0} N) where
  source : S.Levi
  le : source ≤ N
  rho : P.disc source
  twist : L.RelativeTwists le
  copy : Fin ((P.constituents le rho twist).count π)

theorem mem_spectrum_iff (N : S.Levi) (π : L.Rep N) :
    π ∈ P.spectrum N ↔ Nonempty (P.Occurrence N π) := by
  constructor
  · rintro ⟨M, h, ρ, ξ, hm⟩
    exact ⟨⟨M, h, ρ, ξ, ⟨0, Multiset.count_pos.mpr hm⟩⟩⟩
  · rintro ⟨x⟩
    exact ⟨x.source, x.le, x.rho, x.twist, Multiset.count_pos.mp (Fin.pos x.copy)⟩

/-- The single diagonal occurrence at a discrete local class. -/
def diagonalOccurrence (ρ : P.disc M) : P.Occurrence M ρ.val :=
  ⟨M, le_rfl, ρ, 1, ⟨0, Multiset.count_pos.mpr (by simp [P.diagonal])⟩⟩

theorem occurrence_eq_diagonal (ρ : P.disc M) (x : P.Occurrence M ρ.val)
    (hx : x.source = M) : x = P.diagonalOccurrence ρ := by
  rcases x with ⟨K, h, τ, ξ, i⟩
  change K = M at hx
  subst K
  have hτ : ρ.val ∈ P.constituents h τ ξ := Multiset.count_pos.mp (Fin.pos i)
  have he : ρ = τ := Subtype.ext (by simpa only [P.diagonal, Multiset.mem_singleton] using hτ)
  subst τ
  have ht : ξ = 1 := Subsingleton.elim _ _
  subst ξ
  have hi : Subsingleton (Fin ((P.constituents h ρ 1).count ρ.val)) := by
    simp only [P.diagonal, Multiset.count_singleton_self]
    infer_instance
  exact congrArg (fun j => Occurrence.mk M h ρ 1 j) (hi.elim i _)

end LeviInputs.Level.InducingFamilies

open LeviInputs.Level

variable {P} {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C)

/-- The Weyl-weighted transpose sum in (3.12). Each occurrence contributes
one copy of the full outside sum. -/
def spectralCoefficient (N : S.Levi) (π : L.Rep N) : ℂ :=
  ∑' x : P.Occurrence N π, S.weight N x.source * D.weight x.le x.rho x.twist

theorem spectralCoefficient_finite (π : L.Rep N) [Fintype (P.Occurrence N π)] :
    spectralCoefficient D N π =
      ∑ x : P.Occurrence N π, S.weight N x.source * D.weight x.le x.rho x.twist :=
  tsum_fintype _

theorem support_spectralCoefficient (N : S.Levi) :
    Function.support (spectralCoefficient D N) ⊆ P.spectrum N := by
  intro π hπ
  rw [P.mem_spectrum_iff]
  by_contra hn
  have : IsEmpty (P.Occurrence N π) := not_nonempty_iff.mp hn
  exact hπ (by simp [spectralCoefficient])

/-- No generic-orbit comparison is needed at a discrete class which never
occurs in the proper inducing families. -/
theorem spectralCoefficient_of_no_proper (ρ : P.disc M)
    (hn : ∀ x : P.Occurrence M ρ.val, ¬ x.source < M) :
    spectralCoefficient D M ρ.val = C.discrete M ρ := by
  rw [spectralCoefficient, tsum_eq_single (P.diagonalOccurrence ρ)]
  · change S.weight M M * D.weight (le_refl M) ρ 1 = _
    rw [LeviSystem.weight_self, one_mul, D.weight_self]
  · intro x hx
    exact (hx (P.occurrence_eq_diagonal ρ x (x.le.eq_or_lt.resolve_right (hn x)))).elim

namespace LeviInputs.Level.OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

/-- A reindexing of the global classes respecting the two factors separately. -/
structure Transport (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h)
    {π : L.Rep N} (x : P.Occurrence N π) where
  equiv : C.Fibre ρ ≃ C.Fibre x.rho
  order : S.weylOrder x.source = S.weylOrder M
  discrete : ∀ σ, (C.component x.source).data.aDisc (equiv σ).val.val.val =
    (C.component M).data.aDisc σ.val.val.val
  outside : ∀ σ, D.ratio x.source N (equiv σ).val (D.parameter x.le x.twist) =
    D.ratio M N σ.val (D.parameter h ξ)

theorem Transport.weight_eq {D : OutsideData C} {h : M ≤ N} {ρ : P.disc M}
    {ξ : L.RelativeTwists h} {π : L.Rep N} {x : P.Occurrence N π}
    (e : D.Transport h ρ ξ x) :
    S.weight N x.source * D.weight x.le x.rho x.twist = S.weight N M * D.weight h ρ ξ := by
  have he : S.weight N x.source = S.weight N M := by rw [LeviSystem.weight, e.order]; rfl
  rw [he, weight, weight, ← e.equiv.tsum_eq (fun σ => D.term x.le σ.val x.twist)]
  congr 1
  refine tsum_congr fun σ => ?_
  exact congrArg₂ (· * ·) (e.discrete σ) (e.outside σ)

/-- Generic restriction to the discrete inducing data, with its multiplicities
indexed by the relative Weyl cosets and the transported global labels. -/
def Regular (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h) (π : L.Rep N) : Prop :=
  ∃ e : LeviSystem.WeylCosets h ≃ P.Occurrence N π, ∀ w, Nonempty (D.Transport h ρ ξ (e w))

/-- Under the regular restriction description each Weyl quotient cancels
exactly with its weight. -/
theorem coefficient_regular {h : M ≤ N} {ρ : P.disc M} {ξ : L.RelativeTwists h}
    {π : L.Rep N} (hr : D.Regular h ρ ξ π) :
    spectralCoefficient D N π = D.weight h ρ ξ := by
  obtain ⟨e, htr⟩ := hr
  let := Fintype.ofFinite (LeviSystem.WeylCosets h)
  rw [spectralCoefficient, ← e.tsum_eq, tsum_fintype]
  calc
    _ = ∑ _w : LeviSystem.WeylCosets h, S.weight N M * D.weight h ρ ξ :=
      Finset.sum_congr rfl fun w _ => (htr w).some.weight_eq
    _ = D.weight h ρ ξ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        ← mul_assoc, LeviSystem.card_mul_weight h, one_mul]

theorem coefficient_discrete (ρ : P.disc M)
    (hr : D.Regular (le_refl M) ρ 1 ρ.val) :
    spectralCoefficient D M ρ.val = C.discrete M ρ :=
  (D.coefficient_regular hr).trans (D.weight_self ρ 1)

end LeviInputs.Level.OutsideData
end Langlands.TraceFormula.Ordinary
