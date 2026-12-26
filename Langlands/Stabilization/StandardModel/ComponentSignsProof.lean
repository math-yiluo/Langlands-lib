import Langlands.Stabilization.StandardModel.ComponentSigns

/-! # Computing the quotient in determinant coordinates -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open MokComponents

universe u v i

namespace ParameterImage.Determinants

variable {I : Type i} [Fintype I] {D : Signs I}
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} (d : Determinants D ψ)

private def project (D : Signs I) : Multiplicative D.raw →* Multiplicative (signPresentation D).S :=
  AddMonoidHom.toMultiplicative (signPresentation D).project.toAddMonoidHom

private theorem project_ker : (project D).ker = ψ.scalars.map d.det := by
  ext a
  change (signPresentation D).project a.toAdd = 0 ↔ ∃ g ∈ ψ.scalars, d.det g = a
  rw [(signPresentation D).zero]
  constructor
  · rintro ⟨c, hc⟩
    have hbit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases hbit c with rfl | rfl
    · refine ⟨1, ψ.scalars.one_mem, ?_⟩
      rw [map_one]
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (funext fun i => by rw [hc, zero_mul]; rfl)
    · have ha : a.toAdd.val = D.z := funext fun i => by rw [hc, one_mul]
      obtain ⟨g, hg, hn⟩ := d.exists_neg (ha ▸ a.toAdd.property)
      exact ⟨g, hg, Multiplicative.toAdd.injective (Subtype.ext ((d.neg g hn).trans ha.symm))⟩
  · rintro ⟨g, hg, rfl⟩
    rcases d.fixed g hg with h | h
    · exact ⟨0, fun i => by rw [h, zero_mul]; rfl⟩
    · exact ⟨1, fun i => by rw [d.neg g h, one_mul]⟩

theorem read_kernel : d.read.ker = ψ.componentKernel := by
  change ((project D).comp d.det).ker = _
  rw [← MonoidHom.comap_ker, d.project_ker, Subgroup.comap_map_eq, d.kernel,
    sup_comm, componentKernel]

theorem read_surjective : Function.Surjective d.read := by
  intro a
  obtain ⟨b, hb⟩ := (signPresentation D).onto a.toAdd
  obtain ⟨g, hg⟩ := d.onto (Multiplicative.ofAdd b)
  refine ⟨g, ?_⟩
  change project D (d.det g) = a
  rw [hg]
  exact Multiplicative.toAdd.injective hb

/-- The component equivalence, using the actual projection on representatives. -/
def equiv : ψ.Components ≃* Multiplicative (signPresentation D).S :=
  (QuotientGroup.quotientMulEquivOfEq d.read_kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective d.read d.read_surjective)

@[simp] theorem equiv_proj (g : ψ.centralizer) : d.equiv (ψ.proj g) = d.read g := rfl

variable {κ : Type} {odd : κ → Bool} {tag : κ → I}

private def unitary (α : (signPresentation D).S ≃ MokComponents.Components odd)
    (hα : Signs.ReadsMok (signPresentation D) odd tag α) :
    ψ.Components ≃* MokComponents.Components odd :=
  d.equiv.trans { toEquiv := Multiplicative.toAdd.trans α
                  map_mul' := fun x y => hα.1 x.toAdd y.toAdd }

private theorem reads_unitary (α : (signPresentation D).S ≃ MokComponents.Components odd)
    (hα : Signs.ReadsMok (signPresentation D) odd tag α) :
    d.ReadsUnitary odd tag (d.unitary α hα) := fun g => hα.2 (d.det g).toAdd

private theorem regular (a : D.raw) :
    Signs.InSum (signPresentation D) .regular ((signPresentation D).project a) ↔
      ∀ i, D.mult i = 2 → a.val i = 1 := by
  constructor
  · rintro ⟨b, hb, h⟩ i hi
    have he : (signPresentation D).project (a - b) = 0 := by rw [map_sub, hb, sub_self]
    obtain ⟨c, hc⟩ := ((signPresentation D).zero _).mp he
    have hz : D.z i = 0 := by
      unfold Signs.z
      split
      · rw [hi]; exact (by decide : ((2 : ℕ) : Bit) = 0)
      · rfl
    have hab : a.val i - b.val i = c * D.z i := hc i
    rw [hz, mul_zero] at hab
    exact (sub_eq_zero.mp hab).trans (h i hi)
  · exact fun h => ⟨a, rfl, h⟩

end ParameterImage.Determinants

open ParameterImage

theorem componentSigns : ComponentSignsStatement.{u,v,i} := by
  intro W _ L P _ ψ I _ D d
  refine ⟨⟨d.equiv, d.equiv_proj⟩, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := h (signPresentation D)
  constructor
  · intro κ odd tag htag
    obtain ⟨α, hα⟩ := h1 odd tag htag
    exact ⟨d.unitary α hα, d.reads_unitary α hα⟩
  · intro q r tag htag hmult
    obtain ⟨α, hα, hs⟩ := h2 q r tag htag hmult
    refine ⟨d.unitary α hα, d.reads_unitary α hα, fun g => ?_⟩
    exact (hs ((signPresentation D).project (d.det g).toAdd)).symm.trans
      (Determinants.regular (d.det g).toAdd)

end Langlands.Stabilization.StandardModel
