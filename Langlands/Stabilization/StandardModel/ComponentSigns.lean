import Langlands.Stabilization.StandardModel.ParameterImage
import Langlands.Endoscopy.Tempered.MokSignsStatement
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Determinant coordinates on the component quotient -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization Coefficient

universe u v i

variable {I : Type i} [Fintype I] (D : Signs I)

/-- The scalar line intersected with the space of admissible determinant signs. -/
def scalarRelations : Submodule Bit D.raw :=
  (Submodule.span Bit {D.z}).comap D.raw.subtype

/-- The presentation by determinants, including the special orthogonal constraint. -/
def signPresentation : D.Presentation.{i,i} where
  S := D.raw ⧸ scalarRelations D
  project := (scalarRelations D).mkQ
  onto := (scalarRelations D).mkQ_surjective
  zero := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x.val ∈ Submodule.span Bit {D.z} ↔ _
    rw [Submodule.mem_span_singleton]
    exact exists_congr fun c => ⟨fun h i => congrFun h.symm i, fun h => (funext h).symm⟩

namespace ParameterImage

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P)

/-- A description of the unbarred components by determinant bits. The last two
conditions apply to the scalar relation only when it satisfies the determinant
constraint. Other fixed central elements are allowed if their signs vanish. -/
structure Determinants where
  det : ψ.centralizer →* Multiplicative D.raw
  onto : Function.Surjective det
  kernel : det.ker = Subgroup.connectedComponentOfOne ψ.centralizer
  fixed : ∀ g ∈ ψ.scalars, det g = 1 ∨ g.val = -1
  neg : ∀ g : ψ.centralizer, g.val = -1 → (det g).toAdd.val = D.z
  exists_neg : D.z ∈ D.raw → ∃ g ∈ ψ.scalars, g.val = -1

variable {D ψ}

/-- Read the signs of a representative modulo the scalar relation. -/
def Determinants.read (d : Determinants D ψ) :
    ψ.centralizer →* Multiplicative (signPresentation D).S :=
  (AddMonoidHom.toMultiplicative (signPresentation D).project.toAddMonoidHom).comp d.det

open MokComponents

/-- The unitary coordinates send every representative to the class of its
orthogonal determinant signs. -/
def Determinants.ReadsUnitary (d : Determinants D ψ) {κ : Type} (odd : κ → Bool)
    (tag : κ → I) (e : ψ.Components ≃* MokComponents.Components odd) : Prop :=
  ∀ g, e (ψ.proj g) = QuotientGroup.mk' _ (Signs.mokSignsOf tag (d.det g).toAdd)

end ParameterImage

open ParameterImage MokComponents

/-- Compare actual quotient maps with determinant presentations. The last
conclusions specialize to the unitary presentation and its regular range. -/
def ComponentSignsStatement : Prop :=
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) {I : Type i} [Fintype I] {D : Signs I} (d : Determinants D ψ),
      (∃ e : ψ.Components ≃* Multiplicative (signPresentation D).S,
        ∀ g, e (ψ.proj g) = d.read g) ∧
      (MokSignsStatement.{i,i} →
        (∀ {κ : Type} (odd : κ → Bool) (tag : κ → I), D.MokLabels odd tag →
          ∃ e : ψ.Components ≃* MokComponents.Components odd, d.ReadsUnitary odd tag e) ∧
        ∀ (q r : ℕ) (tag : Fin r → I), D.MokLabels (odd1 q r) tag →
          (∀ i, D.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) →
          ∃ e : ψ.Components ≃* Case1 q r, d.ReadsUnitary (odd1 q r) tag e ∧
            ∀ g, e (ψ.proj g) ∈ ell1 q r ↔ ∀ i, D.mult i = 2 → (d.det g).toAdd.val i = 1)

end Langlands.Stabilization.StandardModel
