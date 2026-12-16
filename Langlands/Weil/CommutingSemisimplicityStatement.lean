import Langlands.Weil.Archimedean
import Langlands.Representation.Category.FiniteIndexSemisimplicity
import Langlands.Representation.Category.NormalRestrictionSemisimplicity
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Complete reducibility and the pointwise Weil semisimplicity test -/

noncomputable section

namespace Langlands

universe u v w

/-- The simultaneous eigenspaces span for a commuting semisimple family. -/
theorem joint_eigenspaces_span {K : Type u} [Field K] [IsAlgClosed K]
    {G : Type v} {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : G → Module.End K V) (hc : ∀ g h, Commute (f g) (f h))
    (hs : ∀ g, (f g).IsSemisimple) :
    (⨆ χ : G → K, ⨅ g, (f g).eigenspace (χ g)) = ⊤ := by
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f (fun i j _ => hc i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
  simpa only [fun i => (hs i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using h

/-- Complete reducibility of a commuting image is equivalent to semisimplicity
of each operator separately. -/
def CommutingSemisimplicityStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {G : Type v} [Group G]
    {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V), (∀ g h, Commute (ρ g) (ρ h)) →
    (ρ.IsSemisimpleRepresentation ↔ ∀ g, Module.End.IsSemisimple (ρ g))

open Weil.Archimedean

/-- For the real Weil group it suffices to test elements in the complex subgroup. -/
theorem CommutingSemisimplicityStatement.realWeil (h : CommutingSemisimplicityStatement.{u, 0, w})
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K RealWeil V) :
    ρ.IsSemisimpleRepresentation ↔ ∀ z, Module.End.IsSemisimple (ρ (RealWeil.ofComplex z)) := by
  let H := RealWeil.toGalois.toMonoidHom.ker
  let : Finite (ℂ ≃ₐ[ℝ] ℂ) := Finite.of_surjective
    (fun b : Bool => if b then Complex.conjAe else 1) (by
      intro σ
      obtain ⟨g, rfl⟩ := RealWeil.toGalois_surjective σ
      exact ⟨g.parity, rfl⟩)
  have m (g : H) : ∃ z, RealWeil.ofComplex z = g.val := by
    have hg := g.property
    change g.val ∈ RealWeil.toGalois.toMonoidHom.ker at hg
    rw [RealWeil.ker_toGalois] at hg
    exact hg
  have hc : ∀ g k : H, Commute (ρ g.val) (ρ k.val) := by
    intro g k
    obtain ⟨z, hz⟩ := m g
    obtain ⟨t, ht⟩ := m k
    rw [← hz, ← ht]
    exact ((Commute.all z t).map RealWeil.ofComplex).map ρ
  have iffH := h (ρ.comp H.subtype) hc
  constructor
  · intro hs z
    have hh := finiteDimensionalNormalRestrictionSemisimplicity K RealWeil V H ρ hs
    exact iffH.mp hh ⟨RealWeil.ofComplex z, RealWeil.toGalois_ofComplex z⟩
  · intro hs
    apply finiteIndexSemisimplicityAscent K RealWeil V H ρ
    apply iffH.mpr
    intro g
    obtain ⟨z, hz⟩ := m g
    change Module.End.IsSemisimple (ρ g.val)
    rw [← hz]
    exact hs z

end Langlands
