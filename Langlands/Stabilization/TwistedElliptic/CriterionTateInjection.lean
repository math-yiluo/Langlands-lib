import Langlands.Cohomology.Tate.TateClassRestriction
import Langlands.Cohomology.Tate.NegativeCorestriction

/-! # A degree-two injection from a subgroup with vanishing invariants -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace Langlands.Tate

set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [Group G] [Fintype G]
    (D : Subgroup G) [Fintype D] [Fintype (G ⧸ D)]

/-- A subgroup fixing no nonzero vector has surjective corestriction in degree −1. -/
theorem corestriction_surjective_of_no_fixed {R : Type u} [CommRing R]
    (X : Rep.{u} R G) (h : ∀ x : X, (∀ d : D, X.ρ d x = x) → x = 0) :
    Function.Surjective (corestriction D X (-1)) := by
  intro y
  obtain ⟨a, ha, rfl⟩ := minusOneClass_surjective X y
  have hn : (Rep.res D.subtype X).ρ.norm a = 0 :=
    h _ (fun d => (Rep.res D.subtype X).ρ.self_norm_apply d a)
  exact ⟨_, corestriction_minusOneClass D X a hn⟩

variable (X : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} X]

/-- If the Tate class lifts on a subgroup fixing no nonzero vector of the
lattice, the map on degree one after tensoring with the lattice is onto. -/
theorem tensor_surjective_of_tate_lift {I C : Rep.{u} IntegralScalar.{u} G} (p : I ⟶ C)
    (h : ∀ x : X, (∀ d : D, X.ρ d x = x) → x = 0)
    (c : groupCohomology C 2) (hc : IsTateClass C c)
    (w : groupCohomology (Rep.res D.subtype I) 2)
    (hw : (groupCohomology.map (MonoidHom.id D) ((Rep.resFunctor D.subtype).map p) 2).hom w =
      (groupCohomology.map D.subtype (𝟙 _) 2).hom c) :
    Function.Surjective ((tateCohomologyFunctor 1).map (p ⊗ₘ 𝟙 X)).hom := by
  rw [show (1 : ℤ) = 2 + -1 by decide]
  intro z
  obtain ⟨y, rfl⟩ := (freeTensorCup G C X c hc (-1)).2 z
  obtain ⟨x, rfl⟩ := corestriction_surjective_of_no_fixed D X h y
  exact tensorH2Cup_corestriction_mem_range C X c I p D (-1) w hw x

private theorem injective_two {R : Type u} [CommRing R] {S : ShortComplex (Rep.{u} R G)}
    (hS : S.ShortExact) (hs : Function.Surjective ((tateCohomologyFunctor 1).map S.g).hom) :
    Function.Injective (groupCohomology.map (MonoidHom.id G) S.f 2).hom := by
  have : Epi ((tateCohomologyFunctor 1).map S.g) := (ModuleCat.epi_iff_surjective _).mpr hs
  have hd : TateCohomology.δ hS 1 = 0 := by
    apply (cancel_epi ((tateCohomologyFunctor 1).map S.g)).mp
    rw [TateCohomology.map_δ, comp_zero]
  have hm : Mono ((tateCohomologyFunctor 2).map S.f) :=
    (TateCohomology.exact₁ hS 1).mono_g hd
  have hi := (ModuleCat.mono_iff_injective _).mp hm
  intro a b e
  let i := TateCohomology.isoGroupCohomology (R := R) (G := G) 2
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (i.app S.X₁).inv)
  apply hi
  have nat := i.inv.naturality S.f
  exact (ConcreteCategory.congr_hom nat a).symm.trans
    ((congrArg (i.app S.X₂).inv e).trans (ConcreteCategory.congr_hom nat b))

/-- In a short exact sequence of coefficients, a local lift of the Tate
class in the quotient gives injectivity in degree two on the kernel
after tensoring by a lattice with no invariants at that subgroup. -/
theorem tensor_injective_two_of_tate_lift {S : ShortComplex (Rep.{u} IntegralScalar.{u} G)}
    (hS : S.ShortExact) (h : ∀ x : X, (∀ d : D, X.ρ d x = x) → x = 0)
    (c : groupCohomology S.X₃ 2) (hc : IsTateClass S.X₃ c)
    (w : groupCohomology (Rep.res D.subtype S.X₂) 2)
    (hw : (groupCohomology.map (MonoidHom.id D) ((Rep.resFunctor D.subtype).map S.g) 2).hom w =
      (groupCohomology.map D.subtype (𝟙 _) 2).hom c) :
    Function.Injective (groupCohomology.map (MonoidHom.id G) (S.f ⊗ₘ 𝟙 X) 2).hom := by
  rw [MonoidalCategory.tensorHom_id]
  apply injective_two (FreeTensor.flat_tensorRight_shortExact S hS X)
  have hs := tensor_surjective_of_tate_lift D X S.g h c hc w hw
  rw [MonoidalCategory.tensorHom_id] at hs
  exact hs

end Langlands.Tate
