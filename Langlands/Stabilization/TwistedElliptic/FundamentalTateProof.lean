import Langlands.Stabilization.TwistedElliptic.FundamentalTate
import Langlands.ClassFieldTheory.Global.IdeleClassFundamentalTateInput

/-! # Proof of the Tate conditions for the normalized global fundamental classes -/

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open _root_.CategoryTheory ClassFieldTheory.Global ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false

private theorem fundamentalClasses_spec :
    FundamentalClass.Generates fundamentalClasses.{u} ∧
      FundamentalClass.Restriction fundamentalClasses.{u} :=
  let h := (fundamentalClass_exists (fun p _ => (localRelativeClassFormation.{u} p).choose)
    fun p _ => ⟨(localRelativeClassFormation.{u} p).choose_spec.2.1,
      (localRelativeClassFormation.{u} p).choose_spec.1⟩).choose_spec
  ⟨h.1, h.2.1⟩

/-- The normalized global fundamental classes satisfy Tate's subgroup conditions. -/
theorem fundamentalTate : FundamentalTateStatement.{u} := by
  intro F E _ _ _ _ _ _ _ S
  obtain ⟨h1, h2, h3⟩ := fundamentalClass_subgroupConditions F E fundamentalClasses.{u}
    fundamentalClasses_spec.1 fundamentalClasses_spec.2 S
  refine ⟨ModuleCat.isZero_of_subsingleton _, ?_, fun y => ?_⟩
  · have h := Nat.card_zmultiples (ConcreteCategory.hom (groupCohomology.map S.subtype
      (𝟙 (Rep.res S.subtype (relativeIdeleClassRepresentation F E))) 2)
        (fundamentalClasses.{u} F E))
    rw [h3, Nat.card_congr AddSubgroup.topEquiv.toEquiv, h2] at h
    exact h.symm
  · have hy : y ∈ AddSubgroup.zmultiples (ConcreteCategory.hom (groupCohomology.map S.subtype
        (𝟙 (Rep.res S.subtype (relativeIdeleClassRepresentation F E))) 2)
          (fundamentalClasses.{u} F E)) := h3 ▸ AddSubgroup.mem_top y
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨m, hm.symm⟩

end Langlands.Stabilization.TwistedElliptic.Adelic
