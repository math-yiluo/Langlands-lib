import Langlands.TraceFormula.Ordinary.Extension
import Langlands.TraceFormula.Ordinary.NormOneTest

/-! # Central tests admitting a norm-one Hecke lift after extension -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left]

/-- The adelic central subgroup with its character and measure on its
height kernel, and the compact subgroups used for the Hecke tests. -/
structure CentralDatum where
  D : TestCompacts F G
  Z : Subgroup (AdelicGroupPoints F G)
  closed : IsClosed (Z : Set (AdelicGroupPoints F G))
  central : Z ≤ Subgroup.center _
  ζ : Z →* Circle
  continuous : Continuous ζ
  dz : Measure (kernel Z)
  [invariant : Measure.IsMulRightInvariant dz]
  [finite : IsFiniteMeasureOnCompacts dz]

namespace CentralDatum

attribute [local instance] invariant finite

variable {F G} (A : CentralDatum F G)

/-- Projection of norm-one Hecke tests on the full adelic height domain. -/
def project : A.D.normOne →ₗ[ℂ] (domain A.Z → ℂ) :=
  (projection A.Z A.dz A.ζ A.closed A.continuous).comp A.D.normOne.subtype

theorem project_apply (f : A.D.normOne) : A.project f = CentralFibre.project A.Z A.dz A.ζ f.val :=
  rfl

/-- A set of places with a compatible compact open subgroup away from it. -/
structure Level where
  V : Finset (Place F)
  K : Subgroup (awaySubgroup F G V)
  compact : IsCompact (K : Set (awaySubgroup F G V))
  isOpen : IsOpen (K : Set (awaySubgroup F G V))
  unramified : ∀ z : awayCenter V A.Z, z.val ∈ K → A.ζ (awayInclusion V A.Z z) = 1
  split : ∀ x ∈ A.Z, ofPlaces F G V (atPlaces F G V x) ∈ A.Z

namespace Level

variable {A} (L : A.Level)

/-- The local character on the part of the centre inside the height domain. -/
def character : (localCenter L.V A.Z).subgroupOf (localDomain L.V A.Z) →* Circle :=
  restrictCharacter (localCenter_le L.V A.Z) (A.ζ.comp (localInclusion L.V A.Z))

/-- Continuous central tests for which extension by the outside unit
belongs to the projection of the norm-one Hecke space. -/
def space : Submodule ℂ (localDomain L.V A.Z → ℂ) :=
  continuousTestSubmodule _ L.character ⊓
    A.project.range.comap (extend L.V A.Z L.K A.ζ)

theorem mem_space (f : localDomain L.V A.Z → ℂ) :
    f ∈ L.space ↔ f ∈ continuousTestSubmodule _ L.character ∧
      ∃ g : A.D.normOne, A.project g = extend L.V A.Z L.K A.ζ f := Iff.rfl

/-- The function `f × u^V` in the range of central projection. -/
def adelic : L.space →ₗ[ℂ] A.project.range :=
  ((extend L.V A.Z L.K A.ζ).comp L.space.subtype).codRestrict _ (fun f => f.property.2)

theorem adelic_apply (f : L.space) :
    (L.adelic f).val = extend L.V A.Z L.K A.ζ f.val := rfl

theorem adelic_injective : Function.Injective L.adelic := by
  intro f g he
  exact Subtype.ext (extend_injective L.V A.Z L.K A.ζ L.compact L.unramified
    (congrArg Subtype.val he))

theorem adelic_mem (f : L.space) : (L.adelic f).val ∈
    continuousTestSubmodule (A.Z.subgroupOf (domain A.Z))
      (restrictCharacter (center_le_domain A.Z) A.ζ) :=
  extend_mem L.V A.Z L.K A.ζ L.compact L.isOpen L.unramified A.central A.closed L.split
    f.property.1

/-- A linear choice of norm-one lift, using one section for every level. -/
def lift : L.space →ₗ[ℂ] A.D.normOne :=
  (A.project.rangeRestrict.exists_rightInverse_of_surjective
    A.project.range_rangeRestrict).choose.comp L.adelic

theorem project_lift (f : L.space) : A.project (L.lift f) = (L.adelic f).val := by
  have he := (A.project.rangeRestrict.exists_rightInverse_of_surjective
    A.project.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (DFunLike.congr_fun he (L.adelic f))

theorem lift_injective : Function.Injective L.lift := by
  intro f g he
  apply L.adelic_injective
  exact Subtype.ext (by rw [← L.project_lift, ← L.project_lift, he])

/-- Compatibility across levels with identical adelic extensions. -/
theorem lift_eq (L' : A.Level) {f : L.space} {g : L'.space}
    (he : (L.adelic f).val = (L'.adelic g).val) : L.lift f = L'.lift g := by
  unfold lift
  rw [LinearMap.comp_apply, LinearMap.comp_apply, show L.adelic f = L'.adelic g from
    Subtype.ext he]

end Level
end CentralDatum
end Langlands.TraceFormula.Ordinary
