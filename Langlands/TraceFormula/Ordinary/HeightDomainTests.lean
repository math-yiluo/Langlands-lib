import Langlands.TraceFormula.Ordinary.Products
import Langlands.Stabilization.Geometric.DistributionBasis

/-! # Test spaces on the central height domains of a global `K`-group

* The component domain `Z.componentDomain V i` of a global `K`-group is the height subgroup
  `heightSubgroup (G.height V i) L` for `L` the image of `a_Z → a_{G_i}`
  (`componentDomain_eq_heightSubgroup`), and the adelic domain is the height subgroup of
  `characterLogHom` (`adelicDomain_eq_heightSubgroup`). When `V` contains the archimedean
  places, the domain on the tuple of a global component is its component domain
  (`domain_indices`).
* `geometricTestsOfFamily` builds a space `GeometricTests ζ V` from any family of submodules of
  functions on the components `Z.domain V j` whose elements satisfy the `ζ_V⁻¹`-equivariance
  law; the space is the product of the component spaces (`componentSubmodule`).
* `continuousGeometricTests` is the instance whose component spaces are the continuous
  `ζ_V⁻¹`-equivariant functions with compact support modulo the image of `Z_V`, for the product
  of the point topologies at the places in `V`.
-/

noncomputable section

open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} (Z : GlobalCentralTorus G)

section Domains

/-- The component domain `G_V^Z` is the height subgroup of the sum of the local heights for the
image of `a_Z → a_{G_i}`. -/
theorem componentDomain_eq_heightSubgroup (V : Finset (Place F)) (i : G.Index) :
    Z.componentDomain V i = heightSubgroup (G.height V i)
      (LinearMap.range (realCharacterDualMap F Z.Z.toGrp (G.component i).G
        (Z.embed i))).toAddSubgroup :=
  rfl

/-- The adelic domain `G(A)^Z` is the height subgroup of `H_G = characterLogHom` for the image
of `a_Z → a_{G_i}`. -/
theorem adelicDomain_eq_heightSubgroup (i : G.Index) :
    Z.adelicDomain i = heightSubgroup (characterLogHom F (G.component i).G).toMonoidHom
      (LinearMap.range (realCharacterDualMap F Z.Z.toGrp (G.component i).G
        (Z.embed i))).toAddSubgroup :=
  rfl

private theorem cast_componentDomain (V : Finset (Place F)) {k i : G.Index}
    (hk : G.indices V k = G.indices V i) (hki : k = i) :
    (hk ▸ Z.componentDomain V k : Subgroup (G.ComponentPoints V (G.indices V i))) =
      Z.componentDomain V i := by
  subst hki
  rfl

/-- If `V` contains the archimedean places, the domain on the tuple of local components of a
global component `i` is the component domain of `i`. -/
theorem domain_indices {V : Finset (Place F)} (harch : ∀ w : NumberField.InfinitePlace F,
    Sum.inl w ∈ V) (i : G.Index) :
    Z.domain V (G.indices V i) = Z.componentDomain V i :=
  cast_componentDomain Z V _ (G.oneToOne V harch (G.onto V (G.indices V i)).choose_spec)

end Domains

section Family

variable {Z} (ζ : Z.Character) (V : Finset (Place F))
  (hc : ∀ j z, Z.embedAt V j z ∈ Z.domain V j)

/-- The `ζ_V⁻¹`-equivariance law of `GeometricTests` on the component `j`:
`f(z x) = ζ_V(z)⁻¹ f(x)` for `z ∈ Z_V`, acting through `Z.embedAt V j`. -/
def IsDomainEquivariant (j : G.Indices V) (f : Z.domain V j → ℂ) : Prop :=
  ∀ (x : Z.domain V j) (z : Z.Points V),
    f (⟨Z.embedAt V j z, hc j z⟩ * x) = ((ζ.onPlaces V z : ℂ)⁻¹) * f x

variable {ζ V hc}

theorem IsDomainEquivariant.add {j : G.Indices V} {f g : Z.domain V j → ℂ}
    (hf : IsDomainEquivariant ζ V hc j f) (hg : IsDomainEquivariant ζ V hc j g) :
    IsDomainEquivariant ζ V hc j (f + g) := by
  intro x z
  simp only [Pi.add_apply, hf x z, hg x z, mul_add]

theorem IsDomainEquivariant.smul {j : G.Indices V} {f : Z.domain V j → ℂ}
    (hf : IsDomainEquivariant ζ V hc j f) (c : ℂ) :
    IsDomainEquivariant ζ V hc j (c • f) := by
  intro x z
  simp only [Pi.smul_apply, smul_eq_mul, hf x z, mul_left_comm c]

theorem isDomainEquivariant_zero (j : G.Indices V) :
    IsDomainEquivariant ζ V hc j 0 := by
  intro x z
  simp

variable (ζ V)

/-- A space `GeometricTests ζ V` from a family of component spaces whose elements are
`ζ_V⁻¹`-equivariant: the space is the product of the component spaces. -/
def geometricTestsOfFamily (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hc : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) (S : ∀ j, Submodule ℂ (Z.domain V j → ℂ))
    (hS : ∀ j, ∀ f ∈ S j, IsDomainEquivariant ζ V hc j f) : GeometricTests ζ V where
  arch := harch
  center_mem := hc
  space := componentSubmodule S
  equivariant f j x z := hS j _ (mem_componentSubmodule.mp f.2 j) x z

@[simp] theorem geometricTestsOfFamily_space
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hc : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) (S : ∀ j, Submodule ℂ (Z.domain V j → ℂ))
    (hS : ∀ j, ∀ f ∈ S j, IsDomainEquivariant ζ V hc j f) :
    (geometricTestsOfFamily ζ V harch hc S hS).space = componentSubmodule S :=
  rfl

end Family

section Continuous

attribute [local instance] Component.pointTopology

variable {Z} (ζ : Z.Character) (V : Finset (Place F))
  (hc : ∀ j z, Z.embedAt V j z ∈ Z.domain V j)

/-- The image of `Z_V` in the component domain `Z.domain V j`. -/
def domainCenter (j : G.Indices V) : Subgroup (Z.domain V j) :=
  (Z.embedAt V j).range.subgroupOf (Z.domain V j)

/-- The continuous `ζ_V⁻¹`-equivariant functions on `Z.domain V j` with compact support modulo
the image of `Z_V`, for the product of the point topologies at the places of `V`. -/
def continuousDomainSubmodule (j : G.Indices V) : Submodule ℂ (Z.domain V j → ℂ) where
  carrier := {f | Continuous f ∧ IsDomainEquivariant ζ V hc j f ∧
    HasCompactSupportModulo (domainCenter V j) f}
  zero_mem' := ⟨continuous_const, isDomainEquivariant_zero j, hasCompactSupportModulo_zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.1.smul c, hf.2.2.smul c⟩

theorem mem_continuousDomainSubmodule {j : G.Indices V} {f : Z.domain V j → ℂ} :
    f ∈ continuousDomainSubmodule ζ V hc j ↔ Continuous f ∧ IsDomainEquivariant ζ V hc j f ∧
      HasCompactSupportModulo (domainCenter V j) f :=
  Iff.rfl

/-- The continuous test space on the central height domain `G_V^Z`, as `GeometricTests ζ V`. -/
def continuousGeometricTests (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    GeometricTests ζ V :=
  geometricTestsOfFamily ζ V harch hc (continuousDomainSubmodule ζ V hc)
    (fun _ _ hf => hf.2.1)

theorem mem_continuousGeometricTests_space
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) {f : Z.Domain V → ℂ} :
    f ∈ (continuousGeometricTests ζ V hc harch).space ↔
      Continuous f ∧ ∀ j, IsDomainEquivariant ζ V hc j (fun x => f ⟨j, x⟩) ∧
        HasCompactSupportModulo (domainCenter V j) (fun x => f ⟨j, x⟩) := by
  change f ∈ componentSubmodule _ ↔ _
  rw [mem_componentSubmodule, continuous_sigma_iff]
  exact ⟨fun h => ⟨fun j => (h j).1, fun j => ⟨(h j).2.1, (h j).2.2⟩⟩,
    fun h j => ⟨h.1 j, (h.2 j).1, (h.2 j).2⟩⟩

end Continuous

end Langlands.TraceFormula.Ordinary
