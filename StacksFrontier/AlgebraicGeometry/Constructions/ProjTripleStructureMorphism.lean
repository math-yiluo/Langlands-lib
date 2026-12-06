module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartCocycle
public import StacksFrontier.AlgebraicGeometry.Properties.AmpleProjOpenImmersion
public import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Basic
public import StacksFrontier.Topology.Sheaves.Glueing.OModuleMapGluing
public import StacksFrontier.AlgebraicGeometry.SectionRingProjMorphism.ToSpecZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The structure morphism recovered from the degree-zero part of a triple

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `X = Proj(A)`, let `d ≥ 1`, let `Y` be a scheme, `L` an
invertible `𝒪_Y`-module and `ψ : A^{(d)} ⟶ Γ_*(Y, L)` a graded ring map. [Stacks, Tag 01N8]
attaches to such a triple a morphism `φ : Y ⟶ U_d ⊆ X`. This file constructs the ring map
`A_0 → Γ(Y, 𝒪_Y)` given by the degree-zero part of `ψ` divided by the unit section of `L^{⊗ 0}`,
and proves that `φ` followed by the structure morphism `X → Spec(A_0)` is the morphism this ring
map determines through the affine adjunction of [Stacks, Tag 01I1]. Over an affine base
`S = Spec(R)` this is the compatibility with `φ` of the structure morphism `Y → S` recovered in
the proof of [Stacks, Tag 01NU].

## Main definitions

* `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.unitGlobal`: **the unit section of
  `L^{⊗ 0}`**, the global section of the monoidal unit attached to its identity.
* `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.divUnit`: division by the unit section,
  the identification `Γ(L^{⊗ 0}, W) ≅ Γ(Y, W)`.
* `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.degreeZeroHom`: **the ring map
  `A_0 ⟶ Γ(Y, 𝒪_Y)` of a triple**, the degree-zero component of `ψ` divided by the unit section.

## Main results

* `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.toSpecZero_appLE`: the structure morphism
  `Proj(A) ⟶ Spec(A_0)` of Mathlib's `AlgebraicGeometry.Proj.toSpecZero`, read on sections over a
  standard open `D₊(g)` of a homogeneous `g` of positive degree, is the inclusion
  `A_0 → A_{(g)}` of the degree-zero part into the degree-zero localization.
* `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.toProj_comp_toSpecZero`: **the morphism
  classified by a triple is compatible with the structure morphism to `Spec(A_0)`**: for a pair
  `(φ, α)` compatible with `ψ`, the composite of `φ : Y ⟶ X` with `Proj(A) ⟶ Spec(A_0)` is the
  morphism `Y ⟶ Spec(A_0)` that the ring map `degreeZeroHom` determines.
* `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.toProj_comp_toSpecZero_over_affine`: the
  same over an affine base: for `S` affine and `c` a ring map `Γ(S, 𝒪_S) → A_0`, the composite of
  `φ` with `X → Spec(A_0) → S` is the morphism `Y → S` that `c` followed by `degreeZeroHom`
  determines through the affine adjunction of [Stacks, Tag 01I1].
* `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.comp_eq_of_appTop_eq`: the same read
  against a morphism `q : Y ⟶ S` presented by its effect on global sections.

## Implementation notes

`Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections` does not require `ψ(1) = 1`, but
a triple's `ψ` is a homomorphism of graded rings, so the unit axiom is carried as the explicit
hypothesis `hone`: every element of `A_{0 · d}` whose underlying element of `A` is `1` is carried
to the unit section. Without it the degree-zero component is a possibly non-unital ring map.

The degree-zero piece of the Veronese regrading is `A_{0 · d}`, not `A_0`; the two exponents are
equal but not definitionally so, and `zeroVeronese` is the resulting transport. It is defined by
rewriting the membership proof rather than through an `eqToHom`, so that it commutes with the
ring operations by `rfl`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open HomogeneousLocalization

open Stacks.AlgebraicGeometry.ProjChartFromRatios

open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.SectionProduct (globalSection)
open Stacks.SectionRingProjMorphism.ToSpecZero (resTop_top unitSec nvOpen_unitSec mul_unitSec)
open Stacks.TensorPowerTrivialize (resTop trivEquiv)
open Stacks.TensorPowers (natTensorPow)

universe u w

namespace Stacks.AlgebraicGeometry.ProjTripleStructureMorphism

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y L]

/-! ### The unit section of the zeroth tensor power -/

/-! ### The degree-zero part of a triple -/

/-! ### The structure morphism of `Proj A` on a standard open -/

section ToSpecZero

variable {m : ℕ} {g : A}

/-- **A degree-zero element, read in `A_{(g)}`, is the fraction `z / g^0`.** -/
theorem fromZeroRingHom_eq_awayMk (hg : g ∈ 𝒜 m) (z : 𝒜 0) (hz : (z : A) ∈ 𝒜 (0 • m)) :
    fromZeroRingHom 𝒜 (Submonoid.powers g) z = Away.mk 𝒜 hg 0 (z : A) hz := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk]
  exact congrArg (Localization.mk (z : A)) (Subtype.ext (pow_zero g).symm)

end ToSpecZero

/-! ### Sections over an open and over its restriction -/

section ToSpecZeroSections

variable {m : ℕ} {g : A}

end ToSpecZeroSections

/-! ### The compatibility -/

section Compatibility

end Compatibility

end Stacks.AlgebraicGeometry.ProjTripleStructureMorphism

end
