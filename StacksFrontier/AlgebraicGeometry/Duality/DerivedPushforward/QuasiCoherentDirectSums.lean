module

public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationLevelHomology
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.DerivedAcyclic.Pushforward
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.BoundedDirectSums
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.DirectSums
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointBoundedBelow
public import StacksFrontier.AlgebraicGeometry.TotalDirectImage.QuasiCoherentDirectImage
public import StacksFrontier.Homology.PseudoCoherent.Locality
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# `Rf_*` commutes with arbitrary direct sums on `D_QCoh`

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes. The derived direct
image `Rf_* : D_QCoh(𝒪_X) ⟶ D_QCoh(𝒪_S)` commutes with direct sums indexed by an arbitrary type
of the scheme universe. This is [Stacks, Tag 08DZ].

## Main results

* `Stacks.Duality.DerivedPushforward.isIso_sigmaComparison_of_isQuasicoherent`: the comparison
  morphism `⨁ᵢ Rf_*(Eᵢ) ⟶ Rf_*(⨁ᵢ Eᵢ)` is invertible for a family of objects of `D(𝒪_X)` with
  quasi-coherent cohomology.
* `preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward` and
  `preservesColimitsOfShape_discrete_qcqsQuasiCoherentDerivedPushforward`, both in the namespace
  `Stacks.Duality.DerivedPushforward`: **[Stacks, Tag 08DZ]** — the restricted functor
  `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_S)` preserves direct sums indexed by an arbitrary type of the
  scheme universe, first with the quasi-coherence of the cohomology of `Rf_*E` as a hypothesis
  and then with it discharged by [Stacks, Tag 08D5] part (1).

## Implementation notes

The argument is the one in the source, with the spectral sequences of [Stacks, Tag 015J]
replaced by the truncation triangles of the canonical t-structure. Invertibility is tested on
each cohomology sheaf and is local on `S`, so one fixes a degree `q` and an affine open
`V ⊆ S`; after pulling back to `V` the target is quasi-compact, so [Stacks, Tag 08D5] part (2)
bounds the cohomological dimension of `Rf_*` followed by that pullback by some `N`. Writing `G`
for that composite, the family is cut twice:

* below, by the triangle `τ_{≤ q - N}E ⟶ E ⟶ τ_{> q - N}E`, whose first vertex `G` carries into
  degrees `≤ q - 1`, so that `H^q` sees no difference between the second and third vertices;
* above, by the triangle `τ_{≤ q}E' ⟶ E' ⟶ τ_{> q}E'` applied to the result, whose third vertex
  `G` carries into degrees `≥ q + 1` because `Rf_*` moves cohomology to the right, so that `H^q`
  sees no difference between the first and second vertices.

What is left is a family lying in degrees `[q - N + 1, q]`, which is
`Stacks.Duality.DerivedPushforward.isIso_sigmaComparison_of_isGE_isLE`.

Each cut is run on the comparison morphism of triangles
`CategoryTheory.Pretriangulated.coproductMapTriangleHom`, whose three components are the
direct-sum comparison morphisms at the three families of vertices and whose source and target are
both distinguished; `Stacks.Duality.DerivedPushforward.isIso_homologyMap_hom₂_of_isIso_hom₃` and
its companion then move invertibility between components along the long exact sequences.

**The model.** Everything in this file is at `HasDerivedCategory.standard`, because
`AlgebraicGeometry.isLE_rightDerived_pullback_obj` — the form of [Stacks, Tag 08D5] part (2) used
here, over a quasi-compact open of the target — is stated there, part (2) having been *proved*
only at `standard`: its whole chain of Čech and basis inputs is stated there. The dévissage of
`StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/BoundedDirectSums.lean`, by contrast,
is model-independent, and is used here at the standard model.

The statements below therefore do *not* discharge the direct-sum hypotheses carried by
`Stacks.Duality.DerivedPushforward.isLeftAdjoint_quasiCoherentDerivedPushforward_of_generator`
and `Stacks.Duality.isLeftAdjoint_affineQuasiCoherentDerivedPushforward`: those are stated at the
locally small model, where `D_QCoh` has the direct sums that Brown representability asks for,
and the statements below are about `Stacks.Duality.quasiCoherentDerivedCategory` at `standard`
instead. That gap *is* closed, but elsewhere: part (2) is transported off `standard` in
`StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBoundAnyModel.lean` and its
restricted form in
`StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBoundRestrict.lean`, and
`StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.QuasiCoherentDirectSumsLocallySmall`
then re-runs the argument of this file at the locally small model. Only the three declarations of
the `Pullback` section and the `Local`, `Open` and `Qcoh` sections are restated there; the
triangle-cutting lemmas of this file are stated for an arbitrary `[HasDerivedCategory]` and are
reused as they stand.

## References

* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 015J](https://stacks.math.columbia.edu/tag/015J)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace

universe u v₁ u₁ v₂ u₂

namespace Stacks.Duality.DerivedPushforward

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  Stacks.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

attribute [local instance] AlgebraicGeometry.pullback_preservesFiniteLimits_of_isOpenImmersion

/-! ### Moving invertibility between the components of a morphism of triangles -/

section TriangleHom

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory A]

/-- **Invertibility on the second component of a morphism of distinguished triangles**, given it
on the third, when the first vertices are cohomologically silent in degrees `q` and `q + 1`: in
the long exact sequences the second morphism of each triangle is then invertible on `H^q`, and
the square of the morphism of triangles transports invertibility. -/
theorem isIso_homologyMap_hom₂_of_isIso_hom₃
    {T T' : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _)
    (φ : T ⟶ T') (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor A q).obj T.obj₁))
    (hz' : IsZero ((DerivedCategory.homologyFunctor A (q + 1)).obj T.obj₁))
    (hw : IsZero ((DerivedCategory.homologyFunctor A q).obj T'.obj₁))
    (hw' : IsZero ((DerivedCategory.homologyFunctor A (q + 1)).obj T'.obj₁))
    (h : IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₃)) :
    IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₂) := by
  have e₁ : IsIso ((DerivedCategory.homologyFunctor A q).map T.mor₂) :=
    Stacks.TruncationLevel.isIso_homologyMap_mor₂ T hT q hz hz'
  have e₂ : IsIso ((DerivedCategory.homologyFunctor A q).map T'.mor₂) :=
    Stacks.TruncationLevel.isIso_homologyMap_mor₂ T' hT' q hw hw'
  have hsq : (DerivedCategory.homologyFunctor A q).map T.mor₂ ≫
      (DerivedCategory.homologyFunctor A q).map φ.hom₃
      = (DerivedCategory.homologyFunctor A q).map φ.hom₂ ≫
        (DerivedCategory.homologyFunctor A q).map T'.mor₂ := by
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂]
  have hl : IsIso ((DerivedCategory.homologyFunctor A q).map T.mor₂ ≫
      (DerivedCategory.homologyFunctor A q).map φ.hom₃) := by
    have := h
    infer_instance
  rw [hsq] at hl
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.homologyFunctor A q).map T'.mor₂)

/-- **Invertibility on the second component of a morphism of distinguished triangles**, given it
on the first, when the third vertices are cohomologically silent in degrees `q` and `q - 1`. -/
theorem isIso_homologyMap_hom₂_of_isIso_hom₁
    {T T' : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _)
    (φ : T ⟶ T') (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor A q).obj T.obj₃))
    (hz' : IsZero ((DerivedCategory.homologyFunctor A (q - 1)).obj T.obj₃))
    (hw : IsZero ((DerivedCategory.homologyFunctor A q).obj T'.obj₃))
    (hw' : IsZero ((DerivedCategory.homologyFunctor A (q - 1)).obj T'.obj₃))
    (h : IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₁)) :
    IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₂) := by
  have e₁ : IsIso ((DerivedCategory.homologyFunctor A q).map T.mor₁) :=
    Stacks.TruncationLevel.isIso_homologyMap_mor₁ T hT q hz hz'
  have e₂ : IsIso ((DerivedCategory.homologyFunctor A q).map T'.mor₁) :=
    Stacks.TruncationLevel.isIso_homologyMap_mor₁ T' hT' q hw hw'
  have hsq : (DerivedCategory.homologyFunctor A q).map T.mor₁ ≫
      (DerivedCategory.homologyFunctor A q).map φ.hom₂
      = (DerivedCategory.homologyFunctor A q).map φ.hom₁ ≫
        (DerivedCategory.homologyFunctor A q).map T'.mor₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁]
  have hr : IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₁ ≫
      (DerivedCategory.homologyFunctor A q).map T'.mor₁) := by
    have := h
    infer_instance
  rw [← hsq] at hr
  exact IsIso.of_isIso_comp_left ((DerivedCategory.homologyFunctor A q).map T.mor₁) _

end TriangleHom

/-! ### Pullback to an open of the target, on the derived category -/

section Pullback

variable {S V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

end Pullback

/-! ### Cutting a family of distinguished triangles in a fixed degree -/

section Cut

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory B]
  (Ψ : C ⥤ DerivedCategory B) [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
  {α : Type*} (T : α → Triangle C)
  [HasCoproduct fun k ↦ (T k).obj₁] [HasCoproduct fun k ↦ (T k).obj₂]
  [HasCoproduct fun k ↦ (T k).obj₃]
  [HasCoproduct fun k ↦ Ψ.obj ((T k).obj₁)] [HasCoproduct fun k ↦ Ψ.obj ((T k).obj₂)]
  [HasCoproduct fun k ↦ Ψ.obj ((T k).obj₃)]

/-- **Cutting away the first vertices.** For a family of distinguished triangles whose first
vertices `Ψ` carries to objects with no cohomology in degrees `q` and `q + 1`, both separately
and after taking the direct sum, invertibility in degree `q` of the direct-sum comparison
morphism at the third family of vertices gives it at the second. -/
theorem isIso_homologyMap_sigmaComparison_of_isIso_obj₃ (hT : ∀ k, T k ∈ distTriang C) (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor B q).obj (∐ fun k ↦ Ψ.obj ((T k).obj₁))))
    (hz' : IsZero ((DerivedCategory.homologyFunctor B (q + 1)).obj
      (∐ fun k ↦ Ψ.obj ((T k).obj₁))))
    (hw : IsZero ((DerivedCategory.homologyFunctor B q).obj (Ψ.obj (∐ fun k ↦ (T k).obj₁))))
    (hw' : IsZero ((DerivedCategory.homologyFunctor B (q + 1)).obj
      (Ψ.obj (∐ fun k ↦ (T k).obj₁))))
    (h : IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₃))) :
    IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₂)) :=
  isIso_homologyMap_hom₂_of_isIso_hom₃
    (coproductMapTriangle_mem_distTriang Ψ T hT)
    (Ψ.map_distinguished _ (stacks_coproductTriangle_distinguished T hT))
    (coproductMapTriangleHom Ψ T) q hz hz' hw hw' h

/-- **Cutting away the third vertices.** For a family of distinguished triangles whose third
vertices `Ψ` carries to objects with no cohomology in degrees `q` and `q - 1`, both separately
and after taking the direct sum, invertibility in degree `q` of the direct-sum comparison
morphism at the first family of vertices gives it at the second. -/
theorem isIso_homologyMap_sigmaComparison_of_isIso_obj₁ (hT : ∀ k, T k ∈ distTriang C) (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor B q).obj (∐ fun k ↦ Ψ.obj ((T k).obj₃))))
    (hz' : IsZero ((DerivedCategory.homologyFunctor B (q - 1)).obj
      (∐ fun k ↦ Ψ.obj ((T k).obj₃))))
    (hw : IsZero ((DerivedCategory.homologyFunctor B q).obj (Ψ.obj (∐ fun k ↦ (T k).obj₃))))
    (hw' : IsZero ((DerivedCategory.homologyFunctor B (q - 1)).obj
      (Ψ.obj (∐ fun k ↦ (T k).obj₃))))
    (h : IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₁))) :
    IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₂)) :=
  isIso_homologyMap_hom₂_of_isIso_hom₁
    (coproductMapTriangle_mem_distTriang Ψ T hT)
    (Ψ.map_distinguished _ (stacks_coproductTriangle_distinguished T hT))
    (coproductMapTriangleHom Ψ T) q hz hz' hw hw' h

end Cut

/-! ### The derived direct image followed by pullback to an open of the target -/

section Local

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

end Local

/-! ### Quasi-coherence of a direct sum -/

/-! ### The two cuts, and the statement over an affine open of the target -/

variable {X S : Scheme.{u}} (f : X ⟶ S) [AlgebraicGeometry.QuasiCompact f]
  [AlgebraicGeometry.QuasiSeparated f]

section Open
variable {V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

variable [CompactSpace V]

end Open

/-! ### [Stacks, Tag 08DZ] -/

section Qcoh

variable {X S : Scheme.{u}} (f : X ⟶ S) [AlgebraicGeometry.QuasiCompact f]
  [AlgebraicGeometry.QuasiSeparated f]

end Qcoh

end Stacks.Duality.DerivedPushforward

end
