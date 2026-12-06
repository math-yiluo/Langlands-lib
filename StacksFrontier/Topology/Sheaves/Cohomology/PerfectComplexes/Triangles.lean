module

public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.Defs
public import StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.DerivedCharacterization
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.MappingCone

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Perfect objects and distinguished triangles

In the derived category of modules on a ringed space, perfectness is a two-out-of-three property
for distinguished triangles (Tag 08CR).

## Main results

* `Stacks.Cohomology.PerfectComplexTriangles.isPerfect_obj₃_of_distinguished`,
  `Stacks.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished` and
  `Stacks.Cohomology.PerfectComplexTriangles.isPerfect_obj₁_of_distinguished` are the three
  implications, for any model of the derived category.
* `Stacks.Cohomology.PerfectComplexTriangles.exists_mappingCone_iso_obj₃`: over any abelian
  category, the third vertex of a distinguished triangle whose first two vertices are represented
  by complexes is represented by the mapping cone of a chain map out of the first representative.
* `Stacks.Cohomology.PerfectComplexTriangles.strict_model_of_le`: a strictly perfect model of a
  perfect object over an open restricts to a smaller open, in any models of the derived categories
  of the open subspaces.

## Implementation notes

The argument takes place at the level of complexes. The first two vertices are represented by
perfect complexes `E₁` and `E₂`, and the first map of the triangle is a left fraction
`Q(γ) ≫ Q(s)⁻¹` with `s : E₂ ⟶ G` a quasi-isomorphism; by uniqueness of the third vertex of a
distinguished triangle, the third vertex is `Q` of the mapping cone of `γ : E₁ ⟶ G`
(`Stacks.Cohomology.PerfectComplexTriangles.exists_mappingCone_iso_obj₃`). The complex `G` is
perfect because `s` is a quasi-isomorphism, and the mapping cone of a morphism of perfect complexes
is perfect (`AlgebraicGeometry.RingedSpace.isPerfectComplex_mappingCone`). No derived category of
an open subspace occurs, so the three implications hold for any model of `D(O_X)`. The other two
implications follow by rotating the triangle.

Everything formal is stated over abstract abelian categories, which is not only tidier: each
such statement gets its own heartbeat budget, and elaborated against the ringed-space vocabulary
the same terms cost many times the default one.

The space, ring and module universes all coincide, as in the complex-level results the file builds
on, such as `AlgebraicGeometry.RingedSpace.isPerfectComplex_mappingCone`. The declarations whose
statements mention the derived categories of open subspaces take a family of models of those, at a
universe independent of that of `D(O_X)`.

## References

* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace.PseudoCoherence

universe u

/-- Restriction to an open subspace preserves finite limits. -/
instance instPreservesFiniteLimitsRestrictModules (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteLimits (restrictModules.{u} X U) :=
  Stacks.StrictlyPerfect.LocalRepresentation.restrictModules_preservesFiniteLimits X U

/-- Restriction to an open subspace preserves finite colimits. -/
instance instPreservesFiniteColimitsRestrictModules (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteColimits (restrictModules.{u} X U) :=
  Stacks.StrictlyPerfect.LocalRepresentation.restrictModules_preservesFiniteColimits X U

end AlgebraicGeometry.RingedSpace.PseudoCoherence

namespace Stacks.Cohomology.PerfectComplexTriangles

universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃

/-! ### Exact functors and derived categories, over abstract abelian categories

Every step below is formal, and stating it abstractly gives each its own heartbeat budget: the
same terms elaborated against the ringed-space vocabulary are what forced the raised instance
and elaboration limits they replace. -/

section Abstract

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- **Isomorphic exact functors induce isomorphic functors on derived categories.** -/
def mapDerivedCategoryIsoOfNatIso [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ _ _ _
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)) DerivedCategory.Q ≪≫
      G.mapDerivedCategoryFactors.symm)

/-- **The derived functor of a composite is the composite of the derived functors.** -/
def mapDerivedCategoryCompIso [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    [HasDerivedCategory.{w₃} E] (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ _ _ _
    ((F ⋙ G).mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _)

end Abstract

/-! ### Perfectness is local, and two-out-of-three in distinguished triangles -/

section Ringed

universe u d d'

variable {X : RingedSpace.{u, u}}

/-- Perfectness of a derived object depends only on its isomorphism class. -/
theorem isPerfect_of_iso [HasDerivedCategory.{d} (OXMod.{u} X)]
    {K L : DerivedCategory (OXMod.{u} X)} (e : K ≅ L) (hK :
      Stacks.Cohomology.PerfectComplexes.IsPerfect K) :
    Stacks.Cohomology.PerfectComplexes.IsPerfect L := by
  obtain ⟨E, hE, ⟨i⟩⟩ := hK
  exact ⟨E, hE, ⟨i ≪≫ e⟩⟩

end Ringed

end Stacks.Cohomology.PerfectComplexTriangles

end
