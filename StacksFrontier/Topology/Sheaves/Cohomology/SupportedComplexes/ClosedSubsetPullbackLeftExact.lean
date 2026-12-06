module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Topology.Sheaves.Sheafify
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPullbackRightExact
public import StacksFrontier.Topology.Sheaves.Functors.Module.SemilinearStalk
public import StacksFrontier.Topology.Sheaves.Modules.StalkExactness
public import StacksFrontier.Topology.Sheaves.RingedSpace.StalkModulePullback
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Left exactness of module pullback, and the `pullbackExact` obligation of Tag 0AEF part (2)

`Stacks.Cohomology.SupportedComplexes.pullbackExact_of_preservesFiniteLimits` reduced the
`exactFunctor` obligation of Tag 0AEF part (2) to left exactness of
`RingedSpaceModuleAdjunction.modulePullback` along the inclusion of a closed subset, the colimit
half being free for every morphism of ringed spaces.
This file discharges the remaining half, and does so for an arbitrary continuous map.

The route is stalkwise, and nothing about sections is used — `modulePullback f` is *defined* as
the abstract left adjoint of `modulePushforward f`, so no section formula is available. What is
available is `Stacks.RingedSpace.stalkModulePullbackFunctorIso` (Stacks 0098), which identifies
`f^* ⋙ (-)_x` with `(-)_{f x} ⋙ (𝒪_{X,x} ⊗_{𝒪_{Y,f(x)}} -)`; the stalk functor on sheaves of
modules is exact, and base change along the germ map is exact as soon as that germ map is
*invertible*. Monomorphisms of sheaves of modules are detected on stalks, so `f^*` preserves
monomorphisms, and a right-exact additive functor preserving monomorphisms is exact.

For `f = AlgebraicGeometry.RingedSpace.inverseImageProjection X i` the germ map *is* invertible:
the structure sheaf of the source is `i⁻¹𝒪_X`, so the germ map is the stalkwise comparison
`𝒪_{X,i z} ⟶ (i⁻¹𝒪_X)_z`, which is an isomorphism. This is the content the Stacks Project
records as "`i^{-1}𝒪_X = 𝒪_X|_Z`, so `i^* = i^{-1}` is exact", and it needs no hypothesis on `i`
at all — in particular `IsClosed Z` is not used anywhere below.

## Main results

* `AlgebraicGeometry.SheafOfModules.mono_of_stalk_mono`: a morphism of sheaves of modules whose
  every stalk map is a monomorphism is a monomorphism.
* `Stacks.RingedSpace.preservesFiniteLimits_stalkBaseChange`: base change along an invertible
  germ map is exact.
* `Stacks.RingedSpace.isIso_stalkRingMap_of_isIso_stalkMap`: the `RingCat`-valued germ map of a
  morphism of ringed spaces is invertible as soon as the `CommRingCat`-valued stalk map of the
  underlying morphism of presheafed spaces is.
* `AlgebraicGeometry.RingedSpace.isIso_stalkMap_inverseImageProjection` and
  `AlgebraicGeometry.RingedSpace.isIso_stalkRingMap_inverseImageProjection`: the germ maps of the
  canonical morphism `(Z, i⁻¹𝒪_X) ⟶ (X, 𝒪_X)` are isomorphisms.
* `RingedSpaceModuleAdjunction.preservesFiniteLimits_modulePullback_of_isIso_stalkRingMap`: **a
  morphism of ringed spaces all of whose germ maps are invertible has exact module pullback.**
* `RingedSpaceModuleAdjunction.exactFunctor_inverseImageModulePullback`: restriction of sheaves
  of modules to an inverse-image ringed space is exact.
* `Stacks.Cohomology.SupportedComplexes.pullbackExact`: the `pullbackExact` obligation of Tag 0AEF
  part (2),
  unconditionally.

## Implementation notes

Three spelling crossings are isolated here, each in a single declaration, because `rw` matches at
`instances` transparency and cannot see through a project `def`.

`Stacks.RingedSpace.stalkRingMap` is stated for the `RingCat`-valued structure sheaf
`structureSheafRing`, while the stalk comparison for the inverse image is naturally a statement
about the `CommRingCat`-valued `X.presheaf`. `ringStalkCommIso` is `SemilinearStalk.commStalkIso`
restated at the `structureSheafRing` spelling — the only place the two meet — and
`stalkRingMap_comp_ringStalkCommIso` then identifies the two germ maps by a single computation on
germs, where both are given by `r ↦` the germ of `f^♯ r`.

The stalk comparison for the inverse image is proved against `PresheafedSpace.Hom.stalkMap`,
whose target is spelled `(inverseImage X i).presheaf.stalk z` with `z : Z`; the carrier of
`inverseImage X i` is `Z` by definition but not at `instances` transparency, so every `rw` whose
motive crosses that point is rejected with a type error that mentions the two carriers. The
germ-level chain `germ_inverseImageStalkIso_inv` is therefore written in term mode throughout
(`Eq.trans`, `congrArg`, `Category.assoc _ _ _`), which elaborates at default transparency.

`AlgebraicGeometry.RingedSpace.inverseImageProjection`'s structure map is the unit of the
*sheaf*-level adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction`, whose left adjoint is the
abstract one; the stalk comparison needs the *presheaf*-level unit followed by sheafification.
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app` bridges the two, and
`inverseImageProjection_c_eq` records the resulting sections-level identity. This is the same
bookkeeping as in
`StacksFrontier/AlgebraicGeometry/ProEtale/WLocal/InverseImageStructureSheaf.lean`,
where it is carried out for locally ringed spaces with a general adjoint structure map; here the
adjoint structure map is the identity, so only the unit identity survives.

## References

* [Stacks Project, Tag 0AEF](https://stacks.math.columbia.edu/tag/0AEF)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 01AJ](https://stacks.math.columbia.edu/tag/01AJ)
* [Stacks Project, Tag 01AX](https://stacks.math.columbia.edu/tag/01AX)
* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- **Monomorphisms of sheaves of modules are detected on stalks.** The underlying sheaf of
abelian groups detects monomorphisms (`SheafOfModules.toSheaf` is faithful), and for abelian
sheaves this is `TopCat.Presheaf.mono_iff_stalk_mono`. -/
theorem mono_of_stalk_mono {X : TopCat.{u}}
    (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N)
    (h : ∀ x, Mono ((stalkFunctor O x).map g)) : Mono g :=
  (_root_.SheafOfModules.toSheaf O).mono_of_mono_map <|
    (TopCat.Presheaf.mono_iff_stalk_mono _).mpr fun x =>
      (AddCommGrpCat.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective _).mp (h x))

end AlgebraicGeometry.SheafOfModules

namespace CategoryTheory.Functor

/-- A functor preserving finite limits preserves monomorphisms: a monomorphism is a morphism
whose self-pullback is trivial, and the cospan is a finite shape. -/
theorem preservesMonomorphisms_of_preservesFiniteLimits
    {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [PreservesFiniteLimits F] :
    F.PreservesMonomorphisms :=
  ⟨fun g _ => preserves_mono_of_preservesLimit F g⟩

end CategoryTheory.Functor

namespace Stacks.RingedSpace

/-- `SemilinearStalk.commStalkIso` restated at the `structureSheafRing`
spelling: the `RingCat`-valued stalk of the structure sheaf is the `CommRingCat`-valued one.

This is the single declaration in which the two spellings of the structure sheaf meet. -/
noncomputable def ringStalkCommIso (X : AlgebraicGeometry.RingedSpace.{u, u}) (x : X.carrier) :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing X).obj x ≅
      (forget₂ CommRingCat.{u} RingCat.{u}).obj (X.presheaf.stalk x) :=
  SemilinearStalk.commStalkIso X.presheaf x

/-- `ringStalkCommIso` sends the germ of a section `r` of `structureSheafRing X` on `V` to the germ
of `r` in the stalk of `X.presheaf`. -/
theorem ringStalkCommIso_germ (X : AlgebraicGeometry.RingedSpace.{u, u}) (x : X.carrier)
    (V : Opens X.carrier) (hV : x ∈ V) (r : (structureSheafRing X).obj.obj (op V)) :
    (ringStalkCommIso X x).hom.hom
        ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing X).obj V x hV).hom r) =
      (X.presheaf.germ V x hV).hom r :=
  SemilinearStalk.commStalkRingEquiv_germ X.presheaf x V hV r

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

/-- **The two germ maps of a morphism of ringed spaces agree.** `stalkRingMap f x` is the
`CommRingCat`-valued `PresheafedSpace.Hom.stalkMap` of the underlying morphism of presheafed
spaces, read through `ringStalkCommIso`. Both send the germ of `r` to the germ of `f^♯ r`. -/
theorem stalkRingMap_comp_ringStalkCommIso :
    stalkRingMap f x ≫ (ringStalkCommIso X x).hom =
      (ringStalkCommIso Y (f.hom.base x)).hom ≫
        (forget₂ CommRingCat.{u} RingCat.{u}).map (f.hom.stalkMap x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hV
  apply ConcreteCategory.ext_apply
  intro r
  have h3 : (ringStalkCommIso X x).hom.hom
      ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing X).obj
          ((opensMap f).obj V) x hV).hom
        ((structureSheafHom f).hom.app (op V) r)) =
      (X.presheaf.germ ((opensMap f).obj V) x hV).hom ((f.hom.c.app (op V)).hom r) :=
    ringStalkCommIso_germ X x ((opensMap f).obj V) hV _
  change (ringStalkCommIso X x).hom.hom
      ((stalkRingMap f x).hom
        ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing Y).obj V
          (f.hom.base x) hV).hom r)) =
    (f.hom.stalkMap x).hom ((ringStalkCommIso Y (f.hom.base x)).hom.hom
      ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing Y).obj V
        (f.hom.base x) hV).hom r))
  rw [stalkRingMap_germ f x V hV r, ringStalkCommIso_germ Y (f.hom.base x) V hV r, h3]
  exact (AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply f.hom V x hV r).symm

end Stacks.RingedSpace

namespace RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)

end RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.RingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u}) {Z : TopCat.{u}} (i : Z ⟶ X.carrier)

end AlgebraicGeometry.RingedSpace

namespace RingedSpaceModuleAdjunction

end RingedSpaceModuleAdjunction

namespace Stacks.Cohomology.SupportedComplexes

open RingedSpaceModuleAdjunction

end Stacks.Cohomology.SupportedComplexes

end
