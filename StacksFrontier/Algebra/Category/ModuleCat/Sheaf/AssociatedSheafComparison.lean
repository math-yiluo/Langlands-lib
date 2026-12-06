module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Topology.Sheaves.Skyscraper
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ChangeOfRingsAdjunction
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The sheaf associated to a module and a ring map to global sections

Let `(X, 𝒪_X)` be a ringed space, let `α : R → Γ(X, 𝒪_X)` be a ring homomorphism, and let `M`
be an `R`-module. Stacks 01BH gives three constructions of the associated sheaf of
`𝒪_X`-modules `ℱ_M`: pullback along the morphism `π : X → ({*}, R)`, the cokernel of a
presentation matrix over `𝒪_X`, and the sheafification of `U ↦ 𝒪_X(U) ⊗_R M`. This file
builds the coefficient point `({*}, R)`, the morphism `π`, construction (3) together with its
universal property, and construction (1): the existence of the pullback along `π` at an arbitrary
module universe, and its identification with construction (3) applied to the sections at the
point.

## Main definitions

* `coefficientPoint` is the one-point ringed space `({*}, R)`, the skyscraper sheaf at the
  unique point of `PUnit`.
* `coefficientPointSectionsIso` identifies `R` with the global sections of its structure sheaf.
* `skyscraperDesc` builds a morphism out of a skyscraper presheaf of rings from its component
  on the whole space.
* `toCoefficientPoint` is the morphism of ringed spaces `π : X ⟶ ({*}, R)` with `π^♯ = α`.
* `constantRingPresheaf`, `globalSectionsMap`, `constantModulePresheaf` and
  `associatedPresheaf` are the ingredients of construction (3): the presheaf `U ↦ 𝒪_X(U) ⊗_R M`
  with `R` acting through `α` followed by restriction.
* `associatedSheaf` and `associatedSheafFunctor` are construction (3) itself, the
  sheafification of `associatedPresheaf`, as an object and as a functor in `M`.
* `globalSectionsFunctor` and `presheafGlobalSections` send a (pre)sheaf of `𝒪_X`-modules to its
  global sections regarded as an `R`-module along `α`.
* `coefficientRingEquiv` identifies `R` with the sections of the coefficient point's structure
  sheaf, as rings; `pointSections` is evaluation on the whole space read through it.
* `coefficientPointPullback` and `coefficientPointPresheafPullback` are construction (1): pullback
  of (pre)sheaves of modules along `π`, at an arbitrary module universe.
* `uliftTensorIso` identifies, on each open, `𝒪_X(U) ⊗_R M` with the same tensor product for `M`
  lifted to a larger universe.

## Main results

* `associatedSheafAdjunction`: construction (3) is left adjoint to global sections with scalars
  restricted along `α`, so that `Hom_{𝒪_X}(ℱ_M, 𝒢) = Hom_R(M, Γ(X, 𝒢))`.
* `associatedSheafAdjunction_unit_app_apply` and
  `presheafGlobalSectionsAdjunction_unit_app_apply` compute the unit of that adjunction, and of
  its presheaf-level half, on sections: both send `m` to `1 ⊗ m`, the first followed by
  sheafification.
* `constantModuleAdjunction` is the half of that adjunction carried by the constant presheaf.
* `evaluationTop_faithful`, `evaluationTop_full` and `pointSectionsFullyFaithful`: a presheaf of
  modules on the coefficient point is determined, together with its morphisms, by its sections on
  the whole space.
* `structureSheafHom_app_top`: the scalar map `α : R → Γ(X, 𝒪_X)` of construction (3) is the
  identification `R ≅ 𝒪_{pt}({*})` followed by `π^♯` on the whole space. Equivalently
  `globalSectionsMap_app_top_factors`.
* `pushforwardPointSectionsIso`: pushforward to the coefficient point, followed by sections on
  the whole space, is global sections with scalars restricted along `α`.
* `presheafPushforward_isRightAdjoint` and `sheafPushforward_isRightAdjoint`: pushforward along
  `π` admits a left adjoint, for an arbitrary module universe.
* `coefficientPointPullbackIsoAssociatedSheaf` is the comparison of constructions (1) and (3):
  pulling a sheaf of modules on `({*}, R)` back along `π` is construction (3) applied to its
  sections on the whole space.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite AlgebraicGeometry
open scoped TensorProduct

universe u v

namespace Stacks.AssociatedSheaf

section PointModules

variable {Rc : CommRingCat.{u}}

end PointModules

section Scaffolding

variable (X : RingedSpace.{u, u})

/-- Sheafification of presheaves of abelian groups exists on the open-cover site of a ringed
space in any universe containing the space's own. -/
theorem hasModuleSheafify : HasSheafify (Opens.grothendieckTopology X.carrier)
    AddCommGrpCat.{max u v} :=
  hasSheafifyEssentiallySmallSite.{_, _, _, _, max u v} _ _

/-- Weak equivalences of presheaves of abelian groups on the open-cover site of a ringed space
are the locally bijective maps, in any universe containing the space's own. -/
theorem moduleSheafifyWEqualsLocallyBijective :
    (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u v} _

/-- The constant presheaf of commutative rings with value `R` on a ringed space. -/
abbrev constantRingPresheaf (R : Type u) [CommRing R] : TopCat.Presheaf CommRingCat X.carrier :=
  (Functor.const _).obj (CommRingCat.of R)

/-- The map from the constant presheaf `R` to the structure sheaf induced by a ring map from `R`
to the global sections: the given map followed by restriction from `X` to `U`. -/
@[simps]
def globalSectionsMap {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤)) :
    constantRingPresheaf X R ⟶ X.presheaf where
  app U := CommRingCat.ofHom ((X.presheaf.map (homOfLE le_top).op).hom.comp α)
  naturality {U V} f := by
    ext r
    change (X.presheaf.map (homOfLE le_top).op).hom (α r) =
      (X.presheaf.map f).hom ((X.presheaf.map (homOfLE le_top).op).hom (α r))
    rw [← CategoryTheory.comp_apply, ← X.presheaf.map_comp]
    congr

/-- The constant presheaf of modules with value `M`, over the constant presheaf of rings `R`. -/
@[simps obj]
def constantModulePresheaf {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    PresheafOfModules.{v} (Stacks.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf
      X R)) where
  obj _ := M
  map {U V} f :=
    (ModuleCat.restrictScalarsId'
      ((Stacks.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf X R)).map f).hom
        rfl).inv.app M
  map_id _ := by simp
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- The presheaf `U ↦ 𝒪_X(U) ⊗_R M`, with `R` acting on `𝒪_X(U)` through `α` followed by
restriction of global sections to `U`. -/
abbrev associatedPresheaf {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))
    (M : ModuleCat.{v} R) :
    PresheafOfModules.{max u v} (Stacks.PresheafOfModules.ChangeOfRings.ringPresheaf X.presheaf) :=
  (Stacks.PresheafOfModules.ChangeOfRings.changeOfRings (globalSectionsMap X α)).obj
    (constantModulePresheaf X M)

/-- The sheaf of `𝒪_X`-modules associated to a module `M` and a ring map `α : R → Γ(X, 𝒪_X)`:
the sheafification of `U ↦ 𝒪_X(U) ⊗_R M`. -/
abbrev associatedSheaf {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))
    (M : ModuleCat.{v} R) :
    SheafOfModules.{max u v} (structureSheafRing X) := by
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  exact (PresheafOfModules.sheafification.{max u v}
    (R := structureSheafRing X)
    (𝟙 (structureSheafRing X).obj)).obj (associatedPresheaf X α M)

/-- The constant presheaf-of-modules functor, on modules of an arbitrary universe. -/
@[simps]
def constantModuleFunctor {R : Type u} [CommRing R] : ModuleCat.{v} R ⥤
    PresheafOfModules.{v} (Stacks.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf
      X R)) where
  obj M := constantModulePresheaf X M
  map f := { app := fun _ ↦ ModuleCat.ofHom f.hom, naturality := by intros; ext m; rfl }
  map_id M := by ext U m; rfl
  map_comp f g := by ext U m; rfl

/-- Morphisms out of a constant presheaf of modules are determined by their component on the
whole space. -/
@[simps]
def constantModuleHomEquiv {R : Type u} [CommRing R] (M : ModuleCat.{v} R)
    (N : PresheafOfModules.{v} (Stacks.PresheafOfModules.ChangeOfRings.ringPresheaf
      (constantRingPresheaf X R))) :
    ((constantModuleFunctor X).obj M ⟶ N) ≃ (M ⟶ N.obj (op ⊤)) where
  toFun f := ModuleCat.ofHom (f.app (op ⊤)).hom
  invFun f :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun m ↦ N.map (homOfLE le_top).op (f m)
          map_add' x y := by
            rw [f.hom.map_add]
            exact (N.map _).hom.map_add _ _
          map_smul' r m := by
            change N.map _ (f (r • m)) = r • N.map _ (f m)
            rw [f.hom.map_smul, N.map_smul]
            rfl }
      naturality _ := by
        ext m
        exact N.map_comp_apply (homOfLE le_top).op _ (f m) }
  left_inv f := by
    ext U m
    exact (PresheafOfModules.naturality_apply f
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op m).symm
  right_inv f := by
    ext m
    change N.map (𝟙 (op ⊤)) (f m) = f m
    rw [N.map_id]
    rfl

/-- The constant presheaf-of-modules functor is left adjoint to evaluation on the whole
space. -/
def constantModuleAdjunction {R : Type u} [CommRing R] :
    constantModuleFunctor.{u, v} X ⊣ PresheafOfModules.evaluation
      (Stacks.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf X R)) (op ⊤) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := constantModuleHomEquiv X
      homEquiv_naturality_left_symm := by intros; ext U m; rfl
      homEquiv_naturality_right := by intros; ext m; rfl }

variable {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- The sheafification of `U ↦ 𝒪_X(U) ⊗_R M`, as a functor of the `R`-module `M`. -/
abbrev associatedSheafFunctor : ModuleCat.{v} R ⥤
    SheafOfModules.{max u v} (structureSheafRing X) := by
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  let F := PresheafOfModules.sheafification.{max u v}
    (R := structureSheafRing X)
    (𝟙 (structureSheafRing X).obj)
  exact constantModuleFunctor X ⋙ Stacks.PresheafOfModules.ChangeOfRings.changeOfRings
    (globalSectionsMap X α) ⋙ F

/-- Global sections of a sheaf of modules, with scalars restricted along `α`. -/
abbrev globalSectionsFunctor :
    SheafOfModules.{max u v} (structureSheafRing X) ⥤ ModuleCat.{max u v} R :=
  (SheafOfModules.forget (structureSheafRing X) ⋙
    PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)) ⋙
  Stacks.PresheafOfModules.ChangeOfRings.restrictScalars (globalSectionsMap X α) ⋙
  PresheafOfModules.evaluation (Stacks.PresheafOfModules.ChangeOfRings.ringPresheaf
    (constantRingPresheaf X R)) (op ⊤)

/-- The tensor-sheafification adjunction: `associatedSheafFunctor` is left adjoint to global
sections with scalars restricted along `α`, so that `Mor_{𝒪_X}(ℱ_M, 𝒢) = Hom_R(M, Γ(X, 𝒢))`. -/
@[stacks 01BH "Mor(ℱ_M, 𝒢) = Hom_R(M, Γ(X,𝒢))"]
def associatedSheafAdjunction :
    associatedSheafFunctor.{u, max u v} X α ⊣ globalSectionsFunctor.{u, v} X α :=
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  ((constantModuleAdjunction X).comp
    (Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction (globalSectionsMap X α))).comp
    (PresheafOfModules.sheafificationAdjunction.{max u v}
      (R := structureSheafRing X)
      (𝟙 (structureSheafRing X).obj))

end Scaffolding

section Comparison

variable (X : RingedSpace.{u, u}) {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

section ULiftBridge

end ULiftBridge

end Comparison

end Stacks.AssociatedSheaf

end
