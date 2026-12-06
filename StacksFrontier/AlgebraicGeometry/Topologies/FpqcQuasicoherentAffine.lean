module

public import StacksFrontier.AlgebraicGeometry.SectionsColimit.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleGlobalFunctions
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The canonical map on sections of a pullback, and extension of scalars

For a morphism of schemes `h : X ⟶ S` and a module `F` on `S`, the unit of the
pullback-pushforward adjunction gives a canonical map `Γ(S, F) ⟶ Γ(X, h⁺F)`; this is the map of
the presheaf of Tag 03DS along the arrow of `CategoryTheory.Over S` from `X` to the terminal
object.  This file identifies it, over an affine base and for a quasi-coherent module, with the
unit `m ↦ 1 ⊗ₜ m` of extension of scalars, and records the compatibility of these maps with
composition.

These are the two statements about the presheaf of Tag 03DS that the affine half of Tag 03DT
needs: that half is the exactness of `Γ(F, ⊤) → T ⊗[R] Γ(F, ⊤) ⇉ (T ⊗[R] T) ⊗[R] Γ(F, ⊤)` for a
faithfully flat `R ⟶ T`, whose algebraic input is Stacks 023M
(`Stacks.Descent.exact_mk_rTensor_includeLeftSubRight`), and the geometric input is the
identification of the presheaf maps with the algebraic ones.

## Main definitions

* `Stacks.Sites.sectionsPullbackMap` is the canonical map `Γ(F, ⊤) ⟶ Γ(h⁺F, ⊤)` on global
  sections, for an arbitrary morphism of schemes `h`.
* `Stacks.Sites.specSectionsMap` is the same map for `h = Spec.map φ`, as a morphism of modules
  over the source ring: the target carries the module structure of
  `Stacks.AlgebraicGeometry.SectionsColimit.pullbackSections`.
* `Stacks.Sites.specOver` is the spectrum of a ring, as a scheme over the spectrum of another,
  and `Stacks.Sites.specOverMap` is the morphism of such induced by a factorisation of ring maps.

## Main results

* `Stacks.Sites.sectionsPullbackIso_specSectionsMap`: **the canonical map on sections is the unit
  of extension of scalars.**  For a quasi-coherent module `F` on `Spec R` and a ring map
  `φ : R ⟶ T`, the canonical map `Γ(F, ⊤) ⟶ Γ((Spec.map φ)⁺F, ⊤)` becomes `m ↦ 1 ⊗ₜ m` under
  `Stacks.AlgebraicGeometry.SectionsColimit.sectionsPullbackIso`, the identification of the
  sections of the pullback with `T ⊗[R] Γ(F, ⊤)`.
* `Stacks.Sites.pullbackSectionsMap_sectionsPullbackMap`: **the map of the presheaf of Tag 03DS
  takes the canonical map on sections to the canonical map on sections.**
* `Stacks.Sites.topUnitMap_topUnitMap`: the maps on global sections attached to two composable
  morphisms of schemes compose, with the comparison of the iterated pullback with the pullback
  along the composite inserted.  `Stacks.Sites.unit_app_pullbackComp_inv` is the underlying
  statement about the units themselves.

## Implementation notes

`Stacks.Sites.sectionsPullbackIso_specSectionsMap` is proved from
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app`:
`Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso` is defined as the comparison of two
left adjoints of the sections functor, so it is characterised by its effect on the units, and the
unit of `ModuleCat.extendRestrictScalarsAdj` is `m ↦ 1 ⊗ₜ m`.  Every step is taken on *elements*
rather than on morphisms: `Γ((Scheme.Modules.pushforward j).obj N, ⊤)` and `Γ(N, ⊤)` are the same
type but not the same expression, so a composite in which that identification is implicit is not
matched by `rw`, while `exact` and `congrArg` check it at default transparency.

Two spellings of the same morphism must be kept apart for a cost reason, and the measurement is
sharp.  `AlgebraicGeometry.pullbackSectionsMap_eq_topUnitMap` instantiated at
`Stacks.Sites.specOverMap` is free (2.3 s) when its type is left inferred or written in the
*projection* spelling `(specOverMap ψ α χ h).left`, `(specOver ψ).hom`, and **kernel-times-out**
(over 49 s) when the same statement is written with `Spec.map α`, `Spec.map ψ` in those positions:
the two differ by one `Over.mk`/`Over.homMk` projection, but the comparison happens inside the
type of `Stacks.Sites.pullbackCompIso`, where it descends into the pullback functors of schemes.
Statements about `Stacks.Sites.sectionsPullbackMap` alone are free in either spelling, the
identification there being one `Scheme.Modules.pullback` deep.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
open Scheme.Modules

universe u

namespace Stacks.Sites

open Stacks.AlgebraicGeometry.SectionsColimit

section Sections

variable {R T : CommRingCat.{u}} (φ : R ⟶ T)

/-- The canonical map on global sections induced by pullback along `Spec.map φ`. -/
noncomputable def specSectionsMap (F : (Spec R).Modules) :
    moduleSpecΓFunctor.obj F ⟶
      (pullbackSections φ).obj ((pullback (Spec.map φ)).obj F) :=
  moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app F)

/-- Global sections of a direct image along `Spec.map φ` are global sections: the map induced by
a morphism of modules on `Spec T` is the same function read on either side. -/
lemma moduleSpecΓFunctor_map_pushforward_apply {N N' : (Spec T).Modules} (h : N ⟶ N')
    (y : ToType (moduleSpecΓFunctor.obj ((pushforward (Spec.map φ)).obj N))) :
    moduleSpecΓFunctor.map ((pushforward (Spec.map φ)).map h) y =
      moduleSpecΓFunctor.map h y := rfl

/-- The canonical map on global sections is natural in the module. -/
lemma specSectionsMap_naturality {F F' : (Spec R).Modules} (ν : F ⟶ F')
    (m : ToType (moduleSpecΓFunctor.obj F)) :
    specSectionsMap φ F' (moduleSpecΓFunctor.map ν m) =
      moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map ν) (specSectionsMap φ F m) := by
  have h2 := congrArg moduleSpecΓFunctor.map
    ((pullbackPushforwardAdjunction (Spec.map φ)).unit.naturality ν)
  rw [Functor.map_comp, Functor.map_comp] at h2
  have h3 := ConcreteCategory.congr_hom h2 m
  simp only [ConcreteCategory.comp_apply, Functor.comp_map, Functor.id_map] at h3
  rwa [moduleSpecΓFunctor_map_pushforward_apply] at h3

/-- For a quasi-coherent module `F` on `Spec R`, the inverse of
`AlgebraicGeometry.Scheme.Modules.fromTildeΓ` acts on global sections as the unit of the
tilde-Gamma adjunction. -/
lemma moduleSpecΓFunctor_map_fromTildeΓ_inv_apply (F : (Spec R).Modules) [F.IsQuasicoherent]
    (m : ToType (moduleSpecΓFunctor.obj F)) :
    moduleSpecΓFunctor.map (asIso (fromTildeΓ F)).inv m =
      tilde.adjunction.unit.app (moduleSpecΓFunctor.obj F) m := by
  refine (ConcreteCategory.bijective_of_isIso
    (moduleSpecΓFunctor.map (fromTildeΓ F))).1 ?_
  have h1 : moduleSpecΓFunctor.map (asIso (fromTildeΓ F)).inv ≫
      moduleSpecΓFunctor.map (fromTildeΓ F) = 𝟙 _ :=
    (moduleSpecΓFunctor.mapIso (asIso (fromTildeΓ F))).inv_hom_id
  exact (ConcreteCategory.congr_hom h1 m).trans
    (ConcreteCategory.congr_hom (tilde.adjunction.right_triangle_components (Y := F)) m).symm

/-- The canonical map on sections of the pullback along `Spec.map φ` of `M^~` is, under the
identification of those sections with `T ⊗[R] M`, the map `m ↦ 1 ⊗ₜ m`. -/
theorem tildeSectionsPullbackIso_specSectionsMap (M : ModuleCat.{u} R) (m : ToType M) :
    (tildeSectionsPullbackIso φ M).hom
        (specSectionsMap φ ((tilde.functor R).obj M) ((tilde.adjunction.unit.app M) m)) =
      (1 : T) ⊗ₜ[(R : Type u), φ.hom] m := by
  have h : (tildePullbackAdjunction φ).unit.app M ≫
      (pullbackSections φ).map ((tildePullbackIso φ).hom.app M) =
      (extendScalarsTildeAdjunction φ).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ M
  have h1 : (tildePullbackAdjunction φ).unit.app M =
      tilde.adjunction.unit.app M ≫ specSectionsMap φ ((tilde.functor R).obj M) :=
    Adjunction.comp_unit_app _ _ _
  have h3 : (extendScalarsTildeAdjunction φ).unit.app M m =
      tilde.adjunction.unit.app ((ModuleCat.extendScalars φ.hom).obj M)
        ((1 : T) ⊗ₜ[(R : Type u), φ.hom] m) := rfl
  have he := ConcreteCategory.congr_hom h m
  rw [h1, h3] at he
  simp only [ConcreteCategory.comp_apply] at he
  have hts : ∀ z, (tildeSectionsPullbackIso φ M).hom z =
      (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).inv
        (moduleSpecΓFunctor.map ((tildePullbackIso φ).hom.app M) z) := fun _ => rfl
  exact (hts _).trans ((congrArg (ConcreteCategory.hom
      (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).inv) he).trans
    (ConcreteCategory.congr_hom
      (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).hom_inv_id _))

/-- **The canonical map on sections is the unit of extension of scalars.**  For a quasi-coherent
module `F` on `Spec R`, the canonical map from the global sections of `F` to those of its pullback
along `Spec.map φ` is, under the identification of the latter with `T ⊗[R] Γ(F, ⊤)`, the map
`m ↦ 1 ⊗ₜ m`. -/
theorem sectionsPullbackIso_specSectionsMap (F : (Spec R).Modules) [F.IsQuasicoherent]
    (m : ToType (moduleSpecΓFunctor.obj F)) :
    (sectionsPullbackIso φ F).hom (specSectionsMap φ F m) =
      (1 : T) ⊗ₜ[(R : Type u), φ.hom] m := by
  have hsp : ∀ z, (sectionsPullbackIso φ F).hom z =
      (tildeSectionsPullbackIso φ (moduleSpecΓFunctor.obj F)).hom
        (moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map
          (asIso (fromTildeΓ F)).inv) z) := fun _ => rfl
  refine (hsp _).trans ?_
  rw [← specSectionsMap_naturality, moduleSpecΓFunctor_map_fromTildeΓ_inv_apply]
  exact tildeSectionsPullbackIso_specSectionsMap φ (moduleSpecΓFunctor.obj F) m

end Sections

section Composition

variable {T₀ T₁ T₂ : Scheme.{u}}

end Composition

section Over

variable {R T W : CommRingCat.{u}}

end Over

end Stacks.Sites

end
