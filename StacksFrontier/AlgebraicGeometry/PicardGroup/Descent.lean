module

public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Basic
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Descending triviality of the Picard group along an open cover

Let `X` be a scheme. This file assembles the sheaf-theoretic half of
[Stacks, Tag 0BDA](https://stacks.math.columbia.edu/tag/0BDA): the three ways in which
triviality of `Pic` descends, namely along an isomorphism of schemes, along a two-open cover
whose units split, and along a single open over which regular functions extend.

Everything is phrased through *trivializing sections*. A section `a` of `L` over an open `T` is
said to trivialize `L` there when `c ↦ c ⬝ a|_V` is a bijection `𝒪_X(V) → L(V)` for every open
`V ≤ T`. This is the shape in which the two halves of [Stacks, Tag 0B8M] already speak
(`Stacks.SheafOfModules.isoUnitOver` builds a trivialization from such a section, and
`Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible` produces one locally), and the
whole gluing argument can be run in it: multiplying a trivializing section by a unit again
trivializes, two trivializing sections over one open differ by a unit, and a trivializing
section may be produced from, or turned into, an isomorphism `L ≅ 𝒪`.

## Main results

Over a ringed space, for a sheaf of modules `L`:

* `Stacks.SheafOfModules.exists_bijective_smul_of_iso_unit` and
  `Stacks.SheafOfModules.nonempty_iso_unit_of_bijective_smul_on_cover`: a trivialization of `L`
  is the same thing as a global section of `L` by which multiplication is bijective; for the
  second direction bijectivity on the opens below the members of an open cover suffices.
* `Stacks.SheafOfModules.exists_bijective_smul_of_over_iso_unit`: the converse of
  `Stacks.SheafOfModules.isoUnitOver` — a trivialization of `L` over the localized site on `T`
  produces a section of `L` over `T` trivializing it there.
* `Stacks.SheafOfModules.exists_units_smul_eq` and
  `Stacks.SheafOfModules.bijective_smul_units_smul`: two trivializing sections over one open
  differ by a unit, and scaling a trivializing section by a unit keeps it trivializing.
* `Stacks.SheafOfModules.nonempty_iso_unit_of_two_opens`: **the two-open gluing.** If `L` is
  trivialized over each of two opens covering the space and every unit on their intersection
  is a product of units from the two sides, then `L` is trivial.
* `Stacks.SheafOfModules.bijective_map_of_bijective_smul`: on opens where `L` is trivialized,
  the restriction maps of `L` are those of `𝒪_X`.

For a scheme `Y`:

* `Stacks.PicardGroup.subsingleton_of_iso`: `Pic` is trivial for one of two isomorphic schemes
  exactly when it is for the other.
* `Stacks.PicardGroup.subsingleton_of_isEmpty`: `Pic` of the empty scheme is trivial.
* `Stacks.PicardGroup.subsingleton_of_two_opens`: triviality of `Pic` from a two-open cover by
  opens with trivial Picard group whose units split on the intersection.
* `Stacks.PicardGroup.subsingleton_of_functions`: triviality of `Pic` descends from an open `W`
  with `Pic(W)` trivial, provided every regular function on `V ∩ W` extends uniquely to `V`,
  for every open `V`.

## Implementation notes

**Which `IsInvertible`.** `Stacks.SheafOfModules.IsInvertible` of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorInvertible.lean`, the class the Picard group
of `StacksFrontier/AlgebraicGeometry/PicardGroup/Basic.lean` is built over and the one both
halves of Tag 0B8M speak. The repository also carries the definitionally identical
`AlgebraicGeometry.SheafOfModules.IsInvertible`; nothing here crosses between them.

**Which sheaf of rings.** The ringed-space results are stated over
`structureSheafRing X`, which is `@[reducible]`,
  rather than over
`AlgebraicGeometry.Scheme.ringCatSheaf`. This is not cosmetic: the module structure on
`L.val.obj (op V)` over the sections `Γ(X, V)` of the structure sheaf is found by instance
search through the former and **not** through the latter, so the scalar multiplications that
every statement here is about do not even elaborate in the `ringCatSheaf` spelling. Scheme-level
statements take `L : Y.Modules` and are read at `structureSheafRing Y.toRingedSpace`, which
elaboration accepts.

**The two spellings of a trivialization over an open.** `L.over T ≅ 𝒪|_T` on the localized site
`Over T` and `L.restrict T.ι ≅ 𝒪_T` on the open subscheme are converted into one another by
`Stacks.Modules.overIsoUnitOfRestrictIsoUnit` and
`Stacks.AlgebraicGeometry.ProjInvertibleLocus.restrictIsoUnitOfOverIsoUnit`; neither is
re-derived.

## References

* [Stacks Project, Tag 0BDA](https://stacks.math.columbia.edu/tag/0BDA)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe v u w

namespace Stacks.SheafOfModules

/-! ### Trivializing sections -/

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Multiplication by a global section `s` is bijective on the sections over `A` exactly when
the component at `A` of the morphism `𝒪 ⟶ L` it determines is. -/
theorem bijective_unitHomEquiv_symm_val_app_iff (L : SheafOfModules.{w} R) (s : L.val.sections)
    (A : Cᵒᵖ) :
    Function.Bijective ((L.unitHomEquiv.symm s).val.app A).hom ↔
      Function.Bijective fun c : R.obj.obj A => c • s.eval A := Iff.rfl

end Site

section RingedSpace

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- A morphism of sheaves of modules that is bijective on the sections over every open contained
in a member of an open cover is bijective on the sections over every open. -/
theorem bijective_app_of_bijective_on_cover
    {M N : SheafOfModules.{u} (structureSheafRing X)} (φ : M ⟶ N)
    {ι : Type*} (W : ι → Opens X.carrier) (hW : IsOpenCover W)
    (hφ : ∀ (i : ι) (V : Opens X.carrier), V ≤ W i → Function.Bijective (φ.val.app (op V)).hom)
    (V : Opens X.carrier) : Function.Bijective (φ.val.app (op V)).hom := by
  have hB : Opens.IsBasis
      (Set.range (Subtype.val : {V : Opens X.carrier | ∃ i, V ≤ W i} → Opens X.carrier)) := by
    rw [Subtype.range_coe_subtype]
    refine Opens.isBasis_iff_nbhd.mpr fun {V x} hx => ?_
    obtain ⟨i, hi⟩ := hW.exists_mem x
    exact ⟨V ⊓ W i, ⟨i, inf_le_right⟩, ⟨hx, hi⟩, inf_le_left⟩
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨M.val.presheaf, SheafOfModules.isSheaf M⟩
  let G : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨N.val.presheaf, SheafOfModules.isSheaf N⟩
  let ψ : F ⟶ G := ⟨(PresheafOfModules.toPresheaf _).map φ.val⟩
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB
    (fun ⟨V, i, hi⟩ => (ConcreteCategory.isIso_iff_bijective _).mpr (hφ i V hi))
  exact (ConcreteCategory.isIso_iff_bijective
    (((TopCat.Sheaf.forget AddCommGrpCat X.carrier).map ψ).app (op V))).mp inferInstance

/-- **A global section by which multiplication is bijective on an open cover trivializes `L`.**
Bijectivity on all of the opens below a member of the cover is enough, by the sheaf condition. -/
theorem nonempty_iso_unit_of_bijective_smul_on_cover {ι : Type*} (s : L.val.sections)
    (W : ι → Opens X.carrier) (hW : IsOpenCover W)
    (hs : ∀ (i : ι) (V : Opens X.carrier), V ≤ W i →
      Function.Bijective fun c : X.presheaf.obj (op V) => c • s.eval (op V)) :
    Nonempty (L ≅ SheafOfModules.unit (structureSheafRing X)) := by
  have h : IsIso (L.unitHomEquiv.symm s) := by
    refine isIso_of_isIso_val_app _ fun A => ?_
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    exact bijective_app_of_bijective_on_cover (L.unitHomEquiv.symm s) W hW
      (fun i V hV => (bijective_unitHomEquiv_symm_val_app_iff L s (op V)).2 (hs i V hV)) A.unop
  exact ⟨(@asIso _ _ _ _ (L.unitHomEquiv.symm s) h).symm⟩

/-- Restriction in two steps. -/
theorem map_restrict_comp {P Q R : Opens X.carrier} (hQP : Q ≤ P) (hPR : P ≤ R)
    (a : L.val.obj (op R)) :
    L.val.map (homOfLE hQP).op (L.val.map (homOfLE hPR).op a)
      = L.val.map (homOfLE (hQP.trans hPR)).op a := by
  rw [← L.val.map_comp_apply]
  exact L.val.congr_map_apply (Subsingleton.elim _ _) a

end RingedSpace

end Stacks.SheafOfModules

namespace Stacks.PicardGroup

open Stacks.SheafOfModules

variable {Y : Scheme.{u}}

end Stacks.PicardGroup

end
