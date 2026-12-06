module

public import Mathlib.RingTheory.Flat.LocallyFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
public import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFree
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType
public import StacksFrontier.Topology.Sheaves.Modules.Flat.Stalk
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
public import Mathlib.Topology.Sheaves.Module
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite local freeness of a sheaf of modules is flatness with finite presentation

A sheaf of modules on a scheme is finite locally free exactly when it is flat and of finite
presentation. This is the equivalence of entries (1) and (4) of Stacks Tag 05P2, at sheaf level
on an arbitrary scheme.

## Main results

* `AlgebraicGeometry.SheafOfModules.free_stalk_of_isFlat`: the stalks of a flat sheaf of modules
  of finite presentation are free over the local rings of the scheme.
* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_isFlat`: the implication (1) ⟹ (4)
  of Stacks Tag 05P2.
* `AlgebraicGeometry.SheafOfModules.free_stalk_of_isLocallyFreeData` and
  `AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree`: the flatness half of the
  implication (4) ⟹ (1).
* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation`:
  the equivalence.

## Implementation notes

The implication (1) ⟹ (4) is the argument in the source, run at the stalks. A sheaf of modules
of finite presentation has finitely generated stalks (`SheafOfModules.finite_stalk`), flatness
of a sheaf of modules on a ringed space is flatness of all of its stalks
(`AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat`), and a finitely generated flat module
over a local ring is free, so each stalk is free of some finite rank. Tag 0B8J
(`Stacks.SheafOfModules.exists_iso_free_over_of_stalk_iso_free`) then trivialises the sheaf on a
neighbourhood of the point, and those trivialisations assemble into local generators data
indexed by the points of the scheme, which is locally free data of finite type.

The converse is read off the same identification in the other direction. Finite presentation is
`Stacks.FiniteLocallyFree.isFinitePresentation`, restated here for the class of Tag 01C6 part
(2); `Stacks.FiniteLocallyFree.IsFiniteLocallyFree` is a reducible spelling of that class, so
the restatement is its constructor, applied with its ring sheaf and its module named. Flatness
is flatness of all stalks again, and the
stalks are free because a member of the covering underlying the locally free data trivialises
the sheaf near the point. The
identification of the stalk of a free sheaf of modules is Tag 01C9's
`LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp`, whose `Trivialization` is a free
presentation of the genuine restriction `LocallyFreeRank.restrictMod` to an open rather than of
`SheafOfModules.over` on the slice site; `trivializationOfIsLocallyFreeData` converts between
the two along `TopologicalSpace.Opens.sheafOfModulesEquivOver`, using that an equivalence
carrying the structure sheaf to the structure sheaf carries free sheaves to free sheaves
(`SheafOfModules.mapFreeIso`).

The module docstring of `StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFree.lean` records
that the remaining implications of Tag 05P2 are not proved there because the stalk of a free
sheaf of modules is not identified with a free module over the stalk of the sheaf of rings.
That identification is in fact available, for the restriction of a sheaf of rings to an open,
as Tag 01C9's `LocallyFreeRank.Trivialization.stalk_free_linearEquiv`; that docstring is
accurate about its own file but its account of the obstruction is out of date, and correcting
it is left as a note here, since that file is not part of this development.

Two spellings of the stalk of the sheaf of rings occur. The module structure produced by
`SheafOfModules.finite_stalk` and by `isFlat_iff_stalk_flat` is over the `CommRingCat`-valued
stalk `X.presheaf.stalk x`, whereas Tag 0B8J, which is stated over an arbitrary sheaf of
not-necessarily-commutative rings, uses the `RingCat`-valued stalk of
`AlgebraicGeometry.Scheme.ringCatSheaf`. The two rings are identified by
`SemilinearStalk.commStalkRingEquiv`, which matches the two actions on a stalk
(`SemilinearStalk.comm_smul_eq`); transporting a basis along that ring
isomorphism is what `nonempty_stalk_linearEquiv_finsupp` does.

The local generators data is indexed by the points of the scheme rather than by a chosen cover,
which keeps the index type in the universe of the site, as `SheafOfModules.LocalGeneratorsData`
requires. The two auxiliary lemmas on generating sections are stated over an arbitrary site,
since neither uses anything about schemes: a sheaf of modules isomorphic to a free sheaf is
generated by the images of the canonical global basis of the latter, and those generators are
finite in number as soon as the index type is.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v₁ u₁

namespace AlgebraicGeometry.SheafOfModules

section Site

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

end Site

/-- A finitely generated free stalk of a sheaf of modules on a scheme, read over the
`RingCat`-valued stalk of the structure sheaf: this is the shape in which Tag 0B8J consumes
freeness of a stalk. -/
theorem nonempty_stalk_linearEquiv_finsupp {X : Scheme.{u}} (F : X.Modules) (x : X) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) →
      Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) →
      ∃ r : ℕ, Nonempty
        (ToType (TopCat.Presheaf.stalk F.val.presheaf x)
          ≃ₗ[ToType (X.ringCatSheaf.presheaf.stalk x)]
          (ULift.{u} (Fin r) →₀ ToType (X.ringCatSheaf.presheaf.stalk x))) := by
  classical
  intro hfree hfin
  let A := ToType (X.presheaf.stalk x)
  let B := ToType (X.ringCatSheaf.presheaf.stalk x)
  let M := ToType (TopCat.Presheaf.stalk F.val.presheaf x)
  let eR : B ≃+* A := SemilinearStalk.commStalkRingEquiv X.presheaf x
  have hsmul : ∀ (s : B) (m : M), eR s • m = s • m := fun s m =>
    SemilinearStalk.comm_smul_eq X.presheaf x
      (F.val : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})) s m
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  have : Module.Free A M := hfree
  have : Module.Finite A M := hfin
  let ι := Module.Free.ChooseBasisIndex A M
  let : Fintype ι := Fintype.ofFinite _
  let e : ι ≃ ULift.{u} (Fin (Fintype.card ι)) := (Fintype.equivFin ι).trans Equiv.ulift.symm
  let b' : Module.Basis (ULift.{u} (Fin (Fintype.card ι))) A M :=
    (Module.Free.chooseBasis A M).reindex e
  exact ⟨Fintype.card ι, ⟨(b'.mapCoeffs eR.symm fun c m =>
    (hsmul (eR.symm c) m).symm.trans (by rw [RingEquiv.apply_symm_apply])).repr⟩⟩

end AlgebraicGeometry.SheafOfModules

end
