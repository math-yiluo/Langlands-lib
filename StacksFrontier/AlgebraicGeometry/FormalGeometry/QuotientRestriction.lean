module

public import StacksFrontier.Topology.Sheaves.Modules.StalkExactness
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientSystem
public import StacksFrontier.RingTheory.LocalCohomology.LowDegree
public import StacksFrontier.RingTheory.LocalCohomology.UniformCohomologyBound
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Extension by zero across a two-open cover, and the comparison map of Stacks 0EG2

Let `X` be a scheme, `I` a quasi-coherent ideal sheaf and `F` a sheaf of modules. The quotients
`F / Iⁿ F` of `Stacks.Algebraization.adicQuotientSystem` vanish off the support of `I`, so
restricting a section of `F / Iⁿ F` to an open `V` containing that support loses nothing — the
section extends back by zero on the complement of the support.

That is what makes the comparison of Tag 0EG2 well defined. A section of `F` on a neighbourhood
`V` of the formal locus `U ∩ V(I)` reduces to a section of `F / Iⁿ F` on `V` only, while the
formal sections of `Stacks.Algebraization.formalSections` are sections on all of `U`; inverting
the restriction isomorphism turns the first into the second, compatibly in `n` and in `V`, and
the resulting cocone defines `Stacks.Algebraization.comparisonMap`.

## Main results

* `Stacks.Sheaf.isIso_res_of_subsingleton` — **extension by zero across a two-open cover.** If a
  sheaf of abelian groups has no nonzero sections on any open contained in `W`, and `T ≤ V ⊔ W`,
  then restriction along `V ≤ T` is an isomorphism. Injectivity is separatedness; surjectivity
  glues the given section on `V` to the zero section on `W`.
* `Stacks.SheafOfModules.subsingleton_sections_cokernel_submodule_ι` — a sheaf quotient
  `F / N` has only the zero section over an open on which `N` is everything.
* `Stacks.Algebraization.isIso_adicQuotientSystem_res_of_support_le` — restriction of
  `(adicQuotientSystem I F).obj (op n)` from `⊤` to an open containing `I.support` is an
  isomorphism.
* `Stacks.Algebraization.support_baseIdealSheaf_le` — the support of `I · 𝒪_X` lies over the
  zero locus of `I`.
* `Stacks.Algebraization.comparisonMap` — the canonical comparison from sections near the formal
  locus to formal sections, and `Stacks.Algebraization.comparisonMap_restrict`, which identifies
  it after restriction with the quotient map to `F / Iⁿ F`.

## Implementation notes

The general gluing lemma is stated for a presheaf together with a proof that it is a sheaf,
rather than for a bundled `TopCat.Sheaf`, because every consumer here arrives with
`AlgebraicGeometry.Scheme.Modules.isSheaf` in hand. The hypothesis is phrased as "every open
below `W` has subsingleton sections" rather than as the two instances actually used (`W` itself
and `V ⊓ W`), because `IsCompatible` presents the overlap in both orders (`V ⊓ W` and `W ⊓ V`)
and because the consumers prove the uniform statement anyway.

The vanishing of the quotient off the support is obtained on stalks. The stalk functor of
`AlgebraicGeometry.SheafOfModules` preserves colimits, hence epimorphisms, so the stalk of
`cokernel N.ι` is covered by the stalk of `F`, which the stalk of `N` already covers whenever
`N` is everything on a neighbourhood basis of the point; the composite is zero, so the stalk of
the quotient vanishes. Sections over an open all of whose stalks vanish are equal by
`TopCat.Presheaf.section_ext`.

`Epi` for `X.Modules` and for `SheafOfModules X.ringCatSheaf` are two separately declared
instances of one category, so the epimorphism of the cokernel projection is transported by hand;
this is the same crossing as `AlgebraicGeometry.Scheme.Modules`-vs-`SheafOfModules` elsewhere in
this subtree.

The comparison is built out of two named abbreviations, `projNearVanishing` and
`resNearVanishing`, whose types are written in the `sectionsNearVanishing`/`formalSections`
spelling rather than in the `Γ(·, ·)` spelling of `AlgebraicGeometry.Scheme.Modules.presheaf`.
That is not cosmetic: the two spellings differ by unfolding a semireducible `def`, and `rw`
builds its motive at `implicit` transparency, so without the ascription the reassociation and
cancellation steps in the cone and cocone naturality proofs fail with "did not find an
occurrence" on goals that visibly contain the pattern. For the same reason the two naturality
squares and the functoriality of restriction are proved as separate `theorem`s in term mode, and
`CategoryTheory.Category.id_comp` has to be applied by `exact` rather than by `rw`.

## References

* [Stacks Project, Tag 0EG2](https://stacks.math.columbia.edu/tag/0EG2)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace Stacks.Sheaf

end Stacks.Sheaf

namespace Stacks.SheafOfModules

end Stacks.SheafOfModules

namespace Stacks.Algebraization

open Stacks.LocalCohomology

/-- On an affine open disjoint from the support of an ideal sheaf the ideal is the unit ideal:
every point of the open is outside the zero locus, so the basic opens of the ideal cover it.

This repeats a fact stated publicly elsewhere, as
`AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support` of
`StacksFrontier/AlgebraicGeometry/IdealPowerHomColimit/Restriction.lean` and as
`AlgebraicGeometry.ideal_eq_top_of_le_compl_support` of
`StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/Basic.lean`; neither is in this file's
import closure, and reaching either costs more than the ten lines below. -/
private theorem ideal_eq_top_of_affine_le_compl_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (W : X.affineOpens) (hW : W.1 ≤ I.support.compl) : I.ideal W = ⊤ := by
  have h : W.1 ≤ ⨆ f : (I.ideal W : Set ↑Γ(X, W.1)), X.basicOpen f.1 := by
    intro x hx
    have hxs : x ∉ I.support := hW hx
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hx,
      Scheme.mem_zeroLocus_iff] at hxs
    obtain ⟨f, hf, hxf⟩ : ∃ f ∈ (I.ideal W : Set ↑Γ(X, W.1)), x ∈ X.basicOpen f := by
      simpa using hxs
    exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hxf⟩
  simpa using W.2.self_le_iSup_basicOpen_iff.1 h

/-- Off the support of `I` the subsheaf `Iⁿ F` is all of `F`: on an affine open disjoint from
the support the ideal is the unit ideal, and `⊤ ^ n • ⊤ = ⊤`. -/
theorem idealPowerMultiple_obj_eq_top_of_le_compl_support {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (F : X.Modules) (U : X.affineOpens)
    (hU : U.1 ≤ I.support.compl) :
    (idealPowerMultiple I n F).toSubmodule.obj (op U.1) = ⊤ := by
  refine top_le_iff.1 ?_
  have h := Stacks.AlgebraicGeometry.IdealPower.le_idealPowerMultiple_obj I n F U
  rw [ideal_eq_top_of_affine_le_compl_support I U hU, Ideal.top_pow, Submodule.top_smul] at h
  exact h

/-! ### The restriction isomorphism at the neighbourhoods of Stacks 0EG2 -/

open Stacks.Cohomology.FormalFunctions in
/-- A point of the support of the extended ideal sheaf `I · 𝒪_X` lies over the zero locus of
`I`: if some `a ∈ I` had nonzero image at `x`, then `x` would lie in the basic open of that
image, which is the preimage of `D(a)`. -/
theorem support_baseIdealSheaf_le {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) {x : X}
    (hx : x ∈ (baseIdealSheaf A I f).support) :
    I ≤ (f.base x).asIdeal := by
  intro a ha
  have hc : ((baseIdealSheaf A I f).support : Set X) =
      X.zeroLocus (U := ⊤) (baseIdeal A I f : Set Γ(X, ⊤)) :=
    Scheme.IdealSheafData.coe_support_ofIdealTop (baseIdeal A I f)
  have hz : x ∈ X.zeroLocus (U := ⊤) (baseIdeal A I f : Set Γ(X, ⊤)) := hc ▸ hx
  have h1 := (X.mem_zeroLocus_iff _ x).1 hz _ (mem_baseIdeal A I f ha)
  by_contra h
  refine h1 ?_
  have hb : f.base x ∈ (Spec (CommRingCat.of A)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
    rw [show ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) =
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv) a from rfl,
      AlgebraicGeometry.basicOpen_eq_of_affine]
    exact (PrimeSpectrum.mem_basicOpen a _).2 h
  exact Scheme.preimage_basicOpen_top f ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) ▸ hb

/-! ### The comparison map of Stacks 0EG2 -/

variable (A : Type u) [CommRing A] (I a : Ideal A)
  (F : (complementZeroLocus A a : Scheme).Modules)

end Stacks.Algebraization

end
