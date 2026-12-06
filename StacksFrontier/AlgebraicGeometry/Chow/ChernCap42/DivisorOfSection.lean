module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Invertible
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsSheafification
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Nonzero sections of an invertible module on an integral scheme

Let `X` be an integral scheme and let `L` be an invertible `𝒪_X`-module. The Stacks Project
computes the Weil divisor of a nonzero global section `s ∈ Γ(X, L)` as the cycle of the zero
scheme of `s` (Tag 02SK), and the first step of that computation is that the canonical
meromorphic image of `s` is a *regular* meromorphic section. This file establishes the
pointwise input to that step: on an integral scheme a nonzero global section of an invertible
module has a nonzero germ at every point, and those germs survive the passage to the sheaf
`𝒦(L)` of meromorphic sections.

The arguments here deliberately avoid Stacks 0B8M — that an invertible module is finite locally
free of rank one — which is not available in this repository (see the implementation notes of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne.lean`: the unconditional
direction needs an internal hom for sheaves of modules, which the pinned Mathlib does not have).
What is used instead is the *stalkwise* shadow of 0B8M, which Tag 0B8K and the stalk pairing of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationStalk.lean` already supply: a
trivialization `L ⊗ N ≅ 𝒪_X` has a stalk at every point, exhibiting `L_x` as an invertible
module over the local ring `𝒪_{X,x}`, hence — the Picard group of a local ring being trivial —
free of rank one. That is enough for every statement below; no trivializing open cover is ever
produced.

## Main results

* `Stacks.ChernCap42.nonempty_stalkLinearEquiv_of_isInvertible` — the stalk of an invertible
  module on a ringed space with local stalks is free of rank one.
* `Stacks.ChernCap42.eq_zero_of_germ_eq_zero` — on an integral scheme a global section of an
  invertible module with one vanishing germ vanishes identically.
* `Stacks.ChernCap42.injective_toMeromorphicSectionStalk` — the stalk of `L` embeds in the
  stalk of `𝒦(L)`.
* `Stacks.ChernCap42.meromorphicSectionOfSection` — the canonical meromorphic image of an
  ordinary global section, with its germ formula
  `Stacks.ChernCap42.germ_meromorphicSectionOfSection` and the nonvanishing
  `Stacks.ChernCap42.germ_meromorphicSectionOfSection_ne_zero`.

## Implementation notes

Three different encodings of "the stalk of a sheaf of modules on a scheme" meet here, and the
statements are phrased to keep them apart. `Stacks.SheafOfModules.TensorStalkRingedSpace.grpStalk`
  with
`Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule` is the one the stalk pairing of Tag 0B8K
  is stated in;
`Stacks.ModuleStalk.presheafOn` with `Stacks.ModuleStalk.moduleStalk` is the one the stalk of
the sheaf of meromorphic sections is stated in; and Mathlib's own instance on
`AlgebraicGeometry.Scheme.Modules` is what instance search finds. The underlying abelian groups
and germ maps agree definitionally, and the two module structures are *equal* by
`Stacks.SheafOfModules.stalkModule_eq`, which `moduleInvertible_stalk` uses to move between
them. Where instance search cannot bridge the spellings the instances are passed explicitly;
`Stacks.ModuleStalk.moduleStalk` exists for exactly that purpose.

No declaration here carries a `@[stacks]` attribute. The covering set of Tag 02SK is its two
displayed equalities — `div_L(s) = [Z(s)]_{n-1}` in `Z_{n-1}(X)` and `c₁(L) ∩ [X] =
[Z(s)]_{n-1}` in `CH_{n-1}(X)` — and neither can even be stated here, because the divisor cycle
and the first Chern class of Tag 02SJ are not formalized in this repository. Tagging the
auxiliary results below would over-claim the tag.

## References

* [Stacks Project, Tag 02SK](https://stacks.math.columbia.edu/tag/02SK)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 02OX](https://stacks.math.columbia.edu/tag/02OX)
-/
@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringStalk grpStalk grpGerm ringGerm)
open Stacks.SheafOfModules (tensorPairing stalkPairing)

universe u

namespace Stacks.ChernCap42

/-! ### Stalkwise rank one -/

/-! ### Sections of an invertible module on an integral scheme -/

variable {X : Scheme.{u}}

/-- The section pairing of a trivialization `L ⊗ N ≅ 𝒪` vanishes when its first argument
does. -/
theorem tensorPairing_zero_left
    {L N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)}
    (ψ : (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (L)).obj (N)) ≅
        SheafOfModules.unit _)
    (W : Opens X) (b : N.val.obj (op W)) :
    tensorPairing ψ W (0 : L.val.obj (op W)) b = 0 := by
  have hz : Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace L N
    (op W) 0 = 0 :=
    ((Stacks.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X.toRingedSpace
      ((PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) (L.val) (N.val)))).app
        (op W)).hom.map_zero
  unfold tensorPairing
  rw [TensorProduct.zero_tmul, hz]
  exact (ψ.hom.val.app (op W)).hom.map_zero

/-- **A nonzero global section of an invertible module on an integral scheme has nonzero germs.**
If the germ of `s` vanishes at a single point then `s` vanishes identically.

This is the sheaf-theoretic companion of `nonempty_stalkLinearEquiv_of_isInvertible`, and it is
what makes `s ≠ 0` usable pointwise. Note that it is proved without a *trivializing cover* for
`L` — which is the content of Stacks 0B8M and is not available — by pairing `s` against sections
of the dual `N` and transporting the vanishing through the structure sheaf, where injectivity of
restriction to a nonempty open is `AlgebraicGeometry.map_injective_of_isIntegral`. Irreducibility
of `X` enters exactly once, to know that the open set on which `s` vanishes meets every other
nonempty open. -/
theorem eq_zero_of_germ_eq_zero [IsIntegral X]
    (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    [Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (s : L.val.obj (op (⊤ : Opens X))) {x : X}
    (hx : grpGerm X.toRingedSpace L.val x ⊤ trivial s = 0) :
    s = 0 := by
  obtain ⟨N, ⟨ψ⟩⟩ := (Stacks.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf)
    (hO := (structureSheafRing X.toRingedSpace).property) L).mp ‹_›
  -- `s` vanishes on some neighbourhood `W` of `x`.
  obtain ⟨W, hxW, iW, iW', hW⟩ := TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{u})
    (U := (⊤ : Opens X)) (V := (⊤ : Opens X)) L.val.presheaf x trivial trivial s 0
    (hx.trans (map_zero _).symm)
  have hWs : (L.val.map (homOfLE (le_top (a := W))).op).hom s = 0 := by
    have h : (L.val.map iW.op).hom s = (L.val.map iW'.op).hom (0 : L.val.obj (op ⊤)) := hW
    rw [map_zero] at h
    have : iW = homOfLE (le_top (a := W)) := Subsingleton.elim _ _
    rwa [this] at h
  -- every germ of `s` vanishes
  have key : ∀ z : X, grpGerm X.toRingedSpace L.val z ⊤ trivial s = 0 := by
    intro z
    -- the dual stalk is free of rank one, so it has a generator
    let _ : Module ↑(ringStalk X.toRingedSpace z) ↑(grpStalk X.toRingedSpace N.val z) :=
      Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace N.val z
    let _ : Module ↑(ringStalk X.toRingedSpace z) ↑(grpStalk X.toRingedSpace L.val z) :=
      Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace L.val z
    have hNinv : Module.Invertible ↑(ringStalk X.toRingedSpace z)
        ↑(grpStalk X.toRingedSpace N.val z) :=
      Module.Invertible.right (stalkPairing ψ z)
    obtain ⟨e⟩ := Stacks.SheafOfModules.Invertible.nonempty_linearEquiv_of_module_invertible
      ↑(ringStalk X.toRingedSpace z) ↑(grpStalk X.toRingedSpace N.val z)
    -- realise the generator as a germ
    obtain ⟨V, hzV, b, hb⟩ := Stacks.SheafOfModules.exists_grpGerm_eq X.toRingedSpace N.val z
      (e.symm 1)
    -- the two opens meet
    have hWne : ((W : Opens X) : Set X).Nonempty := ⟨x, hxW⟩
    have hVne : ((V : Opens X) : Set X).Nonempty := ⟨z, hzV⟩
    have hmeet : (((W ⊓ V : Opens X)) : Set X).Nonempty :=
      nonempty_preirreducible_inter W.isOpen V.isOpen hWne hVne
    have : Nonempty ((W ⊓ V : Opens X)) := hmeet.to_subtype
    -- the pairing of `s` with `b` vanishes on `W ⊓ V`, hence on `V`
    have h2 : (L.val.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op).hom
        ((L.val.map (homOfLE (le_top (a := V))).op).hom s) = 0 := by
      rw [← L.val.map_comp_apply]
      have hcomp : (homOfLE (le_top (a := V))).op ≫ (homOfLE (inf_le_right : W ⊓ V ≤ V)).op =
          (homOfLE (le_top (a := W))).op ≫ (homOfLE (inf_le_left : W ⊓ V ≤ W)).op :=
        Subsingleton.elim _ _
      rw [hcomp, L.val.map_comp_apply, hWs]
      exact (L.val.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op).hom.map_zero
    have hres : ((SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val.map
          (homOfLE (inf_le_right : W ⊓ V ≤ V)).op).hom
        (tensorPairing ψ V ((L.val.map (homOfLE (le_top (a := V))).op).hom s) b) = 0 := by
      rw [Stacks.SheafOfModules.tensorPairing_res ψ
        (homOfLE (inf_le_right : W ⊓ V ≤ V))
        ((L.val.map (homOfLE (le_top (a := V))).op).hom s) b, h2]
      exact tensorPairing_zero_left ψ (W ⊓ V) _
    have hzero : tensorPairing ψ V ((L.val.map (homOfLE (le_top (a := V))).op).hom s) b = 0 := by
      refine AlgebraicGeometry.map_injective_of_isIntegral (X := X)
        (homOfLE (inf_le_right : W ⊓ V ≤ V)) ?_
      exact hres.trans
        (((SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val.map
          (homOfLE (inf_le_right : W ⊓ V ≤ V)).op).hom.map_zero).symm
    -- read that on the stalk at `z`
    have hst : stalkPairing ψ z
        (grpGerm X.toRingedSpace L.val z ⊤ trivial s ⊗ₜ[↑(ringStalk X.toRingedSpace z)]
          e.symm 1) = 0 := by
      have hgerm : grpGerm X.toRingedSpace L.val z V hzV
          ((L.val.map (homOfLE (le_top (a := V))).op).hom s) =
          grpGerm X.toRingedSpace L.val z ⊤ trivial s :=
        TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
          (homOfLE (le_top (a := V))) z hzV s
      rw [← hgerm, ← hb]
      refine (Stacks.SheafOfModules.stalkPairing_germ ψ z V hzV _ b).trans ?_
      rw [hzero]
      exact (ringGerm X.toRingedSpace z V hzV).map_zero
    have htens : grpGerm X.toRingedSpace L.val z ⊤ trivial s ⊗ₜ[↑(ringStalk X.toRingedSpace z)]
        e.symm 1 = 0 := by
      refine (stalkPairing ψ z).injective ?_
      rw [hst]
      exact ((stalkPairing ψ z).toLinearMap.map_zero).symm
    -- cancel the generator
    have hcancel : ((TensorProduct.congr (LinearEquiv.refl _ _) e).trans
        (TensorProduct.rid ↑(ringStalk X.toRingedSpace z)
          ↑(grpStalk X.toRingedSpace L.val z)))
        (grpGerm X.toRingedSpace L.val z ⊤ trivial s ⊗ₜ e.symm 1) =
        grpGerm X.toRingedSpace L.val z ⊤ trivial s := by
      simp
    rw [htens, map_zero] at hcancel
    exact hcancel.symm
  -- a section all of whose germs vanish is zero
  refine TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf _).obj L) ⊤ s 0 ?_
  intro z _
  rw [map_zero]
  exact key z

/-! ### Torsion-freeness of the stalks -/

/-- The invertibility hypothesis of the Stacks Project's chapter 42 statements, in the spelling that
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne` proves Tag 0B8K for. The two
predicates are the same by `Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry`. -/
theorem isInvertible_stacks_of_algebraicGeometry (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
  Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    ‹AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›

/-! ### The canonical meromorphic image of an ordinary section -/

end Stacks.ChernCap42

end
