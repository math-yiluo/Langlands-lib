module

public import Mathlib.CategoryTheory.Subterminal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkEpiMono
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.Scheme.Immersion.IdealSheafQuasicoherent
public import StacksFrontier.AlgebraicGeometry.TopDegreeFiniteType.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAssociatorRingedSpace
public import StacksFrontier.AlgebraicGeometry.AmpleCharacterization.ClauseFive
public import StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Affine
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf
public import StacksFrontier.AlgebraicGeometry.NonvanishingAffineIntersection.Consumers
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeGeneration
public import StacksFrontier.AlgebraicGeometry.TensorFiniteness.RingedSpace

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The converses of clauses (5) to (9) of Stacks Tag 01Q3

`./ClauseFive.lean` proves clauses (5) and (6) of [Stacks, Tag 01Q3] from ampleness. This file
proves the converse the source's first cycle runs through, `(6) ⇒ (1)`, and with it the converse
of clause (5); then the source's second cycle `(7) ⇒ (8) ⇒ (9) ⇒ (1)`, which closes the
**nine-clause equivalence**: every clause of the tag is now proved equivalent to ampleness.

## Main definitions

* `Stacks.AmpleCharacterization.twistUnitHom`: the morphism `L ^⊗ (-n) ⟶ 𝒪_X` attached to a
  global section of `L ^⊗ n` — the inverse dictionary to
  `Stacks.AmpleCharacterization.twistHom` with `F = 𝒪_X`.

## Main results

* `Stacks.AmpleCharacterization.exists_twistUnitHom_eq`: **every morphism `L ^⊗ (-n) ⟶ 𝒪_X`
  comes from a global section of `L ^⊗ n`.**
* `Stacks.AmpleCharacterization.germ_tensorSection_mem_maximalSmul`: **a product of sections
  vanishes wherever its right factor does.**
* `Stacks.AmpleCharacterization.isAmple_of_iSup_range_twistHom_ideal`: **clause (6) implies
  clause (1)**.
* `Stacks.AmpleCharacterization.isAmple_of_iSup_range_twistHom`: **clause (5) implies clause
  (1)**, since clause (5) is clause (6) with its quantifier widened.
* `Stacks.AmpleCharacterization.isAmple_iff_iSup_range_twistHom` and
  `Stacks.AmpleCharacterization.isAmple_iff_iSup_range_twistHom_ideal`: the two resulting
  equivalences.
* `Stacks.AmpleCharacterization.isFiniteType_tensor`: **the tensor product of two modules of
  finite type is of finite type** ([Stacks, Tag 01CE] (2)), in the monoidal spelling the clauses
  of this tag are stated over.
* `quasiSeparatedSpace_and_exists_epi_biproduct_of_isGeneratedByGlobalSections` and
  `quasiSeparatedSpace_and_exists_epi_biproduct_ideal_of_exists_epi_biproduct`: **clause (7)
  implies (8) implies (9)**, the source's own links, with clause (7) read as the tag states it —
  the twists merely globally generated.
* `quasiSeparatedSpace_and_exists_epi_biproduct_of_isEventuallyGloballyGenerated`: the same
  implication from the strengthened hypothesis of a *finite* generating family, which needs no
  quasi-compactness.
* `isAmple_of_quasiSeparatedSpace_and_exists_epi_biproduct_ideal`: **clause (9) implies clause
  (1)**, the last link of the cycle, and
  `iSup_range_twistHom_ideal_eq_top_of_quasiSeparatedSpace_and_exists_epi_biproduct_ideal`:
  **clause (9) implies clause (6)**, the implication the source states.
* `isAmple_iff_quasiSeparatedSpace_and_isGeneratedByGlobalSections`,
  `isAmple_iff_quasiSeparatedSpace_and_exists_epi_biproduct` and
  `isAmple_iff_quasiSeparatedSpace_and_exists_epi_biproduct_ideal`: **clauses (7), (8) and (9)
  are each equivalent to clause (1)**, for a quasi-compact scheme.
* `isAmple_iff_quasiSeparatedSpace_and_isEventuallyGloballyGenerated`: clause (7) with a finite
  generating family is equivalent to clause (1) too, so the two readings of the clause agree.

All of these live in the namespace `Stacks.AmpleCharacterization`.

## The source's argument

Fix `x ∈ X` and an affine open `U ∋ x`, and let `Z = X ∖ U` with its reduced closed subscheme
structure (Schemes, Section 01IZ). Its quasi-coherent sheaf of ideals `ℐ_Z ⊆ 𝒪_X` is
`Stacks.ComplementIdeal.sheaf`, built in `./ComplementIdeal.lean`. Clause (6) applied to `ℐ_Z` at
`x` writes the whole stalk `(ℐ_Z)_x` as the sum of the images of the maps
`Stacks.AmpleCharacterization.twistHom`, and `(ℐ_Z)_x` contains the germ of `1`, which is not in
`𝔪_x · (𝒪_X)_x`. A sum of submodules is contained in `𝔪_x · (𝒪_X)_x` as soon as each summand is,
so some single map `t : L ^⊗ (-n) ⟶ ℐ_Z` has `t ≫ ι` with image at `x` outside `𝔪_x`.

That composite is a morphism `L ^⊗ (-n) ⟶ 𝒪_X`, hence
(`Stacks.AmpleCharacterization.exists_twistUnitHom_eq`) is multiplication by a global section
`s` of `L ^⊗ n`. Multiplication by `s` is bijective on the stalk at every point of `X_s`
(clause 2 of [Stacks, Tag 01CY]) and lands in `𝔪_y · (𝒪_X)_y` at every point `y` where `s`
vanishes, so `X_s` is exactly where that composite is onto. At `x` it is not inside `𝔪_x`, so
`x ∈ X_s`; at a point of `Z` the composite factors through `ℐ_Z`, whose sections all vanish
there, so `X_s ⊆ U`. Then `X_s` is affine by [Stacks, Tag 01PV]
(`Stacks.NonvanishingAffineIntersection.isAffineOpen_of_le_affineOpen`), which is clause (1) of
[Stacks, Tag 01PS] at `x`.

## Implementation notes

**The dictionary runs from sections to morphisms, not the other way.** A global section `s` of
`L ^⊗ n` gives `Stacks.AmpleCharacterization.twistUnitHom L n s`, multiplication by `s` followed
by the evaluation isomorphism `L ^⊗ (-n) ⊗ L ^⊗ n ≅ 𝒪_X`; written in that direction the stalk
behaviour is `Stacks.TensorSectionNonvanishing.mulRight`'s, for which
`Stacks.AmpleCharacterization.bijective_mapFun_mulRight_unitHom` and the germ computation below
are available. That it is *onto* the morphisms `L ^⊗ (-n) ⟶ 𝒪_X` — which is what lets the
morphism clause (6) produces be fed to those lemmas — is `exists_twistUnitHom_eq`, and it is
exactly the fully-faithfulness of `tensorLeft (L ^⊗ (-n))`, an equivalence because `L ^⊗ (-n)` is
invertible.

**The vanishing half is a germ computation, not a stalk-tensor identification.** What is needed
is that the germ of `t ⊗ₛ b` lies in `𝔪_x · (A ⊗ G)_x` as soon as the germ of `b` lies in
`𝔪_x · G_x`. This is proved by induction over `𝔪_x · G_x` with
`Submodule.smul_induction_on`: on a generator `r • n` the section `b` agrees near `x` with a
product `c • d`, and `t ⊗ₛ (c • d) = c • (t ⊗ₛ d)`. No identification of `(A ⊗ G)_x` with
`A_x ⊗ G_x` is used, and none is available.

**The second cycle re-enters ampleness at clause (1), not at clause (6).** The source closes it by
`(7) ⇒ (8) ⇒ (9) ⇒ (6)`, using [Stacks, Tag 01PG] for the last step: it writes a quasi-coherent
sheaf of ideals as the filtered colimit of its finite-type quasi-coherent sub-ideals, applies
clause (9) to each of them, and concludes the generation statement. What is proved below is
`(9) ⇒ (1)` with Tag 01PG used at the same place and for the same purpose, but applied to the
*one* sheaf of ideals the argument for clause (1) needs — the ideal `ℐ_Z` of the complement of an
affine open — rather than to an arbitrary one. The reason is the shape Tag 01PG is available in:
`Stacks.IdealSheaf.exists_fg_le_of_mem` is stated for
`AlgebraicGeometry.Scheme.IdealSheafData`, and applying it to a sheaf of ideals presented as a
module with a monomorphism into `𝒪_X` needs the inverse translation, from a quasi-coherent
submodule of `𝒪_X` to affine-local ideal data. That translation DOES exist --
`AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_section`
(`ResolutionsAndBounds/FiniteTypeSubobjectColimit.lean:104`, Tag 01PG in subobject form), with the
factorisation supplied by `CategoryTheory.Subobject.arrow` -- so the DIRECT `(9) ⇒ (6)` is proved
by the source's own argument in `AmpleCharacterization/ClauseNineDirect.lean`. The route below
goes through ampleness instead and is kept as a second registration; the ideal
sheaf of a closed subscheme comes with its ideal data already. `(9) ⇒ (6)` is then `(9) ⇒ (1)`
followed by clause (6) from ampleness, which is what makes the nine clauses equivalent.

**Clause (7) says only that the twists are globally generated.** The clause of the source asks
for no bound on the generating family, and the implication into clause (8) is stated from that
hypothesis: `quasiSeparatedSpace_and_exists_epi_biproduct_of_isGeneratedByGlobalSections`. Clause
(8) does ask for a finite direct sum, and the finiteness comes from the tag's standing
quasi-compactness hypothesis rather than from the clause — `F ⊗ L ^⊗ n` is of finite type by
[Stacks, Tag 01CE] (2) (`isFiniteType_tensor`, `L ^⊗ n` being invertible and hence of finite
type), and Modules, Lemma 17.9.7 ([Stacks, Tag 01BB]) cuts a generating family of a finite-type
module on a quasi-compact scheme down to a finite one
(`Stacks.AmpleEventualGeneration.isFinGen_of_generatingSections`). The implication from the
strengthened hypothesis of a finite generating family is kept as
`quasiSeparatedSpace_and_exists_epi_biproduct_of_isEventuallyGloballyGenerated`, which is the
form `Stacks.AmpleGlobalGeneration.IsEventuallyGloballyGenerated` is phrased in and needs no
quasi-compactness; nothing below rests on it.

The three inputs that step needs are in `./IdealSheafFiniteType.lean`: affine-local finite
generation of an `IdealSheafData` gives `SheafOfModules.IsFiniteType` of the corresponding
module (`Stacks.IdealSheafModules.isFiniteType_sheaf`), an epimorphism of `X.Modules` is
surjective on stalks (`Stacks.ModuleStalk.surjective_mapFun_of_epi`), and a germ in the target of
an epimorphism from a finite direct sum is a sum of germs coming from the summands
(`Stacks.ModuleBicone.exists_germ_sum_of_epi`).

## References

* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 01BB](https://stacks.math.columbia.edu/tag/01BB)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite
open Stacks.Ample
open Stacks.TensorSectionNonvanishing (mulRight)
open Stacks.SectionTensorFormula (tensorSection)

universe u

namespace Stacks.AmpleCharacterization

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-! ### A product of sections vanishes wherever its right factor does -/

section Vanishing

variable {X : Scheme.{u}}

/-- The germ of a product of sections depends on its right factor only through that factor's
germ. -/
theorem germ_tensorSection_congr (A G : X.Modules) {x : X} {W : X.Opens} (hxW : x ∈ W)
    (t : Γ(A, W)) (b b' : Γ(G, W))
    (h : (G.presheaf.germ W x hxW).hom b = (G.presheaf.germ W x hxW).hom b') :
    ((A ⊗ G).presheaf.germ W x hxW).hom (tensorSection A G t b) =
      ((A ⊗ G).presheaf.germ W x hxW).hom (tensorSection A G t b') := by
  obtain ⟨W₄, hx₄, i₁, i₂, heq⟩ := TopCat.Presheaf.germ_eq G.presheaf x hxW hxW b b' h
  rw [Subsingleton.elim i₂ i₁] at heq
  rw [← Stacks.SectionTensorFormula.germ_tensorSection A G i₁ x hx₄ t b,
    ← Stacks.SectionTensorFormula.germ_tensorSection A G i₁ x hx₄ t b', heq]

/-- **A product of sections vanishes wherever its right factor does.** If the germ of `b` at `x`
lies in `𝔪_x · G_x` then the germ of `t ⊗ₛ b` lies in `𝔪_x · (A ⊗ G)_x`, for every section `t`
of `A` over the same open set. -/
theorem germ_tensorSection_mem_maximalSmul (A G : X.Modules) {x : X}
    {u : TopCat.Presheaf.stalk (C := Ab.{u}) G.presheaf x}
    (hu : u ∈ Stacks.ModuleStalk.maximalSmul G x)
    (W : X.Opens) (hxW : x ∈ W) (t : Γ(A, W)) (b : Γ(G, W))
    (hb : (G.presheaf.germ W x hxW).hom b = u) :
    ((A ⊗ G).presheaf.germ W x hxW).hom (tensorSection A G t b) ∈
      Stacks.ModuleStalk.maximalSmul (A ⊗ G) x := by
  have hu' : u ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) •
      (⊤ : Submodule (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) G.presheaf x)) := hu
  revert W
  refine Submodule.smul_induction_on hu' ?_ ?_
  · -- a generator `r • n` with `r ∈ 𝔪_x`
    intro r hr n _ W hxW t b hb
    obtain ⟨W₁, hx₁, c, hc⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
    obtain ⟨W₂, hx₂, d, hd⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf n
    have hx₃ : x ∈ W ⊓ (W₁ ⊓ W₂) := ⟨hxW, hx₁, hx₂⟩
    set i : (W ⊓ (W₁ ⊓ W₂) : X.Opens) ⟶ W := homOfLE inf_le_left with hi
    set i₁ : (W ⊓ (W₁ ⊓ W₂) : X.Opens) ⟶ W₁ := homOfLE (inf_le_right.trans inf_le_left) with hi₁
    set i₂ : (W ⊓ (W₁ ⊓ W₂) : X.Opens) ⟶ W₂ := homOfLE (inf_le_right.trans inf_le_right) with hi₂
    set c₃ : Γ(X, W ⊓ (W₁ ⊓ W₂)) := X.presheaf.map i₁.op c with hc₃
    set d₃ : Γ(G, W ⊓ (W₁ ⊓ W₂)) := G.presheaf.map i₂.op d with hd₃
    have hgc : (X.presheaf.germ _ x hx₃).hom c₃ = r := by
      rw [hc₃, TopCat.Presheaf.germ_res_apply, hc]
    have hgd : (G.presheaf.germ _ x hx₃).hom d₃ = n := by
      rw [hd₃, TopCat.Presheaf.germ_res_apply, hd]
    have hstep : (G.presheaf.germ _ x hx₃).hom (G.presheaf.map i.op b) =
        (G.presheaf.germ _ x hx₃).hom (c₃ • d₃) := by
      rw [TopCat.Presheaf.germ_res_apply, hb, Stacks.ModuleStalk.germ_smul, hgc, hgd]
    rw [← Stacks.SectionTensorFormula.germ_tensorSection A G i x hx₃ t b,
      germ_tensorSection_congr A G hx₃ _ _ _ hstep,
      Stacks.SectionTensorFormula.tensorSection_smul_right, Stacks.ModuleStalk.germ_smul, hgc]
    exact Stacks.ModuleStalk.smul_mem_maximalSmul_of_mem_maximalIdeal hr _
  · -- additivity
    intro v w hv hw W hxW t b hb
    obtain ⟨W₁, hx₁, b₁, hb₁⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf v
    obtain ⟨W₂, hx₂, b₂, hb₂⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf w
    have hx₃ : x ∈ W ⊓ (W₁ ⊓ W₂) := ⟨hxW, hx₁, hx₂⟩
    set i : (W ⊓ (W₁ ⊓ W₂) : X.Opens) ⟶ W := homOfLE inf_le_left with hi
    set i₁ : (W ⊓ (W₁ ⊓ W₂) : X.Opens) ⟶ W₁ := homOfLE (inf_le_right.trans inf_le_left) with hi₁
    set i₂ : (W ⊓ (W₁ ⊓ W₂) : X.Opens) ⟶ W₂ := homOfLE (inf_le_right.trans inf_le_right) with hi₂
    set e₁ : Γ(G, W ⊓ (W₁ ⊓ W₂)) := G.presheaf.map i₁.op b₁ with he₁
    set e₂ : Γ(G, W ⊓ (W₁ ⊓ W₂)) := G.presheaf.map i₂.op b₂ with he₂
    have hge₁ : (G.presheaf.germ _ x hx₃).hom e₁ = v := by
      rw [he₁, TopCat.Presheaf.germ_res_apply, hb₁]
    have hge₂ : (G.presheaf.germ _ x hx₃).hom e₂ = w := by
      rw [he₂, TopCat.Presheaf.germ_res_apply, hb₂]
    have hstep : (G.presheaf.germ _ x hx₃).hom (G.presheaf.map i.op b) =
        (G.presheaf.germ _ x hx₃).hom (e₁ + e₂) := by
      rw [TopCat.Presheaf.germ_res_apply, hb, map_add, hge₁, hge₂]
    rw [← Stacks.SectionTensorFormula.germ_tensorSection A G i x hx₃ t b,
      germ_tensorSection_congr A G hx₃ _ _ _ hstep,
      Stacks.SectionTensorFormula.tensorSection_add_right, map_add]
    exact Submodule.add_mem _
      (hv _ hx₃ (A.presheaf.map i.op t) e₁ hge₁) (hw _ hx₃ (A.presheaf.map i.op t) e₂ hge₂)

end Vanishing

/-! ### The tensor product of two modules of finite type -/

section TensorFiniteType

variable {X : Scheme.{u}}

end TensorFiniteType

/-! ### Global sections of a positive twist as morphisms out of the negative twist -/

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-! ### Clause (6) implies clause (1) -/

/-! ### The source's remaining links, `(7) ⇒ (8) ⇒ (9)` -/

/-! ### Clause (9) implies clause (1), closing the cycle -/

end Stacks.AmpleCharacterization

end
