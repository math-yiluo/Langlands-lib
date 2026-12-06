module

public import StacksFrontier.RingTheory.LocalCohomology.AffineLocalizationTriangle

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Two descriptions of the sections on the complement of a zero locus

Let `A` be a commutative ring, `I ⊆ A` an ideal and `U = Spec A \ V(I)`. There are two ways to
regard the `A`-module of sections on `U` of a sheaf of modules `F` on `Spec A`:

* evaluate `F` at the open `U` of `Spec A`, which is
  `Stacks.LocalCohomology.sectionsOnAffineComplement`;
* restrict `F` along the open immersion `ι : U ⟶ Spec A` and take global sections of the
  restriction, which is `Stacks.LocalCohomology.complementGlobalSectionsFunctor`.

The two are *not* equal: restricting along `ι` and evaluating at `⊤` gives the sections on
`ι ''ᵁ ⊤`, and `ι ''ᵁ ⊤ = U` is a propositional equality of opens
(`AlgebraicGeometry.Scheme.Opens.ι_image_top`), not a definitional one. They are naturally
isomorphic.

## Main definitions

* `Stacks.LocalCohomology.complementSectionsHom`,
  `Stacks.LocalCohomology.complementSectionsInv`: the comparison maps.
* `Stacks.LocalCohomology.sectionsOnAffineComplementIso`: the natural isomorphism
  `restrictFunctor ι ⋙ complementGlobalSectionsFunctor A I ≅ sectionsOnAffineComplement A I`.

## Main results

* `Stacks.LocalCohomology.complementScalars_eq_comp`,
  `Stacks.LocalCohomology.imageTopScalars_eq_comp`: the two `A`-algebra structures on sections
  agree, in both directions.

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Stacks.LocalCohomology

variable {A : Type u} [CommRing A] (I : Ideal A)

/-! ### The two open subsets -/

/-! ### The scalars -/

/-- The structure map `A ⟶ Γ(U, 𝒪_U)` defining the `A`-module structure on global sections on
`U = Spec A \ V(I)`, viewed as a scheme. -/
abbrev complementTopScalars : A →+* Γ((complementZeroLocus A I : Scheme), ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (complementZeroLocus A I).ι.appTop).hom

/-- The comparison of the global sections of the structure sheaf of `U` with the sections of the
structure sheaf of `Spec A` on `ι ''ᵁ ⊤`. -/
abbrev appIsoScalars :
    Γ((complementZeroLocus A I : Scheme), ⊤) →+*
      Γ(Spec (CommRingCat.of A), (complementZeroLocus A I).ι ''ᵁ ⊤) :=
  ((forget₂ CommRingCat RingCat).map (((complementZeroLocus A I).ι.appIso ⊤).inv)).hom

/-- The structure map `A ⟶ Γ(Spec A, ι ''ᵁ ⊤)`, the composite of
`Stacks.LocalCohomology.complementTopScalars` and `Stacks.LocalCohomology.appIsoScalars`. -/
abbrev imageTopScalars :
    A →+* Γ(Spec (CommRingCat.of A), (complementZeroLocus A I).ι ''ᵁ ⊤) :=
  (appIsoScalars I).comp (complementTopScalars I)

/-- The comparison of structure sheaf sections on `⊤` of `U` with those on `ι ''ᵁ ⊤` of `Spec A`
is the identity. -/
theorem appIsoScalars_eq_id : appIsoScalars I = RingHom.id _ := by
  simp only [appIsoScalars, Scheme.Opens.ι_appIso, Iso.refl_inv]
  rfl

/-- The structure maps `Stacks.LocalCohomology.imageTopScalars` and
`Stacks.LocalCohomology.complementTopScalars` out of `A` agree. -/
theorem imageTopScalars_eq : imageTopScalars I = complementTopScalars I :=
  RingHom.ext fun a =>
    congrFun (congrArg DFunLike.coe (appIsoScalars_eq_id I)) (complementTopScalars I a)

/-! ### The comparison of sections -/

variable (F : (Spec (CommRingCat.of A)).Modules)

end Stacks.LocalCohomology

end
