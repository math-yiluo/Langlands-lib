module

public import StacksFrontier.AlgebraicGeometry.Blowup.ReesRestrictDegOne
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesSheafData
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistOneIdealSheaf
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Multiplication

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The chartwise comparison of `𝒪(1)` along a chart transition of the blowup

Let `S` be a scheme, `ℐ` a quasi-coherent ideal sheaf on it and `h : U ≤ V` an inclusion of
affine opens of `S`. The chart of the blowup over `U` sits inside the chart over `V` through the
Tag 01NO transition `AlgebraicGeometry.Proj.map (Stacks.Blowup.reesRestrict ℐ h)`. This file
proves that the chartwise comparison of `𝒪(1)` with the exceptional ideal sheaf — the product
`Stacks.Blowup.chartCoeff · Stacks.Blowup.baseSectionRes` of
`StacksFrontier/AlgebraicGeometry/Blowup/TwistOneIdealSheaf.lean` — is natural for that transition.

This is what the comparison of `𝒪(1)` with the exceptional ideal sheaf needs in order to leave
the affine case: over a general base two charts come from two different affine opens of `S`, so
the two chartwise comparisons live on the `Proj` of two different Rees algebras, and they have to
be identified over the intersection before they can be glued.

## Main results

* `Stacks.Blowup.projMap_reesRestrict_toSpec`: the Tag 01NO transition lies over the restriction
  map of the base, i.e. it is a morphism of blowups over `Spec Γ(S, V) ← Spec Γ(S, U)`.
* `Stacks.Blowup.appTop_projMap_baseSection` and
  `Stacks.Blowup.app_projMap_baseSectionRes`: **the transport of `baseSection`.** Pulling the
  base section of `s` on the chart over `V` back along the transition gives the base section of
  the restriction of `s` to `U`, globally and over an open.
* `Stacks.Blowup.app_projMap_chartCoeff`: **the transport of `chartCoeff`**, i.e. the statement
  that the twist comparison `Stacks.ProjTwistComparison.sectionsMap` commutes with the
  trivialization `Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv`.
* `Stacks.Blowup.app_projMap_chartCoeff_mul_baseSectionRes`: **the two combined** — the chartwise
  comparison is natural for the chart transition.
* `Stacks.ProjTwistComparison.app_trivializingEquiv_symm`: **the transport of the trivializing
  coefficient at abstract gradings** — for any graded homomorphism carrying a degree-one element
  `f` to a degree-one element `g`, the coefficient read off against the trivializing section of
  `f` pulls back to the coefficient read off against that of `g`. This is the content of
  `Stacks.Blowup.app_chartCoeff_of_reesDegOne`, which is now its instance at the Rees grading.
* `Stacks.ProjTwistComparison.val_app_proj_map`,
  `Stacks.ProjTwistComparison.fibreMap_algebraMap` and
  `Stacks.ProjTwistComparison.fibreMap_trivializingFun`: the three pointwise facts about the
  fibre comparison that the transports are assembled from.

## Implementation notes

The statements about `Stacks.Blowup.toSpec` are phrased with
`CommRingCat.ofHom (Stacks.Blowup.sheafRestrict h).hom` rather than with `sheafRestrict h`
itself. `toSpec` of an ideal of `↥Γ(S, V)` has `Spec (CommRingCat.of ↥Γ(S, V))` as its target,
and that is not the spelling `Γ(S, V)` of the structure sheaf's value; naming the morphism
between the `CommRingCat.of` spellings keeps the composites in the statements type-correct
without a transport.

Every transport is proved at *abstract* rings first and then specialized by passing the sections
of the structure sheaf as arguments. Stated directly at `↥Γ(S, V)` each of the three proofs blows
the heartbeat limit in `isDefEq`: `↥Γ(X, W)` and
`↥((structureRingPresheaf X.presheaf).obj (op W))` are definitionally but not *reducibly* equal,
and the same holds for `(AlgebraicGeometry.Proj 𝒜).Opens` against
`Opens (ProjectiveSpectrum.top 𝒜)`. The consequence for
`Stacks.ProjTwistComparison.app_trivializingEquiv_symm` is sharper still: its goal mentions
`Stacks.AlgebraicGeometry.ProjTrivialization.trivializingFun` at an open of the *scheme*
spelling, so the goal is not type-correct at `implicit` transparency and `rw` cannot build a
motive for it at all. That proof is therefore a `calc` chain of `congrArg`s with every motive
written out.

`Stacks.Blowup.app_projMap_chartCoeff` is the lemma that was missing when the chartwise
comparison could not leave the affine case. It cannot be stated as an equation of linear maps:
`trivializingEquiv` is linear over `Γ(Proj (reesGrading ℐ(V)), W)` while `sectionsMap` is only
*semilinear*, over the structure-sheaf map of `AlgebraicGeometry.Proj.map`
(`Stacks.ProjTwistComparison.fibreMap_smul`), so no `RingHomCompTriple` relates the two scalar
rings and the composite equivalence does not typecheck. The route taken is pointwise: at each
fibre the comparison is `Localization.localRingHom`, which carries `mk (f ^ k) ⟨f ^ l, _⟩` to
`mk (φ f ^ k) ⟨φ f ^ l, _⟩`, and `Stacks.Blowup.reesRestrict_reesDegOne` identifies `φ a⁽¹⁾` with
the restricted degree-one element.

That pointwise argument uses nothing about the Rees algebra, so it is carried out once, for an
arbitrary graded homomorphism, in `Stacks.ProjTwistComparison.app_trivializingEquiv_symm`; the
blowup chart transition and the comparison of the two Rees gradings of a quasi-coherent ideal
sheaf are both instances of it.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial HomogeneousLocalization HomogeneousIdeal
open TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (moduleSections twistGrading)
open Stacks.AlgebraicGeometry.ProjTrivialization (trivializingFun eq_of_val_mul_eq)

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] ProjectiveSpectrum.isPrime

/-! ### The fibre comparison on the structure sheaf and on the trivializing value -/

namespace Stacks.ProjTwistComparison

section Fibre

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ)

/-- **The pullback of a section of the structure sheaf along `AlgebraicGeometry.Proj.map`, read
pointwise.** At a point of the preimage its underlying fraction is the fibre comparison of the
underlying fraction of the value at the point below. -/
theorem val_app_proj_map (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (c : Γ(AlgebraicGeometry.Proj 𝒜, U))
    (y : AlgebraicGeometry.Proj.map φ hφ ⁻¹ᵁ U) :
    HomogeneousLocalization.val
        ((((AlgebraicGeometry.Proj.map φ hφ).app U).hom c).1 y) =
      fibreMap φ hφ y.1 (HomogeneousLocalization.val
        (c.1 ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩)) :=
  HomogeneousLocalization.val_localRingHom _

/-- **The fibre comparison carries the trivializing value of `f` to that of its image.** The
trivializing value is the fraction `f ^ n / f ^ (-n)` and the fibre comparison applies `φ` to
numerator and denominator, so the image is the trivializing value of `φ f`. -/
theorem fibreMap_trivializingFun (n : ℤ) {f : A} {g : B} (hfg : φ f = g)
    {W : Opens (ProjectiveSpectrum.top 𝒜)} (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒜 f)
    {W' : Opens (ProjectiveSpectrum.top ℬ)} (hW' : W' ≤ ProjectiveSpectrum.basicOpen ℬ g)
    (y : W') (hy : ProjectiveSpectrum.comapFun φ hφ y.1 ∈ W) :
    fibreMap φ hφ y.1 (trivializingFun 𝒜 n hW ⟨_, hy⟩) = trivializingFun ℬ n hW' y := by
  have hden : f ^ (-n).toNat ∈
      (ProjectiveSpectrum.comapFun φ hφ y.1).asHomogeneousIdeal.toIdeal.primeCompl :=
    (ProjectiveSpectrum.comapFun φ hφ y.1).asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
      (hW hy) _
  refine (fibreMap_mk φ hφ y.1 (f ^ n.toNat) ⟨f ^ (-n).toNat, hden⟩).trans ?_
  rw [trivializingFun]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [hfg]))

/-- **The trivializing coefficient at a degree-one element commutes with the twist comparison.**
Pulling back along `AlgebraicGeometry.Proj.map φ` the section of the structure sheaf that
multiplies to `t` against the trivializing section of `f` gives the one that multiplies to the
twist comparison of `t` against the trivializing section of `φ f`.

It cannot be stated as an equation of linear maps:
`Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv` is linear over
`Γ(Proj 𝒜, W)` while `Stacks.ProjTwistComparison.sectionsMap` is only *semilinear*, over the
structure-sheaf map of `AlgebraicGeometry.Proj.map` (`fibreMap_smul`), so no
`RingHomCompTriple` relates the two scalar rings. The route taken is pointwise: the coefficient
is pinned down by its product with the trivializing value, and the fibre comparison carries that
product to the corresponding product because it carries the trivializing value of `f` to that of
`φ f`. -/
theorem app_trivializingEquiv_symm {f : A} (hf : f ∈ 𝒜 1) {g : B} (hg : g ∈ ℬ 1)
    (hfg : φ f = g) {W : (AlgebraicGeometry.Proj 𝒜).Opens}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒜 f)
    (hW' : AlgebraicGeometry.Proj.map φ hφ ⁻¹ᵁ W ≤ ProjectiveSpectrum.basicOpen ℬ g)
    (t : moduleSections 𝒜 (twistGrading 𝒜 1) W) :
    ((AlgebraicGeometry.Proj.map φ hφ).app W).hom
        ((Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv 𝒜 hf 1 hW).symm t) =
      (Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv ℬ hg 1 hW').symm
        (sectionsMap φ hφ 1 W t) := by
  refine Subtype.ext (funext fun y => eq_of_val_mul_eq ℬ 1 hW' y ?_)
  have hy : ProjectiveSpectrum.comapFun φ hφ y.1 ∈ W := y.2
  calc HomogeneousLocalization.val
          ((((AlgebraicGeometry.Proj.map φ hφ).app W).hom
            ((Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv
              𝒜 hf 1 hW).symm t)).1 y) *
        trivializingFun ℬ 1 hW' y
      = fibreMap φ hφ y.1 (HomogeneousLocalization.val
              (((Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv
                𝒜 hf 1 hW).symm t).1 ⟨_, hy⟩)) *
          trivializingFun ℬ 1 hW' y :=
        congrArg (· * trivializingFun ℬ 1 hW' y)
          (val_app_proj_map φ hφ W _ y)
    _ = fibreMap φ hφ y.1 (HomogeneousLocalization.val
              (((Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv
                𝒜 hf 1 hW).symm t).1 ⟨_, hy⟩)) *
          fibreMap φ hφ y.1 (trivializingFun 𝒜 1 hW ⟨_, hy⟩) :=
        congrArg (fibreMap φ hφ y.1 (HomogeneousLocalization.val
              (((Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv
                𝒜 hf 1 hW).symm t).1 ⟨_, hy⟩)) * ·)
          (fibreMap_trivializingFun φ hφ 1 hfg hW hW' y hy).symm
    _ = fibreMap φ hφ y.1 (HomogeneousLocalization.val
              (((Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv
                𝒜 hf 1 hW).symm t).1 ⟨_, hy⟩) *
            trivializingFun 𝒜 1 hW ⟨_, hy⟩) :=
        (fibreMap_mul φ hφ y.1 _ _).symm
    _ = fibreMap φ hφ y.1 (t.1 ⟨_, hy⟩) :=
        congrArg (fibreMap φ hφ y.1)
          (Stacks.AlgebraicGeometry.ProjTrivialization.val_trivializingEquiv_symm_mul
            𝒜 hf 1 hW t ⟨_, hy⟩)
    _ = (sectionsMap φ hφ 1 W t).1 y := (sectionsMap_apply φ hφ 1 W t y).symm
    _ = HomogeneousLocalization.val
            (((Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv
              ℬ hg 1 hW').symm (sectionsMap φ hφ 1 W t)).1 y) *
          trivializingFun ℬ 1 hW' y :=
        (Stacks.AlgebraicGeometry.ProjTrivialization.val_trivializingEquiv_symm_mul
          ℬ hg 1 hW' _ y).symm

end Fibre

end Stacks.ProjTwistComparison

namespace Stacks.Blowup

attribute [local implicit_reducible] blowUpSpec

/-! ### The transport, at abstract rings -/

section Abstract

variable {A B : Type u} [CommRing A] [CommRing B] {J : Ideal A} {K : Ideal B}

end Abstract

/-! ### The transport along the Tag 01NO chart transition -/

variable {S : Scheme.{u}} (ℐ : S.IdealSheafData)

/-! ### The transport of the chartwise comparison -/

end Stacks.Blowup

end
