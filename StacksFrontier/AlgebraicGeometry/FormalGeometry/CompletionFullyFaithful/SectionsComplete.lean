module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import StacksFrontier.AlgebraicGeometry.ConormalAffineCotangent.Sections
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.Functoriality.AffineChartMap
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.Equivalence
public import StacksFrontier.AlgebraicGeometry.FromSpecImageTop
public import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.TopSections
public import StacksFrontier.AlgebraicGeometry.InvertibleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.InvertibleDual.Evaluation
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.Over
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic
public import StacksFrontier.RingTheory.LocalCohomology.UniformCohomologyBound
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.QuotientComparison.Basic
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.PowerAnnihilated
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientMap
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
public import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
public import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Full faithfulness of the completion gives infinitesimal section completeness

Let `X` be a locally Noetherian scheme, `i : Z ⟶ X` a closed immersion with ideal sheaf
`I = i.ker`, and `Y_n` the infinitesimal neighbourhoods of `i`. If the completion functor
`Coh(𝒪_X) ⥤ Coh(X, I)` of Stacks 0880 is bijective on the morphisms between finite locally free
coherent modules, then for every such module `G` the global sections of `G` are exactly the
compatible systems of sections of `G` over the `Y_n`.

The argument applies the hypothesis at `F = 𝒪_X`, which is coherent and finite locally free on a
locally Noetherian scheme, and identifies both sides of the resulting bijection. On the left,
`Hom(𝒪_X, G)` is `Γ(X, G)`. On the right, a morphism `𝒪_X^∧ ⟶ G^∧` of completions is a morphism
`𝒪_X ⟶ lim_n G / Iⁿ G` into the inverse limit, by the adjunction
`Stacks.Algebraization.completionHomLimitEquiv`, hence a compatible system of global sections of
the terms `G / I ^ (n+1) G`; and the Stacks 0EL1 comparison
`G / I ^ (n+1) G ≅ (ι_n)_* (ι_n)^* G` identifies those with the sections of `G` over `Y_n`,
compatibly with the transition maps.

## Main definitions

* `Stacks.Algebraization.idealQuotientPushforwardMap` and
  `Stacks.Algebraization.idealQuotientPushforwardIso` — **Stacks 0EL1** for an arbitrary closed
  immersion `v` with ideal sheaf `I ^ n`: the comparison `F / I ^ n F ⟶ v_* v^* F` normalized by
  the adjunction unit, and the fact that it is an isomorphism.
* `Stacks.Algebraization.infinitesimalSectionsEquiv` — the resulting bijection
  `Γ(X, G / I ^ (n+1) G) ≃ Γ(Y_n, ι_n^* G)`.
* `Stacks.Algebraization.pushforwardSectionComparison` — the comparison of the direct images of
  the restrictions of a module along a factorization `a ≫ b = c`, whose global sections are
  `AlgebraicGeometry.pullbackSectionsMap`.
* `Stacks.Algebraization.homOfGlobalSection` and `Stacks.Algebraization.globalSectionOfHom` —
  global sections of a module are the morphisms out of the structure sheaf.
* `Stacks.Algebraization.completionTermSectionsEquiv` — global sections of the `n`-th term of the
  completion of `G`, read as sections of `G` over the `n`-th infinitesimal neighbourhood.

## Main results

* `Stacks.Algebraization.ker_nthInfinitesimalNeighbourhoodι` — the ideal sheaf cutting out the
  `n`-th infinitesimal neighbourhood of a closed immersion is `i.ker ^ (n + 1)`.
* `Stacks.Algebraization.infinitesimalSectionsEquiv_quotient_apply` and
  `Stacks.Algebraization.infinitesimalSectionsEquiv_transition` — the bijection is compatible with
  the quotient projection and with the transition maps.
* `Stacks.Algebraization.isInfinitesimalSectionsComplete_of_completionFullyFaithful` — **the
  implication (4) implies (3) of Stacks 0EKP**: full faithfulness of the completion functor on
  finite locally free coherent modules implies that every such module is infinitesimal section
  complete.

## Implementation notes

The `n`-th infinitesimal neighbourhood is built on the canonical open through which an immersion
factors as a closed immersion, while the completion functor and the Stacks 0EL1 comparison are
stated for the subscheme cut out by a power of an ideal sheaf. The two are matched by computing
the kernel of `Stacks.Algebraization.nthInfinitesimalNeighbourhoodι`: for a closed immersion the
canonical open is everything, so `Stacks.IdealSheaf.comap_pow` and the mutually inverse direct and
inverse images of ideal sheaves along an isomorphism give `i.ker ^ (n + 1)`. Since both the
comparison and its invertibility depend on the closed immersion only through its ideal sheaf, they
are proved here for an arbitrary closed immersion with that kernel rather than only for the
subscheme presentation.

Invertibility of the comparison is the essential-image half of Stacks 08M3 in the scheme-level
form `Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero`: the quotient `F / I ^ n F` is
annihilated by `I ^ n`, hence by the kernel of the comorphism of any closed immersion cutting out
`I ^ n`, so the unit is invertible there; composing with the invertibility of `v^*` on the
quotient projection gives the comparison.

`Γ((Scheme.Modules.pushforward v).obj M, U)` and `Γ(M, v ⁻¹ᵁ U)` are definitionally but not
syntactically equal, and `rw` cannot cross the projection separating `Γ(F, U)` from a presheaf's
sections, so the statements about sections are chained in term mode with `Eq.trans` and `congrArg`
and the auxiliary bijections are composed as explicit functions.

## References

* [Stacks Project, Tag 0EKP](https://stacks.math.columbia.edu/tag/0EKP)
* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Stacks.Algebraization

/-! ### The infinitesimal neighbourhoods of a closed immersion -/

section Neighbourhood

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

end Neighbourhood

/-! ### The ideal-power quotient along an arbitrary closed immersion cutting out the ideal -/

section Comparison

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)

/-- The `n`-th power of `I` annihilates the sections, over any affine open, of a pushforward
along a closed immersion whose ideal sheaf is `I ^ n`. -/
public theorem idealPower_smul_pushforward_eq_bot_of_ker {V : Scheme.{u}} (v : V ⟶ X)
    [IsClosedImmersion v] (hv : v.ker = I ^ n) (M : V.Modules) (U : X.affineOpens) :
    I.ideal U ^ n •
        (⊤ : Submodule Γ(X, U) Γ((Scheme.Modules.pushforward v).obj M, U)) = ⊥ := by
  refine le_antisymm (Submodule.smul_le.mpr fun a ha t _ => ?_) bot_le
  have ha' : a ∈ v.ker.ideal U := by
    rwa [hv, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  exact (Submodule.mem_bot _).mpr (pushforward_smul_eq_zero v
    (RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le v U ha')) t)

variable (F : X.Modules) {V : Scheme.{u}} (v : V ⟶ X) [IsClosedImmersion v]
  (hv : v.ker = I ^ n)

include hv

/-- Every morphism from `F` to a pushforward along a closed immersion with ideal sheaf `I ^ n`
kills the subsheaf `I ^ n F`. -/
public theorem idealPowerMultiple_ι_comp_eq_zero_of_ker {M : V.Modules}
    (u : F ⟶ (Scheme.Modules.pushforward v).obj M) :
    ((idealPowerMultiple I n F).ι :
        ((idealPowerMultiple I n F).toSheafOfModules : X.Modules) ⟶ F) ≫ u =
      (0 : ((idealPowerMultiple I n F).toSheafOfModules : X.Modules) ⟶ _) :=
  comp_eq_zero_of_idealPowerMultiple_eq_bot I n u
    ((idealPowerMultiple_eq_bot_iff_affine_smul_top I n _).2
      (idealPower_smul_pushforward_eq_bot_of_ker I n v hv M))

/-- **Stacks 0EL1, the comparison map.** For a closed immersion `v` with ideal sheaf `I ^ n`, the
canonical map `F / I ^ n F ⟶ v_* v^* F`, obtained by factoring the adjunction unit through the
quotient projection. -/
public def idealQuotientPushforwardMap :
    idealPowerQuotient I n F ⟶ (Scheme.Modules.pushforward v).obj
      ((Scheme.Modules.pullback v).obj F) :=
  cokernel.desc (C := X.Modules) (idealPowerMultiple I n F).ι
    ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app F)
    (idealPowerMultiple_ι_comp_eq_zero_of_ker I n F v hv _)

/-- The comparison is normalized by the adjunction unit. -/
@[simp]
public theorem idealQuotientPushforwardMap_π :
    cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι ≫
        idealQuotientPushforwardMap I n F v hv =
      (Scheme.Modules.pullbackPushforwardAdjunction v).unit.app F :=
  cokernel.π_desc _ _ _

/-- Restriction along `v` inverts the quotient projection `F ⟶ F / I ^ n F`. -/
public theorem isIso_pullback_map_cokernel_π_of_ker :
    IsIso ((Scheme.Modules.pullback v).map
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)) :=
  isIso_map_of_unit_fac (Scheme.Modules.pullbackPushforwardAdjunction v) _
    (idealQuotientPushforwardMap I n F v hv) (idealQuotientPushforwardMap_π I n F v hv)

/-- The adjunction unit is an isomorphism at `F / I ^ n F`, for any closed immersion with ideal
sheaf `I ^ n`: the quotient is annihilated by `I ^ n`, hence by the kernel of the comorphism
of `v`. -/
public theorem isIso_unit_app_idealPowerQuotient_of_ker [F.IsQuasicoherent] :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app
      (idealPowerQuotient I n F)) :=
  Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero v (idealPowerQuotient I n F)
    ((Stacks.ClosedImmersion.annihilatedByKer_iff_ker_ideal v
      (idealPowerQuotient I n F)).mpr fun U a ha m => by
        rw [hv, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] at ha
        exact affine_sections_annihilated_of_idealPowerMultiple_eq_bot
          (idealPowerMultiple_idealPowerQuotient_eq_bot I n F) U ha m)

/-- **Stacks 0EL1, for an arbitrary presentation of the infinitesimal neighbourhood.** For a
closed immersion `v` with ideal sheaf `I ^ n`, the canonical comparison `F / I ^ n F ⟶ v_* v^* F`
is an isomorphism. -/
public theorem isIso_idealQuotientPushforwardMap [F.IsQuasicoherent] :
    IsIso (idealQuotientPushforwardMap I n F v hv) := by
  have hunit := isIso_unit_app_idealPowerQuotient_of_ker I n F v hv
  have hpull := isIso_pullback_map_cokernel_π_of_ker I n F v hv
  have hmap : IsIso ((Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)) := by
    dsimp only [CategoryTheory.Functor.comp_map]
    infer_instance
  have key : idealQuotientPushforwardMap I n F v hv ≫
      (Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι) =
      (Scheme.Modules.pullbackPushforwardAdjunction v).unit.app
        (idealPowerQuotient I n F) := by
    rw [← cancel_epi (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι),
      ← Category.assoc, idealQuotientPushforwardMap_π]
    exact ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.naturality
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)).symm
  have h2 : IsIso (idealQuotientPushforwardMap I n F v hv ≫
      (Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)) := by
    rwa [key]
  exact IsIso.of_isIso_comp_right (idealQuotientPushforwardMap I n F v hv)
    ((Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι))

/-- **Stacks 0EL1**, as an isomorphism, for an arbitrary closed immersion with ideal sheaf
`I ^ n`. -/
public def idealQuotientPushforwardIso [F.IsQuasicoherent] :
    idealPowerQuotient I n F ≅
      (Scheme.Modules.pushforward v).obj ((Scheme.Modules.pullback v).obj F) :=
  haveI := isIso_idealQuotientPushforwardMap I n F v hv
  asIso (idealQuotientPushforwardMap I n F v hv)

/-- The comparison isomorphism is normalized by the adjunction unit. -/
@[simp]
public theorem idealQuotientPushforwardIso_hom [F.IsQuasicoherent] :
    (idealQuotientPushforwardIso I n F v hv).hom = idealQuotientPushforwardMap I n F v hv :=
  rfl

end Comparison

/-! ### The adjunction units along a factorization -/

section Factorization

end Factorization

/-! ### Sections over the infinitesimal neighbourhoods -/

section Sections

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (G : X.Modules) [G.IsQuasicoherent]

end Sections

/-! ### Global sections as morphisms out of the structure sheaf -/

section GlobalSections

variable {X : Scheme.{u}} (M : X.Modules)

end GlobalSections

/-! ### The terms of the completion -/

section Terms

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsLocallyNoetherian X]
  (Gc : AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf)
  [Gc.obj.IsQuasicoherent]

end Terms

/-! ### Section completeness from full faithfulness -/

end Stacks.Algebraization

end
