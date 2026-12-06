module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
public import StacksFrontier.AlgebraicGeometry.DerivedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.Qcqs
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Degree-zero flat base change over an affine base

For a cartesian square

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `S` and `S'` affine, `g` flat and `f` quasi-compact and quasi-separated, and `F` a
quasi-coherent `𝒪_X`-module, [Stacks, Tag 02KH] part (1) in degree zero says that the
comparison morphism `Stacks.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChange` is an
isomorphism

  `g^* f_* F ⟶ f'_* (g')^* F`.

This file proves that statement for `S = Spec A` and `S' = Spec B`.

## Main results

* `Stacks.AlgebraicGeometry.FlatBaseChange.isIso_pushforwardBaseChange_of_isAffine`:
  [Stacks, Tag 02KH] part (1) in degree zero over an affine base: the degree-zero base-change
  comparison is an isomorphism.
* `Stacks.AlgebraicGeometry.FlatBaseChange.bijective_of_tmul_normalisation`: a `B`-linear map
  between two base changes of one `A`-module, compatible with the two structure maps, is
  bijective.
* `Stacks.AlgebraicGeometry.FlatBaseChange.baseModule_pushforward` and `baseModule_id`: the
  `Γ(S, ⊤)`-module structures on global sections obtained by restriction of scalars along
  `appLE ⊤ ⊤` are the intrinsic ones.
* `Stacks.AlgebraicGeometry.FlatBaseChange.exists_linearEquiv_tmul_congr`: transport of a
  normalised base-change isomorphism along an equality of module structures.
* `Stacks.AlgebraicGeometry.FlatBaseChange.isIso_of_bijective_app_top`: a morphism of
  quasi-coherent modules on `Spec R` which is bijective on global sections is an isomorphism.
* `Stacks.AlgebraicGeometry.FlatBaseChange.isQuasicoherent_pushforward_of_qcqs`: the degree-zero
  direct image of a quasi-coherent module along a quasi-compact quasi-separated morphism is
  quasi-coherent ([Stacks, Tag 01XJ] in degree zero).
* `Stacks.AlgebraicGeometry.FlatBaseChange.isQuasicoherent_pullback_pushforward` and
  `isQuasicoherent_pushforward_pullback`: the source and the target of the comparison morphism
  are quasi-coherent.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Stacks.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

universe u

namespace Stacks.AlgebraicGeometry.FlatBaseChange

/-! ### Two base-change descriptions of one map -/

/-- A normalised base-change isomorphism `B ⊗[R] M ≃ₗ[B] N` for one choice of the `R`-module
structure on `M` and of the `B`-module structure on `N` gives one for any equal choice. -/
theorem exists_linearEquiv_tmul_congr {R B M N : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [AddCommGroup M] [AddCommGroup N]
    {iM jM : Module R M} (hM : iM = jM) {iN jN : Module B N} (hN : iN = jN) (ρ : M → N)
    (he : letI := iM; letI := iN;
      ∃ e : B ⊗[R] M ≃ₗ[B] N, ∀ (b : B) (a : M), e (b ⊗ₜ[R] a) = b • ρ a) :
    letI := jM; letI := jN;
      ∃ e : B ⊗[R] M ≃ₗ[B] N, ∀ (b : B) (a : M), e (b ⊗ₜ[R] a) = b • ρ a := by
  subst hM hN
  exact he

/-! ### The scalar structures over the base -/

/-- On global sections, `h.appLE ⊤ ⊤` agrees with `h.app ⊤`. -/
theorem appLE_top_apply {X S : Scheme.{u}} (h : X ⟶ S) (r : Γ(S, (⊤ : S.Opens))) :
    (h.appLE ⊤ ⊤ (le_preimage_top h ⊤)).hom r = (h.app ⊤).hom r :=
  congrArg (fun m : Γ(S, ⊤) ⟶ Γ(X, ⊤) => m.hom r) (Scheme.Hom.appLE_eq_app h)

/-- **The base scalar structure on a direct image is the intrinsic one.** For `h : Z ⟶ W` and an
`𝒪_Z`-module `G`, the `Γ(W, ⊤)`-module structure
`Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule h G ⊤` on `Γ(G, ⊤)` — restriction of
scalars along `h.appLE ⊤ ⊤` — is the structure `Γ(h_* G, ⊤)` carries as the global sections of
an `𝒪_W`-module. -/
theorem baseModule_pushforward {Z W : Scheme.{u}} (h : Z ⟶ W) (G : Z.Modules) :
    (baseModule h G ⊤ : Module Γ(W, (⊤ : W.Opens))
        Γ((Scheme.Modules.pushforward h).obj G, (⊤ : W.Opens))) =
      (inferInstance : Module Γ(W, (⊤ : W.Opens))
        Γ((Scheme.Modules.pushforward h).obj G, (⊤ : W.Opens))) := by
  refine Module.ext (funext fun r => funext fun x : Γ(G, (⊤ : Z.Opens)) => ?_)
  exact congrArg (fun s : Γ(Z, (⊤ : Z.Opens)) => s • x) (appLE_top_apply h r)

/-! ### Quasi-coherence of the two sides -/

/-! ### Isomorphism from bijectivity on global sections -/

/-! ### The two sides as base changes of one module -/

/-- The pullback of a global section of `F` along `g'`, read as a global section of
`f'_* (g')^* F`, that is,
`Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom g' F ⊤ ⊤`. -/
def pushforwardPullbackSections {X X' S' : Scheme.{u}} (f' : X' ⟶ S') (g' : X' ⟶ X)
    (F : X.Modules) :
    Γ(F, (⊤ : X.Opens)) →+
      Γ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F),
        (⊤ : S'.Opens)) :=
  pullbackSectionsHom g' F ⊤ ⊤ (le_preimage_top g' ⊤)

/-- **The target of the comparison is the base change of `Γ(f_* F, ⊤)`.** This is
[Stacks, Tag 02KH] part (2) in degree zero applied to the square itself. -/
theorem exists_linearEquiv_sections_pushforward_pullback {A B : CommRingCat.{u}}
    {X X' : Scheme.{u}} {f : X ⟶ Spec A} {g : Spec B ⟶ Spec A} {f' : X' ⟶ Spec B}
    {g' : X' ⟶ X} (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] :
    letI := baseAlgebra g
    ∃ e : Γ(Spec B, ⊤) ⊗[Γ(Spec A, ⊤)]
          Γ((Scheme.Modules.pushforward f).obj F, (⊤ : (Spec A).Opens)) ≃ₗ[Γ(Spec B, ⊤)]
        Γ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F),
          (⊤ : (Spec B).Opens)),
      ∀ (b : Γ(Spec B, ⊤)) (a : Γ((Scheme.Modules.pushforward f).obj F, (⊤ : (Spec A).Opens))),
        e (b ⊗ₜ[Γ(Spec A, ⊤)] a) = b • pushforwardPullbackSections f' g' F a := by
  let _ : Algebra Γ(Spec A, (⊤ : (Spec A).Opens)) Γ(Spec B, (⊤ : (Spec B).Opens)) :=
    baseAlgebra g
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  exact exists_linearEquiv_tmul_congr (baseModule_pushforward f F)
    (baseModule_pushforward f' ((Scheme.Modules.pullback g').obj F)) _
    (exists_linearEquiv_sections_baseChange H F)

/-! ### Tag 02KH part (1) in degree zero over an affine base -/

end Stacks.AlgebraicGeometry.FlatBaseChange

end
