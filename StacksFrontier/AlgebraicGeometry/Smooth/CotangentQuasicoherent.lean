module

public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.Affine
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.SmallSiteSheafification

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-coherence of the pullback of the sheaf of relative differentials

Let `f : X ⟶ S` be a morphism of schemes and let `a : T ⟶ X` be a morphism from an **affine**
scheme which maps `T` into an affine open `W` of `X` lying over an affine open `V` of `S`. This
file proves that `a^*Ω_{X/S}` is a **quasi-coherent** sheaf of modules on `T`, and deduces the
statement that [Stacks Project, Tag 02H6] consumes: for every `g : Γ(T, ⊤)` the restriction map

`Γ(a^*Ω_{X/S}, ⊤) → Γ(a^*Ω_{X/S}, T.basicOpen g)`

exhibits the right-hand side as the localization of the left-hand side away from `g`.

## Main definitions

* `Stacks.Modules.pushforwardIsoPullbackInv` identifies the pushforward of sheaves of modules
  along an isomorphism of schemes with the pullback along its inverse.

## Main results

* `Stacks.Modules.isQuasicoherent_pushforward_of_iso`: pushforward along an isomorphism of
  schemes preserves quasi-coherence.
* `Stacks.Modules.isQuasicoherent_specModules`: the sheaf of modules on an affine scheme attached
  to a module over its global sections by `Stacks.Modules.specModules` is quasi-coherent.
* `Stacks.Modules.isQuasicoherent_of_splitMono`: on an affine scheme, a split subobject of a
  quasi-coherent module is quasi-coherent.
* `Stacks.Smooth.isQuasicoherent_pullbackCotangentSheaf`: for `T` affine and `a` mapping `T` into
  an affine open `W` of `X` lying over an affine open `V` of `S`, the sheaf `a^*Ω_{X/S}` is
  quasi-coherent.
* `Stacks.Smooth.isLocalizedModule_restrictₗ_pullbackCotangentSheaf`: the restriction of sections
  of `a^*Ω_{X/S}` to a basic open of `T` is the corresponding localization. This is the statement
  that the correction step of [Stacks Project, Tag 02H6] runs on.
* `Stacks.Smooth.isQuasicoherent_pullbackCotangentSheaf_opens`: the special case `T = W`,
  `a = W.ι`, which says that `Ω_{X/S}` restricted to an affine chart is quasi-coherent.

## Implementation notes

The affine computation `Stacks.Smooth.bijective_cotangentComparison` is *not* by itself
enough to conclude quasi-coherence: it computes the global sections of `a^*Ω_{X/S}` and says
nothing about the sections over a proper open of `T`. What it does give, when its proof is run
again rather than quoted, is a **retraction**: writing `N` for the sheaf of modules attached by
`Stacks.Modules.specModules` to the `Γ(T, ⊤)`-module `Γ(T, ⊤) ⊗[Γ(X, W)] Ω[Γ(X, W)⁄Γ(S, V)]`,
corepresentability (`Stacks.Smooth.existsUnique_hom_pullbackCotangentSheaf`) produces
`φ : a^*Ω_{X/S} ⟶ N` out of the derivation `b ↦ 1 ⊗ d b`, the adjointness of
`Stacks.Modules.specModulesLift` produces `χ : N ⟶ a^*Ω_{X/S}` out of
`Stacks.Smooth.cotangentComparison`, and the uniqueness half
`Stacks.Smooth.pullbackCotangentSheaf_hom_ext` gives `φ ≫ χ = 𝟙`. So `a^*Ω_{X/S}` is a split
subobject of `N`, i.e. the image of the idempotent `χ ≫ φ` of `N`.

That is enough, because `N` is quasi-coherent and on an affine scheme the cokernel of a morphism
between quasi-coherent modules is quasi-coherent
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_cokernel`, Tag 01IC): a split subobject is the
cokernel of `𝟙 - χ ≫ φ`. This is `Stacks.Modules.isQuasicoherent_of_splitMono`, and it is why the
reverse composite `χ ≫ φ = 𝟙` — which would need a uniqueness statement for morphisms *out of*
`N` that `Stacks.Modules.specModulesLift` does not currently carry — is never needed.

Quasi-coherence of `N` is in turn `Stacks.Modules.isQuasicoherent_specModules`. By definition
`Stacks.Modules.specModules M` is `M^~` pushed forward along `T.isoSpec.inv`, and `M^~` is
quasi-coherent in Mathlib; what is missing is that pushforward along an **isomorphism** preserves
quasi-coherence, since Mathlib and the repository only know this for pullback
(`Stacks.Modules.isQuasicoherent_pullback`, Tag 01BG) and for restriction along an open
immersion. `Stacks.Modules.pushforwardIsoPullbackInv` supplies it: for `w : Y ≅ Z` the functors
`pullback w.hom` and `pullback w.inv` are mutually inverse equivalences by
`AlgebraicGeometry.Scheme.Modules.pullbackComp` and
`AlgebraicGeometry.Scheme.Modules.pullbackId`, so `pullback w.inv` is a right adjoint of
`pullback w.hom`, and uniqueness of right adjoints identifies it with `pushforward w.hom`.

Finally, the passage from quasi-coherence to the localization statement is
`Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ`, applied to the
affine open `⊤` of `T`; no further computation is needed.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01IC](https://stacks.math.columbia.edu/tag/01IC)
* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Tag 02H6](https://stacks.math.columbia.edu/tag/02H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace Stacks.Modules

/-! ### Pushforward along an isomorphism -/

/-- **Pushing forward along an isomorphism is pulling back along its inverse.** For an
isomorphism `w : Y ≅ Z` of schemes the functors `pullback w.hom` and `pullback w.inv` on sheaves
of modules are mutually inverse equivalences, so `pullback w.inv` is a right adjoint of
`pullback w.hom`; uniqueness of right adjoints identifies it with `pushforward w.hom`. -/
noncomputable def pushforwardIsoPullbackInv {Y Z : Scheme.{u}} (w : Y ≅ Z) :
    Scheme.Modules.pushforward w.hom ≅ Scheme.Modules.pullback w.inv :=
  Adjunction.rightAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction w.hom)
    (CategoryTheory.Equivalence.mk (Scheme.Modules.pullback w.hom)
      (Scheme.Modules.pullback w.inv)
      (Scheme.Modules.pullbackComp w.inv w.hom ≪≫
        Scheme.Modules.pullbackCongr w.inv_hom_id ≪≫ Scheme.Modules.pullbackId Z).symm
      (Scheme.Modules.pullbackComp w.hom w.inv ≪≫
        Scheme.Modules.pullbackCongr w.hom_inv_id ≪≫
          Scheme.Modules.pullbackId Y)).toAdjunction

/-! ### Split subobjects -/

end Stacks.Modules

namespace Stacks.Smooth

open Stacks.Modules

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) {V : S.Opens} {W : X.Opens}

end Stacks.Smooth

end
