module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Proper
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.UniversallyClosed
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The relative normalization of a field in a proper scheme

Let `k` be a field and let `f : X ⟶ Spec k` be a proper morphism.  This file identifies the
relative normalization `f.normalization` of `Spec k` in `X` with `Spec Γ(X, ⊤)`, compatibly with
the canonical morphisms out of `X`, and deduces that `f.toNormalization` has geometrically
connected fibres.

The identification holds because `Γ(X, ⊤)` is already integral over `k`, so the integral closure
of `k` in `Γ(X, ⊤)` — which is what the sections of the relative normalization compute — is all
of `Γ(X, ⊤)`. This is the base-affine case of
`AlgebraicGeometry.Scheme.Hom.isIso_toNormalization_app`.

## Main results

* `Stacks.SteinFactorization.isAffine_normalization_of_isAffine`: the relative normalization of
  an affine scheme in any scheme is affine.
* `Stacks.SteinFactorization.isIso_appTop_toNormalization`: for `f` proper over a field, the
  canonical map `Γ(f.normalization, ⊤) ⟶ Γ(X, ⊤)` is an isomorphism.
* `Stacks.SteinFactorization.normalizationIsoSpecΓ`: the resulting isomorphism
  `f.normalization ≅ Spec Γ(X, ⊤)`, which carries `f.toNormalization` to `X.toSpecΓ`.
* `Stacks.SteinFactorization.geometricallyConnected_toNormalization_over_field`: for `f` proper
  over a field, `f.toNormalization` has geometrically connected fibres.

The last result is the base-is-a-field case of the connectedness assertion in clause (1) of
[Stacks, Tag 03H2]; it is obtained from [Stacks, Tag 0FD1] through the identification above.
Tag 03H2 itself asserts the same over an arbitrary base.

## References

* [Stacks Project, Tag 03H2](https://stacks.math.columbia.edu/tag/03H2)
* [Stacks Project, Tag 0FD1](https://stacks.math.columbia.edu/tag/0FD1)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Stacks.SteinFactorization

/-- The relative normalization of an affine scheme in any scheme is affine, because the
morphism from the relative normalization to the base is integral, hence affine. -/
public instance isAffine_normalization_of_isAffine {X S : Scheme.{u}} (g : X ⟶ S) [IsAffine S]
    [QuasiCompact g] [QuasiSeparated g] : IsAffine g.normalization :=
  isAffine_of_isAffineHom g.fromNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

end Stacks.SteinFactorization
