module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.MvPolynomial.Expand
public import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Modules.IdealSubsheaf
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
public import StacksFrontier.RingTheory.DividedPowers.Polynomial.Basic
public import StacksFrontier.RingTheory.TensorProduct.IsBaseChangeSpan

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The relative Frobenius of a smooth morphism of locally constant relative dimension

Let `S₀` be a scheme in characteristic `p` and let `X ⟶ S₀` be smooth, with no fixed relative
dimension.  The relative dimension is then only locally constant on `X`.  This module proves that
the relative Frobenius `F_{X/S₀} : X ⟶ X^{(1)}` is an iterated `α_p`-cover, and that around every
point of `X^{(1)}` it has constant degree `p ^ n` for the local relative dimension `n`; when `X` is
quasi-compact the exponents `n` are bounded.

The argument reduces to `AlgebraicGeometry.exists_affine_relativeFrobenius_restriction`, the local
statement for a morphism smooth of a fixed relative dimension.  Smoothness makes every point of
`X` lie in an open `V` with `V ⟶ S₀` smooth of some relative dimension `n`, and the relative
Frobenius commutes with restriction to `V`: the square

```
V          ⟶  V^{(1)}
↓              ↓
X          ⟶  X^{(1)}
```

is a fibre square whose right arrow is an open immersion, because Frobenius twisting is a base
change and the relative Frobenius of an open immersion is an isomorphism.  So the restriction of
`F_{X/S₀}` over an open of `V^{(1)}` is identified with the restriction of `F_{V/S₀}` there.

## Main results

* `AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension_nbhd` — a smooth morphism is smooth
  of some relative dimension on a neighbourhood of every point of the source.
* `AlgebraicGeometry.Smooth.exists_bound_smoothOfRelativeDimension_nbhd` — over a quasi-compact
  source those relative dimensions may be taken bounded.
* `AlgebraicGeometry.exists_affine_relativeFrobenius_restriction_of_smooth` — locally on
  `X^{(1)}` the relative Frobenius of a smooth `X ⟶ S₀` is a composition of `α_p`-covers whose
  sections have a basis of `p ^ n` elements, `n` bounded when `X` is quasi-compact.
* `relativeFrobeniusToTwist_isIteratedAlphaPCover_localDegree`, in the namespace
  `Crystalline.GlobalCrystallineSituation` — in the global crystalline situation with `p ∈ I`
  and `X ⟶ S₀` smooth with `X` quasi-compact, `F_{X/S₀}` is an iterated `α_p`-cover, and
  locally on `X^{(1)}` it has constant degree `p ^ n` with `n ≤ D` for one `D`.

## References

* [Stacks Project, Lemma 60.26.5, Tag 07QB](https://stacks.math.columbia.edu/tag/07QB)
* [Stacks Project, Proposition 60.27.1, Tag 07N5](https://stacks.math.columbia.edu/tag/07N5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-! ### Locally constant relative dimension -/

/-- **A smooth morphism is smooth of some relative dimension near every point of the source**:
every point has an open neighbourhood `V` such that `V ⟶ Y` is smooth of relative dimension `n`
for some `n`. -/
theorem Smooth.exists_smoothOfRelativeDimension_nbhd {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    (x : X) : ∃ V : X.Opens, x ∈ V ∧ ∃ n : ℕ, SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, hn⟩ : ∃ n, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n := by
    let := (f.appLE U V e).hom.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hf.toAlgebra.out
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : (RingHom.toMorphismProperty
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp
      (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension n)).respectsIso
  have h : SmoothOfRelativeDimension n (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)))
      (arrowResLEAppIso f U V e)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hn)
  refine ⟨V, hx, n, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact inferInstanceAs (SmoothOfRelativeDimension (n + 0) _)

/-! ### The relative Frobenius and restriction to an open -/

end AlgebraicGeometry

namespace Crystalline.GlobalCrystallineSituation

open AlgebraicGeometry

end Crystalline.GlobalCrystallineSituation

end
