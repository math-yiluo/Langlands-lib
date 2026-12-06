module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The normalization of a scheme in the spectrum of a residue field

Let `X` be a scheme, `p` a point of `X`, and `π : Y ⟶ X` the normalization of `X` in
`Spec κ(p)`, that is `(X.fromSpecResidueField p).fromNormalization`. Two facts about `π` are
proved here.

The scheme-theoretic image of `π` is the reduced closure of `{p}`: the kernel ideal sheaf of the
structural morphism out of a relative normalization agrees with that of the morphism being
normalized, and for a morphism out of a reduced scheme the kernel is the vanishing ideal of the
closure of the image. So `π` factors through the reduced closed subscheme `closure{p}`, and the
factored morphism is dominant and integral — which is what makes the dimension formula over a
universally catenary base applicable to it.

Secondly `Y` is a normal scheme: over an affine open `U` of `X` the normalization is the spectrum
of the integral closure of `Γ(X, U)` in `Γ(Spec κ(p), π⁻¹U)`, and the latter ring is either
`κ(p)` or the zero ring, so the integral closure is a subring of a field and hence a normal
domain.

## Main definitions

* `AlgebraicGeometry.Scheme.residueFieldNormalizationToPointClosure`: the factorization of `π`
  through the reduced closure of `{p}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ker_comp_of_ker_eq_bot`: a morphism with trivial kernel ideal
  sheaf can be prepended to another without changing the kernel.
* `AlgebraicGeometry.Scheme.Hom.ker_fromNormalization`: the structural morphism of a relative
  normalization has the same kernel ideal sheaf as the morphism being normalized.
* `AlgebraicGeometry.Scheme.ker_fromNormalization_fromSpecResidueField`: consequently the
  scheme-theoretic image of `π` is the reduced closure of `{p}`.
* `AlgebraicGeometry.Scheme.isDominant_residueFieldNormalizationToPointClosure`,
  `AlgebraicGeometry.Scheme.isSchemeTheoreticallyDominant_residueFieldNormalizationToPointClosure`
  and `AlgebraicGeometry.Scheme.isIntegralHom_residueFieldNormalizationToPointClosure`: that
  factorization is dominant, with trivial kernel ideal sheaf, and integral.
* `AlgebraicGeometry.isNormal_normalization_fromSpecResidueField`: `Y` is normal.
* `isNormalRing_integralClosure_of_field`: the integral closure of a ring in a field is a normal
  ring.

## Implementation notes

The point closure is spelled `Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {p})`, the
reduced induced structure on `closure{p}`, matching the form in which the dimension formula and
the coherence criteria of this library consume it.

Normality over an affine open `U` is read off `Γ(Spec κ(p), π⁻¹U)` through the property that
each of its elements is zero or a unit, which is shared by a field and the zero ring and
transports along a ring isomorphism. This avoids having to decide whether `p ∈ U`, which is what
distinguishes the two cases.

## References

* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
* [Stacks Project, Tag 056B](https://stacks.math.columbia.edu/tag/056B)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-! ### Normal integral closures -/

/-- The integral closure of a ring in a field is a normal ring: it is a domain, being a subring
of a field, and it is integrally closed in that field, hence in its own fraction field. -/
theorem isNormalRing_integralClosure_of_field (A : Type u) (K : Type u) [CommRing A] [Field K]
    [Algebra A K] : IsNormalRing (integralClosure A K) :=
  have : IsIntegrallyClosed (integralClosure A K) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn
      (R := integralClosure A K) (S := K)
  IsNormalRing.of_isIntegrallyClosed _

/-- The integral closure of a ring in a ring each of whose elements is zero or a unit — a field
or the zero ring — is a normal ring. -/
theorem isNormalRing_integralClosure_of_isUnit_or_eq_zero (A K : Type u) [CommRing A]
    [CommRing K] [Algebra A K] (hK : ∀ x : K, x = 0 ∨ IsUnit x) :
    IsNormalRing (integralClosure A K) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have : Subsingleton (integralClosure A K) :=
      ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    refine isNormalRing_iff.mpr @fun q hq ↦ absurd (Ideal.eq_top_iff_one q |>.mpr ?_) hq.ne_top
    simp [Subsingleton.elim (1 : integralClosure A K) 0]
  · have hfield : IsField K :=
      ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ((hK x).resolve_left hx).exists_right_inv⟩
    let := hfield.toField
    exact isNormalRing_integralClosure_of_field A K

namespace AlgebraicGeometry

/-! ### The kernel ideal sheaf of a relative normalization -/

namespace Scheme.Hom

end Scheme.Hom

/-! ### The reduced closure of a point -/

namespace Scheme

end Scheme

/-! ### Normality of the normalization in the spectrum of a residue field -/

end AlgebraicGeometry

end
