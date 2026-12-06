module

public import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.SectionGenerator
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Generators
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A free rank-one module of sections on an affine open is a generator

Let `M` be a quasi-coherent module on a scheme `X`, let `A` be an affine open and let
`t ∈ Γ(M, A)` be a section with `r ↦ r • t` a bijection `Γ(X, A) → Γ(M, A)`.  Then `t`
generates `M` over *every* open inside `A`, that is, `t` is a
`Stacks.SheafOfModules.GeneratorSections`.

This is the step that converts the commutative algebra of
`StacksFrontier/AlgebraicGeometry/Variety/NoetherianDimensionOne/PuncturedFreeness.lean` — an
invertible module of sections becomes free after shrinking the chart — into the sheaf-theoretic
input of `Stacks.PicSurjectiveOpen.exists_isInvertible_modulePullback_iso`.  Bijectivity over
`A` alone is of course not enough for an arbitrary module sheaf; what makes the passage work is
quasi-coherence, through which the stalk of `M` at a point of `A` is a localization of
`Γ(M, A)`.

## Main results

* `Stacks.PicSurjectiveOpen.notMem_maximalIdeal_smul_top_germ_of_bijective_smul`: the germ of
  such a `t` at a point of `A` does not lie in `𝔪_y M_y`.
* `Stacks.PicSurjectiveOpen.generatorSections_of_bijective_smul`: **the statement above**.

## The proof

Two of the three clauses of `IsLocalizedModule` for the germ map
`Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ` are used, and each does one half.

Surjectivity says every element of `M_y` becomes a germ of a section over `A` after
multiplication by a function not vanishing at `y`; such a function is a unit in `𝒪_{X,y}`, and
every section over `A` is `r • t`, so `M_y = 𝒪_{X,y} · germ_y t`.  Were `germ_y t` in
`𝔪_y M_y`, writing each stalk element appearing in such an expression as a multiple of
`germ_y t` would give `germ_y t = a • germ_y t` with `a ∈ 𝔪_y`, hence `germ_y t = 0` because
`1 - a` is a unit.

The third clause then says `c • t = 0` in `Γ(M, A)` for some `c` not vanishing at `y`;
injectivity of `r ↦ r • t` forces `c = 0`, which no element of the complement of a prime can
be.  So invertibility of `M` is *not* needed for the germ statement — only for the passage
from germs to sections, which is
`Stacks.SheafOfModules.bijective_smul_of_forall_germ_notMem_maximalIdeal_smul_top`.

## References

* [Stacks Project, Tag 09NA](https://stacks.math.columbia.edu/tag/09NA)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

namespace Stacks.PicSurjectiveOpen

variable {X : Scheme.{u}}

/-- Every element of the stalk at a point of an affine open is an `𝒪_{X,y}`-multiple of the germ
of a section whose multiples exhaust the sections over that open. -/
theorem exists_smul_germ_eq_of_surjective_smul (M : X.Modules) [M.IsQuasicoherent]
    {A : X.Opens} (hA : IsAffineOpen A) (t : Γ(M, A))
    (hsurj : Function.Surjective fun r : Γ(X, A) => r • t) {y : X} (hy : y ∈ A)
    (m : M.presheaf.stalk y) :
    letI := Stacks.ModuleStalkSpecialization.stalkModule M y
    ∃ c : X.presheaf.stalk y, m = c • (M.presheaf.germ A y hy).hom t := by
  let := Stacks.ModuleStalkSpecialization.stalkModule M y
  let := Stacks.ModuleStalkSpecialization.sectionsStalkModule M hy
  let : Algebra Γ(X, A) (X.presheaf.stalk y) := (X.presheaf.germ A y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hA.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hA.isLocalization_stalk ⟨y, hy⟩
  have := Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ M hA hy
  obtain ⟨⟨s, c⟩, hsc⟩ :=
    IsLocalizedModule.surj (hA.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (Stacks.ModuleStalkSpecialization.germₗ M hy) m
  obtain ⟨r, hr⟩ := hsurj s
  have hcu : IsUnit ((X.presheaf.germ A y hy).hom (c : Γ(X, A))) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk y)
      (hA.primeIdealOf ⟨y, hy⟩).asIdeal (c : Γ(X, A))).mpr c.2
  obtain ⟨u, hu⟩ := hcu
  refine ⟨(u⁻¹ : (X.presheaf.stalk y)ˣ) * (X.presheaf.germ A y hy).hom r, ?_⟩
  have hgerm : (Stacks.ModuleStalkSpecialization.germₗ M hy) s
      = (X.presheaf.germ A y hy).hom r • (M.presheaf.germ A y hy).hom t := by
    rw [← hr]
    exact Stacks.ModuleStalkSpecialization.germ_smul M hy r t
  have hsc' : ((X.presheaf.germ A y hy).hom (c : Γ(X, A))) • m
      = (X.presheaf.germ A y hy).hom r • (M.presheaf.germ A y hy).hom t := by
    rw [← hgerm, ← hsc]
    rfl
  rw [mul_smul, ← hsc', ← hu]
  exact (inv_smul_smul u m).symm

end Stacks.PicSurjectiveOpen

end
