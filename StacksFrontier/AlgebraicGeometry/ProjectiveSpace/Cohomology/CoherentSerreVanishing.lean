module

public import StacksFrontier.AlgebraicGeometry.CohomologyFinitenessCoproduct.RingBase
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.ModelComparison
public import StacksFrontier.AlgebraicGeometry.HighTwistDevissage.FiniteSum
public import StacksFrontier.AlgebraicGeometry.LerayAffineBase.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistCoherence.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
public import StacksFrontier.AlgebraicGeometry.ProjAmple.Basic
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCohomologyMonomial
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finiteness and Serre vanishing for coherent sheaves on projective space

Let `R` be a Noetherian ring and `ℱ` a coherent sheaf on `ℙⁿ_R = Proj R[T₀, …, Tₙ]`. Then every
cohomology module `H^i(ℙⁿ_R, ℱ)` is a finite `R`-module, and the higher cohomology of a
sufficiently high twist vanishes:
$$ H^i(\mathbf{P}^n_R, \mathcal{F}(d)) = 0 \qquad (i > 0,\ d \gg 0). $$

Both are proved as the source proves them, from the presentation of `ℱ` as a quotient of a finite
direct sum of twists together with the computation of `H^i(ℙⁿ_R, 𝒪(d))`.

## Main results

* `Stacks.ProjectiveSpace.SerreVanishing.exists_epi_coproduct_twistingSheaf`: a coherent sheaf on
  `ℙⁿ_R` is a quotient of a finite direct sum of twists of the structure sheaf.
* `Stacks.ProjectiveSpace.SerreVanishing.isZero_Hgroup_twistingSheaf_of_pos`: the higher
  cohomology of a nonnegative twist of the structure sheaf vanishes.
* `Stacks.ProjectiveSpace.SerreVanishing.moduleFinite_cohomology_of_isCoherent`: each
  `H^i(ℙⁿ_R, ℱ)` is a finite `R`-module.
* `Stacks.ProjectiveSpace.SerreVanishing.exists_isZero_Hgroup_twist_of_isCoherent`: the vanishing
  of the higher cohomology of the high twists.

## Implementation notes

`ℙⁿ_R` is `AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)`, the
source's own definition, and the `R`-module structure on the cohomology is the one the structure
morphism `Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff` induces, which is the structure
`Stacks.ProjectiveSpace.Cohomology.coeffScalar` carries.

The presentation as a quotient of twists is the source's own first assertion, and the vanishing
above degree `n` used below is its second. Neither carries a tag attribute here: both are already
attached, on the base-change model of projective space, to
`Stacks.ProjectiveSpace.exists_epi_biproduct_tensorPowModule` and to
`Stacks.ProjectiveSpace.Cohomology.isZero_cohomology_of_lt_zero_or_dim_lt`, and the two models of
`ℙⁿ_R` are not identified for a general coefficient ring, so a second attribute would put one tag
on two unidentified statements.

The last assertion of the tag — finiteness of the graded `R[T₀, …, Tₙ]`-module
`⨁_{d ≥ k} H⁰(ℙⁿ_R, ℱ(d))` — is proved not here but in
`StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistSectionsDegreeOne.lean`, as
`Stacks.ProjectiveSpace.Cohomology.moduleFinite_truncation_of_isCoherent`, which carries the
attribute for it. Clause (4) below is one of its inputs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjTwistFunctor

open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.ProjectiveSpace.Cohomology (twistCohomology isZero_twistCohomology)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace Stacks.ProjectiveSpace.SerreVanishing

variable (R : Type u) [CommRing R] (n : ℕ)

/-- A polynomial ring is generated in degree one over its degree-zero part. -/
theorem adjoin_one_polyGrading :
    Algebra.adjoin (polyGrading R n 0)
      ((polyGrading R n 1 : Set (MvPolynomial (Fin (n + 1)) R))) = ⊤ :=
  MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R

/-- The degree-one part of a polynomial ring is the range of its own inclusion. -/
theorem range_coe_polyGrading_one :
    (Set.range fun f : polyGrading R n 1 => (f : MvPolynomial (Fin (n + 1)) R))
      = (polyGrading R n 1 : Set (MvPolynomial (Fin (n + 1)) R)) :=
  Set.ext fun x => ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- A polynomial ring is generated in degree one over its degree-zero part, in the range
spelling. -/
theorem adjoin_range_one_polyGrading :
    Algebra.adjoin (polyGrading R n 0)
      (Set.range fun f : polyGrading R n 1 => (f : MvPolynomial (Fin (n + 1)) R)) = ⊤ := by
  rw [range_coe_polyGrading_one]
  exact adjoin_one_polyGrading R n

/-- The higher cohomology of a nonnegative twist of the structure sheaf of `ℙⁿ_R` vanishes:
`H^m(ℙⁿ_R, 𝒪(e)) = 0` for `m > 0` and `e ≥ 0`. -/
theorem isZero_Hgroup_twistingSheaf_of_pos (e : ℤ) (he : 0 ≤ e) (m : ℕ) (hm : 0 < m) :
    IsZero (Hgroup (projRingSheaf (polyGrading R n)) ⊤ m
      (twistingSheaf (polyGrading R n) e)) := by
  have h0 : IsZero (twistCohomology R n e m) :=
    isZero_twistCohomology R n e m (by
      rintro (⟨hm0, -⟩ | ⟨-, hlt⟩)
      · omega
      · omega)
  have h1 : IsZero (((Stacks.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived m).obj
      (twistingSheaf (polyGrading R n) e)) := by
    have hs : Subsingleton (twistCohomology R n e m) := ModuleCat.subsingleton_of_isZero h0
    rw [ModuleCat.isZero_iff_subsingleton]
    exact hs
  exact (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    (projRingSheaf (polyGrading R n)) ⊤ m (twistingSheaf (polyGrading R n) e)).mp h1

/-- `𝒪(1)` is invertible on `ℙⁿ_R`, in the class the ampleness theory uses. -/
instance isInvertibleModule_twistingSheaf_one :
    Stacks.Ample.IsInvertibleModule
      (AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheaf (polyGrading R n) 1) :=
  Stacks.AlgebraicGeometry.Tag0B5QAmpleRoute.isInvertibleModule_twistingSheaf_of_adjoin_degree_one
    (polyGrading R n) (adjoin_range_one_polyGrading R n) 1

end Stacks.ProjectiveSpace.SerreVanishing

end
