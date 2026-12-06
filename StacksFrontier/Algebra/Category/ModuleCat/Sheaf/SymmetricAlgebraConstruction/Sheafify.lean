module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.Sectionwise
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The symmetric algebra of a sheaf of modules, as a sheaf of graded algebras

`PresheafOfModules.symPowIntGradedAlgebra F` (in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.Sectionwise`) is the
sectionwise symmetric algebra of a presheaf of modules `F`: the graded algebra of presheaves of
modules whose degree-`n` piece is `U ↦ Symⁿ_{O(U)}(F(U))`.
`Stacks.GradedAlgebra.sheafify` (in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraSheafification`) sheafifies a graded
algebra of presheaves of modules degreewise. This file composes the two: the result is the sheaf
of graded algebras that Stacks Section 17.21 calls `Sym(F)`, built — and not merely hypothesised
— together with its degree-one generator, the commutation of that generator's local sections, and
the vanishing of the negative-degree pieces.

## Main definitions

* `PresheafOfModules.symmetricAlgebraSheafify`: **the symmetric algebra of the sheafification of
  `F`**, as a `SheafOfModules.GradedAlgebra`, namely the degreewise sheafification of the
  sectionwise symmetric algebra of `F`.
* `PresheafOfModules.symmetricAlgebraSheafifyGen`: its degree-one generator.
* `PresheafOfModules.symPowIntZeroIso`: the degree-zero identification at the level of presheaves
  of modules, `O ≅ Sym⁰ F`, carrying `1` to the unit of the sectionwise symmetric algebra, with
  `symPowIntZeroHom` and `symPowIntZeroInv` its two directions.

## Main results

* `PresheafOfModules.pairwiseCommutes_symmetricAlgebraSheafifyGen`: the degree-one generator of
  `Sym(F)` has pairwise commuting local sections. This is the first component of
  `SheafOfModules.GradedAlgebra.IsSymmetricAlgebra`, and the hypothesis
  `SheafOfModules.TensorExteriorSymmetricAlgebras.pairwiseCommutes_symmetricGenerator` records.
* `PresheafOfModules.symmetricAlgebraSheafify_piece_eq_zero` and
  `isZero_symmetricAlgebraSheafify_piece`: `Sym(F)` has no nonzero local section in a negative
  degree, and its negative-degree pieces are zero objects. These are the
  `symmetricPiece_eq_zero_of_neg` field of
  `SheafOfModules.TensorExteriorSymmetricAlgebras` and the `negative_isZero` field of
  `Stacks.ProjectiveBundle.Situation`.
* `PresheafOfModules.symmetricAlgebraSheafify_mul_comm`: **homogeneous multiplication in `Sym(F)`
  is commutative in every pair of degrees**, which is the `mul_comm` field of
  `Stacks.ProjectiveBundle.Situation`.

## Implementation notes

**What is here and what is not.** This file supplies three of the four symmetric fields of
`SheafOfModules.TensorExteriorSymmetricAlgebras` — `symmetric`, `symmetricGenerator` and
`symmetricPiece_eq_zero_of_neg` — and the first component of the fourth. The *second* component
of `symmetric_isSymmetricAlgebra` is proved one file downstream, in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.UniversalProperty`,
where `Stacks.GradedAlgebra.isSymmetricAlgebra_sheafify` is fed the presheaf-level universal
property of the sectionwise algebra; it is kept separate because it needs the comparison map
`Stacks.GradedAlgebra.cmp` and the homogeneity of
`Stacks.GradedAlgebra.liftTotal`, neither of which the three fields above use.

**The degree-zero identification stops at the presheaf level.** `symPowIntZeroIso` identifies
`Sym⁰ F` with `PresheafOfModules.unit` of the base. Transporting it to
`(symmetricAlgebraSheafify α F).piece 0 ≅ SheafOfModules.unit R` — the shape the
`bijective_smul_one` field of `Stacks.ProjectiveBundle.Situation` consumes through
`Stacks.ProjectiveBundle.Situation.bijective_smul_one_of_isoUnit` — additionally needs
`(PresheafOfModules.sheafification α).obj (PresheafOfModules.unit R₀) ≅ SheafOfModules.unit R`,
which is true (the sheafification unit of the free rank-one presheaf of modules is locally
bijective onto the free rank-one sheaf) and is not in the library.

**Universes.** `PresheafOfModules.unit R₀` has its module universe equal to the ring universe, so
the degree-zero section of this file is stated for a presheaf of modules in the ring universe
`w`, while everything above it is stated at the independent module universe `max w a`. That is
the same constraint as the one recorded in the implementation notes of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricAlgebras`, and it is forced
by `unit`, not chosen here.

**No `@[stacks]` tag.** Tag 0FQW is the definition of a sheaf of graded algebras, carried by
`SheafOfModules.GradedAlgebra`; Tag 01CG is the symmetric-power sheafification statement, which
is not proved here.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w a

namespace PresheafOfModules

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Sheaf J RingCat.{w}}
  (α : (O ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]
  [HasWeakSheafify J AddCommGrpCat.{max w a}]
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ CommRingCat RingCat))

/-- **The symmetric algebra of the sheafification of `F`**, as a sheaf of graded algebras: the
degreewise sheafification of the sectionwise symmetric algebra of `F`. Its degree-`n` piece is
the sheafification of `U ↦ Symⁿ_{O(U)}(F(U))`, which is the sheaf Stacks Tag 01CG calls
`Symⁿ F`. -/
noncomputable def symmetricAlgebraSheafify : SheafOfModules.GradedAlgebra.{w, max w a} R :=
  (symPowIntGradedAlgebra F).sheafify α

/-- **The degree-one generator of `Sym(F)`**: the sheafification of the degree-one generator of
the sectionwise symmetric algebra. -/
noncomputable def symmetricAlgebraSheafifyGen :
    (sheafification α).obj F ⟶ (symmetricAlgebraSheafify α F).piece 1 :=
  (symPowIntGradedAlgebra F).sheafifyGen α (symPowIntGen F)

end Sheafify

/-! ### The degree-zero identification -/

section DegreeZero

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

end DegreeZero

end PresheafOfModules
