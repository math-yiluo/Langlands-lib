module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Pi.Basic
public import StacksCore.CategoryTheory.Filtration.Preadditive
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Graded pieces of a filtered object

For a filtered object `(A, F)` of an abelian category, the graded pieces are
`gr^p(A) = F^pA/F^{p+1}A`; they form an additive functor `gr^p : Fil(𝒜) ⥤ 𝒜`, and
`gr : Fil(𝒜) ⥤ Gr(𝒜)` is the graded object with `p`-th piece `gr^p(A)`. For an index arrow
`f : i ⟶ j`, the rows `0 → F^iA → F^jA → gr_f(A) → 0` are short exact. The quotients
`X ↦ X/F^iX` form functors, and along `φ : i ⟶ j` the graded piece `gr_φ(X)` includes into
`X/F^iX` with the transition `X/F^iX ⟶ X/F^jX` vanishing on it.

## Main definitions

* `FilteredObject.grMap`: the graded piece `F^jA/F^iA` along an index arrow `f : i ⟶ j`, as a
  functor on filtered objects.
* `FilteredObject.gr`: the graded piece `gr^p(A) = F^pA/F^{p+1}A` of a decreasing
  `ℤ`-filtration.
* `FilteredObject.grGraded`: the functor `gr : Fil(𝒜) ⥤ Gr(𝒜)`.
* `FilteredObject.quot`: the quotient `X/F^iX` by the `i`-th step, as a functor.
* `FilteredObject.quotStep`: the transition `X/F^iX ⟶ X/F^jX` along `φ : i ⟶ j`.
* `FilteredObject.grMapι`: the inclusion `gr_φ(X) ⟶ X/F^iX`.
* `FilteredObject.quotStepShortComplex`: the short complex `gr_φ(X) ⟶ X/F^iX ⟶ X/F^jX`.

## Main results

* `FilteredObject.stepShortComplex_shortExact`: the sequence `0 → F^iA → F^jA → gr_f(A) → 0`
  is short exact.
* `FilteredObject.isIso_grGraded_map_iff`: a morphism induces an isomorphism on `gr` if and only
  if it induces an isomorphism on every `gr^p`.
* `FilteredObject.grMap_additive`: `gr_f` is an additive functor.

## Implementation notes

The graded piece is defined along an arbitrary index arrow `f : i ⟶ j` as the cokernel of the
step `F^iA ⟶ F^jA`, which needs only zero morphisms and cokernels in `C`; `gr^p` is the case of
the arrow `op (p+1) ⟶ op p` of `ℤᵒᵖ`, and `grGraded` is `Functor.pi' gr`. The functors `grMap f`
and `quot i` are `def`s with a term-mode API (`grMapπ`, `grMap_hom_ext`, `grMapDesc`,
`grMapIsCokernel`, and `quotπ`, `quot_hom_ext`, `quotDesc`, `quotIsCokernel`); their projection
lemmas are not `simp` lemmas, and morphisms `(grMap f).obj X ⟶ W` are compared with
`grMap_hom_ext` rather than `ext`.
-/
@[expose] public section

namespace CategoryTheory

open Limits Opposite

variable {C : Type*} [Category* C] {I : Type*} [Category* I]

namespace FilteredObject

open Filtration

section GrMap

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The graded piece `F^jA/F^iA` along an index arrow `f : i ⟶ j`, as a functor on filtered
objects; Stacks' `gr^p` is the case `f : op (p+1) ⟶ op p` of `ℤᵒᵖ` (`FilteredObject.gr`). -/
@[implicit_reducible, simps -isSimp]
noncomputable def grMap {i j : I} (f : i ⟶ j) : FilteredObject C I ⥤ C where
  obj A := cokernel (A.filtration.step f)
  map {A B} φ := cokernel.map (A.filtration.step f) (B.filtration.step f)
    (φ.natTrans.app i) (φ.natTrans.app j) (step_natTrans_app φ f)
  map_id A := by ext; simp
  map_comp φ ψ := by ext; simp

variable {i j : I} (f : i ⟶ j)

/-- The projection `F^jA ⟶ gr_f(A)`. -/
noncomputable def grMapπ (A : FilteredObject C I) : A.filtration.obj j ⟶ (grMap f).obj A :=
  cokernel.π (A.filtration.step f)

end GrMap

section Quot

variable [HasZeroMorphisms C] [HasCokernels C]

variable (i : I)

end Quot

section QuotStep

variable [HasZeroMorphisms C] [HasCokernels C] {i j : I} (φ : i ⟶ j)

end QuotStep

section Gr

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The index arrow `op (p+1) ⟶ op p` of `ℤᵒᵖ`, i.e. `p ≤ p + 1`: the step `F^{p+1} ⊆ F^p` of a
decreasing `ℤ`-filtration. -/
abbrev succHom (p : ℤ) : op (p + 1) ⟶ op p := opHomOfLE (Int.lt_succ p).le

/-- Stacks' graded piece `gr^p(A) = F^pA/F^{p+1}A` of a decreasing `ℤ`-filtration (`I := ℤᵒᵖ`), as
a functor `Fil(𝒜) ⥤ 𝒜`; `(gr p).obj A = cokernel (A.filtration.step (succHom p))` by `rfl`. -/
@[stacks 0120 "the graded pieces `gr^p(A) = F^pA/F^{p+1}A` of the text before 05SP, as functors"]
noncomputable abbrev gr (p : ℤ) : FilteredObject C ℤᵒᵖ ⥤ C := grMap (succHom p)

end Gr

section Additive

variable [Preadditive C] [HasCokernels C] {i j : I} (f : i ⟶ j)

end Additive

section StepExact

variable [Preadditive C] [HasCokernels C] [CategoryWithHomology C] {i j : I} (f : i ⟶ j)

end StepExact

end FilteredObject

end CategoryTheory
