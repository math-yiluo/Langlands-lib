module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Short exact sequences

Stacks 010E defines, among other notions, the short exact sequences `0 → X₁ → X₂ → X₃ → 0`,
and Stacks 010J calls such a sequence an extension of `X₃` by `X₁`; this file records both tags
on Mathlib's `CategoryTheory.ShortComplex.ShortExact`.

A monomorphism followed by its cokernel is a short exact sequence
(`CategoryTheory.ShortComplex.shortExact_mk_cokernel_π`), and so is an epimorphism preceded by
its kernel (`CategoryTheory.ShortComplex.shortExact_mk_kernel_ι`).

In a preadditive balanced category, a short exact sequence is determined up to isomorphism by
its second arrow: `CategoryTheory.ShortComplex.ShortExact.isoMk` constructs an isomorphism of
short exact sequences from isomorphisms between the middle terms and between the last terms that
commute with the second arrows, inducing the first component on the kernels. It is the case of
short exact sequences of `CategoryTheory.ShortComplex.Exact.isoMk₁` in
`StacksCore.Algebra.Homology.ShortComplex.Exact`.
-/

@[expose] public section

namespace CategoryTheory.ShortComplex

open Limits

section

variable {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]

/-- A monomorphism followed by its cokernel is a short exact sequence. -/
lemma shortExact_mk_cokernel_π {Y W : C} (m : Y ⟶ W) [Mono m] [HasCokernel m] :
    (ShortComplex.mk m (cokernel.π m) (cokernel.condition m)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel m)

/-- An epimorphism preceded by its kernel is a short exact sequence. -/
lemma shortExact_mk_kernel_ι {W Z : C} (e : W ⟶ Z) [Epi e] [HasKernel e] :
    (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e)

end

section

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C]

end

end CategoryTheory.ShortComplex
