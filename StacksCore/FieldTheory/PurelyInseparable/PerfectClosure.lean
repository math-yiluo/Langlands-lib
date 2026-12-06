module

import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import StacksCore.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Perfect closure -/

@[expose] public section

open IntermediateField Polynomial Finset

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

noncomputable instance (priority := high) perfectClosure.algebra
    (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] :
    Algebra (perfectClosure F E) (perfectClosure F K) :=
  Algebra.ofMapLE <| perfectClosure.map_le_of_algHom (Algebra.algHom F E K)
