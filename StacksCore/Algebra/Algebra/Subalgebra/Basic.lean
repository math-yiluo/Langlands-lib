module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Basic constructions about subalgebras -/

@[expose] public section

/-- Users need to provide their own simp lemmas for `algebraMap` and `SMul`. -/
@[reducible] def Algebra.ofMapLE
    {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {R' : Subsemiring R} {S' : Subsemiring S} (h : R'.map (algebraMap R S) ≤ S') :
    Algebra R' S' := Subalgebra.algebra (R := R') <|
  { __ := S'
    algebraMap_mem' r := h ⟨r, r.2, rfl⟩ }

variable {R₀ R S A B : Type*} [CommSemiring R₀] [CommSemiring R] [CommSemiring S] [Semiring A]
  [Semiring B] [Algebra R₀ R] [Algebra R₀ S] [Algebra R A] [Algebra S B] [Algebra R₀ A]
  [Algebra R₀ B] [IsScalarTower R₀ R A] [IsScalarTower R₀ S B]
