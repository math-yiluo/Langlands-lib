module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Intermediate fields -/

@[expose] public section

/-- The image of the top intermediate field under a surjective `k`-algebra homomorphism
of fields is the top intermediate field. -/
theorem IntermediateField.map_top_of_surjective
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] {f : K →ₐ[k] L} (hf : Function.Surjective f) :
    IntermediateField.map f ⊤ = ⊤ := by
  rwa [← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_top]
