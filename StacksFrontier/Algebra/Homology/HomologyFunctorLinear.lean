module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The homology functor on homological complexes is linear

Let `C` be an `R`-linear category with homology. Then `HomologicalComplex.homologyFunctor C c n`
is `R`-linear.

## Main definitions

* `HomologicalComplex.homologyFunctor_linear`: the homology functor in degree `n` is `R`-linear.

## Main results

* `HomologicalComplex.homologyMap_smul_id_of_linear`: in an `R`-linear category, multiplication by
  a scalar on a complex induces multiplication by that scalar on its homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [Preadditive C]
  [CategoryTheory.Linear R C] {ι : Type*} (c : ComplexShape ι)

/-- **Homology in a fixed degree is `R`-linear.** -/
public instance homologyFunctor_linear [CategoryWithHomology C] (n : ι) :
    Functor.Linear R (homologyFunctor C c n) where
  map_smul f r := ShortComplex.homologyMap_smul ((shortComplexFunctor C c n).map f) r

end HomologicalComplex

end
