module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import StacksCore.CategoryTheory.Filtration.GradedPieces
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import StacksFrontier.CategoryTheory.Triangulated.Quotient
public import StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The canonical truncation filtration of a cochain complex

Every cochain complex `K^•` of an abelian category carries the decreasing filtration by its
canonical truncations, `F^pK^• = τ_{≤ -p}K^•`. This file builds that filtered complex, identifies
its graded pieces, and records the resulting description in the derived category: the `p`-th
graded piece represents `H^{-p}(K^•)[p]`.

## Main definitions

* `CochainComplex.liftTruncLE`: the factorization of a morphism out of a complex strictly bounded
  above by `n` through the canonical truncation `τ_{≤ n}` of its target.
* `CochainComplex.truncLEιOfLE`: the inclusion `τ_{≤ m}K^• ⟶ τ_{≤ n}K^•` for `m ≤ n`.
* `CochainComplex.truncLETruncLEIso`: for `m ≤ n`, the identification of `τ_{≤ m}K^•` with
  `τ_{≤ m}τ_{≤ n}K^•`.
* `CochainComplex.canonicalTruncationFiltration`: the filtered complex `F^pK^• = τ_{≤ -p}K^•`.
* `CochainComplex.truncationFiltrationMap`: its functoriality in the complex.
* `CochainComplex.truncationGradedPieceToSingle`: the comparison of `gr^p` with the single complex
  on `H^{-p}(K^•)` in degree `-p`.
* `CochainComplex.canonicalGradedPieceIso`: the resulting identification
  `gr^pK^• ≅ H^{-p}(K^•)[p]` in the derived category.

## Main results

* `CochainComplex.quasiIso_truncationGradedPieceToSingle`: the comparison with the single complex
  is a quasi-isomorphism.
* `CochainComplex.truncationGradedMap_quasiIso`: a quasi-isomorphism of complexes induces a
  quasi-isomorphism on every graded piece of the canonical truncation filtration.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CochainComplex

/-- A morphism out of a complex which is strictly bounded above by `n` factors through the
canonical truncation `τ_{≤ n}` of its target. -/
def liftTruncLE {C : Type*} [Category* C] [Abelian C]
    {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) [X.IsStrictlyLE n] :
    X ⟶ Y.truncLE n := inv (X.ιTruncLE n) ≫ CochainComplex.truncLEMap f n

/-- The factorization `liftTruncLE` recovers the original morphism. -/
lemma liftTruncLE_ιTruncLE {C : Type*} [Category* C] [Abelian C]
    {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) [X.IsStrictlyLE n] :
    liftTruncLE f n ≫ Y.ιTruncLE n = f := by
  simp [liftTruncLE, CochainComplex.ιTruncLE_naturality]

end CochainComplex
