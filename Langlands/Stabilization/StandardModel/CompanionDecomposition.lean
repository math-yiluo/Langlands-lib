import Langlands.Stabilization.Global.HeckeNonzero
import Langlands.Stabilization.Global.HeckeSphericalTensor
import Langlands.Stabilization.StandardModel.CompanionTrace
import Langlands.Representation.Unitary.DiscretePart

/-! # Discreteness for the symmetric Hecke algebra and the companion summand -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis

namespace Langlands.Stabilization.StandardModel

open Global Global.HeckeData

universe z i

/-- Nonvanishing of the symmetric Hecke action forces discreteness of every
unitary test action. In particular the negative eigenspace of the companion
intertwiner admits a Hilbert sum decomposition by irreducible occurrences. -/
def CompanionDecompositionStatement : Prop :=
  HeckeNonzeroStatement.{z} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (_ : D.ProductAt σ S) {M : HaarData (AdelicGroupPoints F G)},
    D.X = ⊥ → D.SeparatesIdentity σ →
    (∀ U : TestAction.{z} M (D.symmetric σ), U.PreservesInner →
      discretePart U.algebraic = ⊤) ∧
    (∀ T : CompanionAction.{z} M (D.symmetric σ), T.induction.PreservesInner →
      Nonempty (T.Decomposition.{z,max z i}))

end Langlands.Stabilization.StandardModel
