import Langlands.Stabilization.TwistedElliptic.LinearOrder
import Langlands.Stabilization.TwistedElliptic.ClassicalHasse
import Langlands.GroupScheme.Examples.SignedUnitarySplitting
import Langlands.GroupScheme.SimplyConnected.AlgebraicExtensionReflection
import Langlands.GroupScheme.SimplyConnected.CommutativeDerivedCoverConstruction
import Langlands.GroupScheme.Descent.Data

/-! # Localization orders for unitary groups split by a quadratic field -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {n : Type} [Fintype n] [DecidableEq n]

local notation "K" => AlgebraicClosure F

/-- Extend a matrix realization over an algebraic extension to the chosen closure. -/
def geometricLinearIso [Algebra.IsAlgebraic F E]
    (φ : (GroupScheme.baseChange (algebraBaseMap F E)).obj G ≅
      GeneralLinear.groupScheme n (CommRingCat.of E)) :
    overClosure G ≅ GeneralLinear.groupScheme n (CommRingCat.of K) := by
  let ι : E →ₐ[F] K := IsAlgClosed.lift
  let ψ := Spec.map (CommRingCat.ofHom ι.toRingHom)
  have h : ψ ≫ algebraBaseMap F E = toAlgebraicClosure F := by
    unfold ψ algebraBaseMap toAlgebraicClosure
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun x => ι.commutes x)
  exact (Descent.pullbackComparison _ _ _ h G).symm ≪≫
    (GroupScheme.baseChange ψ).mapIso φ ≪≫ GeneralLinear.baseChangeIso n ψ

private theorem simplyConnected_empty [IsEmpty n] :
    IsSimplyConnected (GeneralLinear.groupScheme n (CommRingCat.of F)) := by
  let L := GeneralLinear.groupScheme n (CommRingCat.of F)
  let e : L ≅ Grp.trivial (Over (Spec (CommRingCat.of F))) :=
    { hom := default
      inv := kernelUnit L
      hom_inv_id := by
        apply Grp.hom_ext
        apply GeneralLinear.points_ext (n := n) (R := CommRingCat.of F)
        intro i
        exact isEmptyElim i
      inv_hom_id := hom_to_trivial_ext _ _ }
  exact IsSimplyConnected.of_iso e isSimplyConnected_trivial

variable [NumberField F]

/-- The case of dimension zero uses the Hasse principle for the trivial group. -/
theorem shaOrder_of_linearSplitting [Algebra.IsAlgebraic F E] (hG : IsConnectedReductive G)
    (φ : (GroupScheme.baseChange (algebraBaseMap F E)).obj G ≅
      GeneralLinear.groupScheme n (CommRingCat.of E)) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) := by
  rcases isEmpty_or_nonempty n with h | h
  · have hs : IsSimplyConnected G := IsSimplyConnected.of_algebraicExtension («K» := E)
      (IsSimplyConnected.of_iso φ simplyConnected_empty)
    exact ⟨shaOrder_of_simplyConnected hG hs, hasse_of_simplyConnected hs⟩
  · exact shaOrder_of_generalLinearForm hG (geometricLinearIso φ)

variable [Algebra.IsQuadraticExtension F E] {κ : Type} [Fintype κ]

theorem shaOrder_signedUnitary {d : ℕ} (b : Module.Basis κ F (Matrix (Fin d) (Fin d) E))
    (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl) :
    HasShaOrder (SignedUnitary.isConnectedReductive b c hc) ∧
      Subsingleton (NumberFieldHasseKernel F (SignedUnitary.groupScheme b c)) := by
  have : Module.Finite F E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  exact shaOrder_of_linearSplitting (SignedUnitary.isConnectedReductive b c hc)
    (SignedUnitary.splittingIso b c hc)

theorem shaOrder_quasiSplitUnitary (b : Module.Basis κ F (Matrix (Fin 2) (Fin 2) E))
    (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl) :
    HasShaOrder (QuasiSplitUnitary.isConnectedReductive F E κ b c hc) ∧
      Subsingleton (NumberFieldHasseKernel F (QuasiSplitUnitary.groupScheme b c)) := by
  have : Module.Finite F E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  exact shaOrder_of_linearSplitting (QuasiSplitUnitary.isConnectedReductive F E κ b c hc)
    (QuasiSplitUnitary.splittingIso b c hc)

end Langlands.Stabilization.TwistedElliptic
