import Langlands.Stabilization.TwistedElliptic.HasseLevel
import Langlands.GroupScheme.Rational.NumberFieldHassePrincipleProof
import Langlands.GroupScheme.Rational.NumberFieldSpecialOrthogonalHasse
import Langlands.GroupScheme.Quaternionic.ScalarNormOneSplitRank
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.Endoscopy.TransferFactor.SimplyConnectedInvariant
import Langlands.Stabilization.Elliptic.RepresentativeTransport
import Langlands.Stabilization.Elliptic.SL2.ComparisonProof

/-! Hasse kernels for simply connected, adjoint and special orthogonal groups. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.Quaternionic AlgebraicFundamentalGroup Elliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- A retraction of coefficient groups gives a retraction on Hasse kernels. -/
theorem hasse_map_leftInverse {i : G ⟶ H} {p : H ⟶ G} (hip : i ≫ p = 𝟙 G) :
    Function.LeftInverse (NumberFieldHasseKernel.map (F := F) p)
      (NumberFieldHasseKernel.map (F := F) i) := by
  intro a
  induction a using Quotient.inductionOn with
  | _ a =>
    apply Quotient.sound
    apply Cocycle.cohomologous_of_toFun_eq
    intro Z x y
    change (a.val.toFun x y ≫ i.hom.hom) ≫ p.hom.hom = a.val.toFun x y
    rw [Category.assoc, ← Grp.comp_hom_hom, hip, Grp.id_hom_hom, Category.comp_id]

/-- Inclusion of the Hasse kernel of a retract, without commutativity. -/
def hasseRetractEmbedding {i : G ⟶ H} {p : H ⟶ G} (hip : i ≫ p = 𝟙 G) :
    NumberFieldHasseKernel F G ↪ NumberFieldHasseKernel F H :=
  ⟨NumberFieldHasseKernel.map i, (hasse_map_leftInverse hip).injective⟩

theorem hasse_of_retract {i : G ⟶ H} {p : H ⟶ G} (hip : i ≫ p = 𝟙 G)
    (hp : Subsingleton (NumberFieldHasseKernel F H)) :
    Subsingleton (NumberFieldHasseKernel F G) :=
  ⟨fun _ _ => (hasseRetractEmbedding hip).injective (hp.elim _ _)⟩

theorem hasse_of_simplyConnected (h : IsSimplyConnected G) :
    Subsingleton (NumberFieldHasseKernel F G) := by
  let := h.isSemisimple.isConnectedReductive.isAffineHom
  let := h.isSemisimple.isConnectedReductive.smooth
  apply HasseLevel.hasse_iff.mpr
  intro E _ _ ξ hξ
  exact numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
    numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel F G h E ξ hξ

theorem hasse_of_adjoint (h : IsAdjoint G) :
    Subsingleton (NumberFieldHasseKernel F G) := by
  let := h.isSemisimple.isConnectedReductive.isAffineHom
  let := h.isSemisimple.isConnectedReductive.smooth
  apply HasseLevel.hasse_iff.mpr
  intro E _ _ ξ hξ
  exact numberFieldAdjointGaloisHasseKernel_of_center
    (numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
      numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel)
    numberFieldAbsolutelyAlmostSimpleAdjointCenter F G h E ξ hξ

theorem hasse_specialOrthogonal {n : ℕ} [NeZero n]
    {q : (FirstKindInvolution.scalar F).QuadraticForms (Fin n)}
    (hq : (FirstKindInvolution.scalar F).IsNondegenerateQuadratic q) :
    Subsingleton (NumberFieldHasseKernel F ((FirstKindInvolution.scalar F).normOneIsometryGroup q)) := by
  let SO := (FirstKindInvolution.scalar F).normOneIsometryGroup q
  let : Smooth SO.X.hom := affineCartierSmooth F SO inferInstance inferInstance
  apply HasseLevel.hasse_iff.mpr
  intro E _ _ ξ hξ
  exact numberFieldSpecialOrthogonalGaloisHasseKernel F n q hq E ξ hξ

theorem hasse_of_specialOrthogonal {n : ℕ} [NeZero n]
    {q : (FirstKindInvolution.scalar F).QuadraticForms (Fin n)}
    (hq : (FirstKindInvolution.scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (FirstKindInvolution.scalar F).normOneIsometryGroup q) :
    Subsingleton (NumberFieldHasseKernel F G) :=
  hasse_of_retract e.hom_inv_id (hasse_specialOrthogonal hq)

variable (hG : IsConnectedReductive G)

omit [NumberField F] in
theorem fundamentalGroup_subsingleton_of_simplyConnected (h : IsSimplyConnected G) :
    Subsingleton (fundamentalGroup F G K hG) := by
  let a := chosenChoice F G hG
  have : IsIso a.scToTorus :=
    isIso_scToTorus_of_isIso a (Endoscopy.TransferFactor.isIso_derivedProjection F a h)
  exact SL2.ComparisonProof.subsingleton_atChoice a

theorem shaOrder_of_simplyConnected (h : IsSimplyConnected G) : HasShaOrder hG := by
  let := fundamentalGroup_subsingleton_of_simplyConnected hG h
  have hs : Subsingleton (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.mpr (MonoidHom.mem_ker.mpr (Subsingleton.elim _ _))
  exact (shaOrder_iff_hasse_of_cyclic hG isCyclic_of_subsingleton).mpr (hasse_of_simplyConnected h)

theorem shaOrder_of_adjoint_of_cyclic (h : IsAdjoint G)
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker)) :
    HasShaOrder hG :=
  (shaOrder_iff_hasse_of_cyclic hG hc).mpr (hasse_of_adjoint h)

theorem shaOrder_of_specialOrthogonal_of_cyclic {n : ℕ} [NeZero n]
    {q : (FirstKindInvolution.scalar F).QuadraticForms (Fin n)}
    (hq : (FirstKindInvolution.scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (FirstKindInvolution.scalar F).normOneIsometryGroup q)
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker)) :
    HasShaOrder hG :=
  (shaOrder_iff_hasse_of_cyclic hG hc).mpr (hasse_of_specialOrthogonal hq e)

end Langlands.Stabilization.TwistedElliptic
