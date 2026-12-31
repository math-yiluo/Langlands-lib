import Langlands.Stabilization.TwistedElliptic.CriterionOppositeNorm
import Langlands.Stabilization.TwistedElliptic.CriterionQuasiSplitChoice
import Langlands.GroupScheme.Rational.QuadraticOppositeBorelExistence
import Langlands.Global.Arithmetic.ArchimedeanAlgebraicClosure
import Langlands.GaloisCohomology.Global.RealPlaces.HighDegree

/-! # Archimedean tori with surjective norm on invariant cocharacters -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.TorusPointsTensorGalois GroupScheme.StarActionFiniteStage Adelic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Transfer the equation for the norm along a comparison of algebraic closures. -/
private theorem opposite_archimedeanNorm {K E : Type u} [Field K] [Field E] [Algebra K E]
    [IsAlgClosure K E] [IsSepClosure K E] [FiniteDimensional K E] [IsGalois K E]
    {G : GroupScheme (Spec (CommRingCat.of K))} {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (t : T.toGrp ⟶ G) (hG : IsSimplyConnected G) (ht : IsQuadraticOppositeBorelTorus E t) :
    ArchimedeanNorm T := by
  intro M _ _ _ _ τ hτ x hx
  let : IsAlgClosure K M := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv K E M
  let : Algebra E M := e.toAlgHom.toAlgebra
  have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  let σ := (e.trans τ).trans e.symm
  have hc (a : E) : τ (algebraMap E M a) = algebraMap E M (σ a) :=
    (e.apply_symm_apply (τ (e a))).symm
  have hσ : σ ≠ 1 := by
    intro he
    apply hτ
    ext a
    obtain ⟨b,rfl⟩ := e.surjective a
    exact (hc b).trans (congrArg (algebraMap E M) (DFunLike.congr_fun he b))
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := E) T ht.2.1.1
  let i := AddEquiv.ofBijective (cocharacterLattice.towerExtension K E M T)
    (cocharacterLattice.towerExtension_bijective K E M T hT)
  have hi (a) : i (cocharacterLattice.galoisRepresentation K E T σ a) =
      cocharacterLattice.galoisRepresentation K M T τ (i a) :=
    cocharacterLattice.towerExtension_galois K E M T hT σ τ hc a
  obtain ⟨a,rfl⟩ := i.surjective x
  obtain ⟨b,hb⟩ := quadraticOppositeNorm t hG ht σ hσ a (i.injective ((hi a).trans hx))
  refine ⟨i b, ?_⟩
  rw [← hi]
  exact (i.map_add' b (cocharacterLattice.galoisRepresentation K E T σ b)).symm.trans
    (congrArg i hb)

/-- At a real place use opposite Borels over the quadratic algebraic closure.
At a complex place the Galois condition is empty. -/
theorem archimedeanTorus : ArchimedeanTorusStatement.{u} := by
  intro F _ _ v G hG hq
  have : CharZero v.Completion := charZero_of_injective_ringHom (algebraMap F v.Completion).injective
  rcases v.isReal_or_isComplex with hv | hv
  · let E := AlgebraicClosure v.Completion
    have : FiniteDimensional v.Completion E := Global.finiteArchimedeanAlgebraicClosure F v
    have hdeg : Module.finrank v.Completion E = 2 :=
      (IsGalois.card_aut_eq_finrank v.Completion E).symm.trans
        (GaloisCohomology.card_closureGalois v hv)
    obtain ⟨T,t,ht⟩ := exists_quadraticOppositeBorelTorus (Q := E) hdeg
      hq.isConnectedReductive hq.fieldExtension
    exact ⟨T,t,ht.2.1,opposite_archimedeanNorm t hG ht⟩
  · have := hq.isConnectedReductive.smooth
    have := hq.isConnectedReductive.isAffineHom
    obtain ⟨T,t,ht⟩ := TorusExistence.exists_isMaximalTorus G
    refine ⟨T,t,ht,?_⟩
    intro M _ _ _ _ τ hτ
    let r := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
    let : IsAlgClosed v.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
      r.toRingHom (IsAlgClosed.splits _) (fun a _ => r.surjective a)⟩
    exfalso
    apply hτ
    ext a
    obtain ⟨b,rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := v.Completion) (K := M)).2 a
    exact τ.commutes b

/-- Global torus choice with the local lattice conditions for quasi-split groups. -/
theorem quasiSplitTorusChoice : QuasiSplitTorusChoiceStatement.{u} :=
  quasiSplitTorusChoice_of_archimedean archimedeanTorus

end Langlands.Stabilization.TwistedElliptic
