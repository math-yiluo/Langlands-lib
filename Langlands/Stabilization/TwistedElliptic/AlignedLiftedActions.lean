import Langlands.Stabilization.TwistedElliptic.AlignedCommutators
import Langlands.Stabilization.TwistedElliptic.ToralCommutator
import Langlands.Stabilization.TwistedElliptic.AdelicOrbitPairingProof
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter

/-! # Recovering both lifted actions from projected torus formulas -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TorusResolution GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F]
  {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {T : TorusResolution i} (Q : AdelicPair T)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem push_conjugation {C H A : GroupScheme (Spec (CommRingCat.of F))}
    (a : A ⟶ H) (ρ : C ⟶ A) {x y : WidePoints C} {h : WidePoints A}
    (hl : LiftedConjugation ρ (center A) h x y) :
    LiftedConjugation (ρ ≫ a) (SubgroupFunctor.range a).centralizer (wideMap a h) x y := by
  obtain ⟨V, p, k, hf, hs, hp, hz, hk⟩ := hl
  refine ⟨V, p, k, hf, hs, hp, ?_, hk⟩
  have hz' := center_map_mem_centralizer_range a hz
  rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc] at hz'
  exact hz'

namespace TorusResolution.Alignment.Covers

variable {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} {e : Geom G → Geom L.group} {A : T.Alignment R e} (E : A.Covers)

theorem stable_of_projected (m : Geom T.CI) (f : overClosure Q.S.toGrp ⟶ overClosure R.Ssc.toGrp)
    (h : ∀ y, onPoints (Q.s ≫ Q.t) y * onPoints Q.stableCover m * (onPoints (Q.s ≫ Q.t) y)⁻¹ =
      onPoints Q.stableCover (m * onPoints T.s (atGeom (f ≫ A.a.inv) y)))
    (s : WidePoints Q.S.toGrp) :
    E.stableAct Q s (E.stable (diagonal T.CI m)) =
      E.stable (diagonal T.CI m) * wideMap R.s (atWide f s) := by
  obtain ⟨P⟩ := LiftedConjugation.stableFactor Q.flat Q.surjective Q.presentation
    T.closed Q.closedJ Q.closedA Q.central Q.contains Q.restrict
  have hc := P.derivedCover Q.connected (e := identityComponentι I) inferInstance T.coverI
  let d := T.dI ≫ identityComponentι I ≫ P.inclusion
  have he : (T.πI ≫ d) ≫ Q.a = Q.stableCover := by
    simp only [d, Category.assoc, P.comp, Q.stableCover_eq]
  have hp : ∀ y, onPoints Q.stableTorusInclusion y * onPoints (T.πI ≫ d) m *
      (onPoints Q.stableTorusInclusion y)⁻¹ =
      onPoints (T.πI ≫ d) (m * onPoints T.s (atGeom (f ≫ A.a.inv) y)) := by
    intro y
    have : Mono Q.a.hom.hom := Q.closedA.mono_overHom
    apply StableIndexCount.onPoints_injective Q.a
    rw [map_mul, map_mul, map_inv, ← StableIndexCount.onPoints_comp,
      ← StableIndexCount.onPoints_comp, ← StableIndexCount.onPoints_comp,
      Q.stableTorusInclusion_spec, he]
    exact h y
  have hl := LiftedConjugation.of_commutator Q.torusS.isConnectedReductive_of_fieldSplitting hc
    ((bc).map Q.stableTorusInclusion) m ((f ≫ A.a.inv) ≫ (bc).map T.s)
    (by simpa only [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom] using hp) s
  rw [atWide_baseChange, atWide_comp, atWide_baseChange, atWide_comp] at hl
  have hr := push_conjugation Q.a (T.πI ≫ d) hl
  rw [he, ← wideMap_comp, Q.stableTorusInclusion_spec] at hr
  rw [stableAct, LiftedConjugation.IsAction.push_apply,
    (Q.stable_action liftedConjugation).of_rel (Q.torus_mem s) hr,
    map_mul, E.onS, ← atWide_comp, A.a.inv_hom_id, atWide_id]

theorem ambient_of_projected (m : Geom T.CI) (f : overClosure Q.T.toGrp ⟶ overClosure R.Tsc.toGrp)
    (h : ∀ y, onPoints Q.t y * onPoints Q.stableCover m * (onPoints Q.t y)⁻¹ =
      onPoints Q.ambientCover (onPoints T.lift m * onPoints T.tsc (atGeom (f ≫ A.b.inv) y)))
    (t : WidePoints Q.T.toGrp) :
    E.ambientAct Q t (wideMap R.lift (E.stable (diagonal T.CI m))) =
      wideMap R.lift (E.stable (diagonal T.CI m)) * wideMap R.tsc (atWide f t) := by
  have hl := LiftedConjugation.of_commutator Q.maxT.1.isConnectedReductive_of_fieldSplitting
    Q.ambient_derivedCover ((bc).map Q.t) (onPoints T.lift m) ((f ≫ A.b.inv) ≫ (bc).map T.tsc)
    (by
      intro y
      rw [← WeylPoints.onPoints_eq_atGeom, WeylPoints.atGeom_comp',
        ← WeylPoints.onPoints_eq_atGeom, ← StableIndexCount.onPoints_comp]
      exact h y) t
  rw [atWide_baseChange, atWide_comp, atWide_baseChange, atWide_comp] at hl
  rw [← E.lift, ambientAct, LiftedConjugation.IsAction.push_apply, wideMap_diagonal]
  erw [(Q.ambient_action liftedConjugation).of_rel (Subgroup.mem_top _) hl]
  rw [map_mul, E.onT, ← atWide_comp, A.b.inv_hom_id, atWide_id]
  rfl

end TorusResolution.Alignment.Covers
end Langlands.Stabilization.TwistedElliptic
