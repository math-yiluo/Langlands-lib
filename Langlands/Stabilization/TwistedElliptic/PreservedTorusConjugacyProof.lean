import Langlands.Stabilization.TwistedElliptic.PreservedTorusConjugacy
import Langlands.Stabilization.TwistedElliptic.PreservedPairCentre
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # Intertwining two inner translates of a twist on preserved tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 TorusResolution WeylPoints PreservedPairCentre
  Endoscopy.SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Both `g` and `r * α(g)` carry the first Borel pair to the second.
Their difference centralizes the first torus, so their conjugations
agree there, including after precomposition by the torus action. -/
private theorem intertwine_preserved_pairs {k : Type u} [Field k] [IsAlgClosed k]
    {G B B' : GroupScheme (Spec (CommRingCat.of k))}
    {T U : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (α : G ≅ G) (r : rationalPoints G)
    {i : B ⟶ G} {j : B' ⟶ G} {t : T.toGrp ⟶ G} {s : U.toGrp ⟶ G}
    (h : IsBorelPair i t) (h' : IsBorelPair j s)
    (hi : SubgroupFunctor.range (i ≫ α.hom) = SubgroupFunctor.range i)
    (ht : SubgroupFunctor.range (t ≫ α.hom) = SubgroupFunctor.range t)
    (hj : SubgroupFunctor.range (j ≫ (adjointAt α r).hom) = SubgroupFunctor.range j)
    (hs : SubgroupFunctor.range (s ≫ (adjointAt α r).hom) = SubgroupFunctor.range s) :
    ∃ (g : rationalPoints G) (b : T.toGrp ≅ U.toGrp),
      t ≫ (G.innerIso g).hom = b.hom ≫ s ∧
      (b.hom ≫ s) ≫ (adjointAt α r).hom = (t ≫ α.hom) ≫ (G.innerIso g).hom := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨g, φ, ψ, hB, hT⟩ := borelPairConjugacy k G B B' T U i t j s h h'
  let b := CommGroupScheme.groupIso ψ
  change t ≫ (G.innerIso g).hom = b.hom ≫ s at hT
  have hb := conjugated_range α r g φ hB hi hj
  have ht' := conjugated_range α r g b hT ht hs
  have hc := pair_centralizes hG h _ _ hb ht'
  have hg := congrArg (fun f => f ≫ (G.innerIso g).hom) hc
  rw [Category.assoc, ← innerIso_mul_hom, mul_inv_cancel_left,
    rationalPoints.mapEquiv_apply, rationalPoints.map_apply] at hg
  have hr : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨h.2.1.2.1.mono_overHom, rfl⟩
  have hv := hr.liftOfLE_comp (t ≫ α.hom) ht.le
  refine ⟨g, b, hT, ?_⟩
  rw [← hT, adjointAt, Iso.trans_hom, Category.assoc, ← Category.assoc (G.innerIso g).hom,
    innerIso_hom_comp, Category.assoc α.hom, ← innerIso_mul_hom, ← Category.assoc,
    ← hv, Category.assoc, hg, Category.assoc]

/-- Geometric conjugation of two tori and their respective twisted
actions using one conjugating element. -/
theorem preservedTorusConjugacy : PreservedTorusConjugacyStatement.{u} := by
  intro F _ G hG θ p q T U t s _ _ hp hq
  obtain ⟨B, i, hi, hBi, ht⟩ := hp
  obtain ⟨B', j, hj, hBj, hs⟩ := hq
  let f := toAlgebraicClosure F
  let bc := GroupScheme.baseChange f
  let α := bc.mapIso (adjointAt θ p)
  let r := baseChangeBasePoint f G (q * p⁻¹)
  have hα : bc.map (adjointAt θ q).hom = (adjointAt α r).hom := by
    have h : (adjointAt θ q).hom = (adjointAt θ p).hom ≫ (G.innerIso (q * p⁻¹)).hom := by
      rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
        ← innerIso_mul_hom, inv_mul_cancel_right]
    rw [h, Functor.map_comp, baseChange_innerIso_hom]
    rfl
  rw [hα] at hBj hs
  obtain ⟨g, b, hb, he⟩ := intertwine_preserved_pairs (hG.baseChange_fieldPoint f)
    α r hi hj hBi ht hBj hs
  have conj (m : overClosure T.toGrp ⟶ overClosure G) (x : Geom T.toGrp) :
      atGeom (m ≫ ((overClosure G).innerIso g).hom) x =
        geomEquiv G g * atGeom m x * (geomEquiv G g)⁻¹ := by
    simpa only [MulEquiv.symm_apply_apply] using atGeom_conj m (geomEquiv G g) x
  refine ⟨geomEquiv G g, b, ?_, ?_⟩
  · intro x
    rw [onPoints_eq_atGeom s, onPoints_eq_atGeom t, ← atGeom_comp', ← hb, conj]
  · intro x
    rw [onPoints_eq_atGeom s, onPoints_eq_atGeom t, onPoints_eq_atGeom (adjointAt θ q).hom,
      onPoints_eq_atGeom (adjointAt θ p).hom, ← atGeom_comp' b.hom, ← atGeom_comp',
      ← atGeom_comp', hα, he, conj]
    rfl

end Langlands.Stabilization.TwistedElliptic
