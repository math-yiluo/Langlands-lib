import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylAmbient

/-! # Twist-commuting normalizing points and the quotient torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- The twist of the torus, base changed to the algebraic closure. -/
def geomTwist : geometric T.R.T ≅ geometric T.R.T :=
  (CommGroupScheme.baseChange (toAlgebraicClosure F)).mapIso
    (CommGroupScheme.isoOfGroupIso T.twistT)

theorem geomTwist_hom : T.geomTwist.hom = geomTorusMap T.twistT.hom := rfl

theorem geomTwist_inv : T.geomTwist.inv = geomTorusMap T.twistT.inv := rfl

/-- The base-changed torus intertwines the two base-changed twists. -/
theorem geomT_comp_geomTwist :
    T.geomT ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist).hom =
      CommGroupScheme.groupHom T.geomTwist.hom ≫ T.geomT := by
  have h := congrArg (fun f => (GroupScheme.baseChange (toAlgebraicClosure F)).map f)
    T.restricts
  simp only [Functor.map_comp] at h
  exact h.symm

/-- The norm to the coinvariant torus is invariant under the twist. -/
theorem twistT_comp_norm : T.twistT.hom ≫ T.norm = T.norm := by
  have key : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T.R.T.toGrp.X),
      x ≫ T.norm.hom.hom = (x ≫ T.twistT.hom.hom.hom) ≫ T.norm.hom.hom := by
    intro U x
    have hx : x ≫ T.R.v.hom.hom ≫ T.image.hom.hom ∈
        (SubgroupFunctor.range (kernelι T.norm)).carrier U := by
      rw [T.quotient.2.2.2, SubgroupFunctor.mem_range]
      exact ⟨x ≫ T.R.v.hom.hom, Category.assoc _ _ _⟩
    rw [mem_range_kernelι_iff, T.difference U x, MonObj.mul_comp, GrpObj.inv_comp,
      mul_inv_eq_one] at hx
    exact hx
  apply Langlands.GroupScheme.hom_ext_points
  intro U x
  rw [key U x]
  rfl

theorem geomTwist_comp_norm :
    T.geomTwist.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm := by
  rw [geomTwist_hom, ← Functor.map_comp]
  exact congrArg (fun f => (CommGroupScheme.baseChange (toAlgebraicClosure F)).map
    (Additive.ofMul f)) T.twistT_comp_norm

theorem twist_eq_atGeom (a : T.Points) :
    T.twist a = atGeom (CommGroupScheme.groupHom T.geomTwist.hom) a :=
  rfl

variable {T}

theorem moves_of_isNormalizingPoint
    {n : rationalPoints (overClosure L.group)} {σ : geometric T.R.T ≅ geometric T.R.T}
    (hn : IsNormalizingPoint T.geomT n σ)
    (hθ : σ.hom ≫ T.geomTwist.hom = T.geomTwist.hom ≫ σ.hom)
    {ρ : geometric T.coinv ≅ geometric T.coinv}
    (hN : σ.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm ≫ ρ.hom) :
    T.Moves T (geomEquiv L.group n) (WeylPoints.torusMulAut ρ) := by
  intro a
  refine ⟨WeylPoints.torusMulAut σ a, ?_, ?_, ?_⟩
  · have hc := WeylPoints.conj_onPoints_of_isNormalizingPoint T.R.t n σ hn a
    exact hc
  · refine (WeylPoints.conj_onPoints_of_isNormalizingPoint T.R.t n σ hn (T.twist a)).trans ?_
    change T.incl (atGeom (CommGroupScheme.groupHom σ.hom)
        (atGeom (CommGroupScheme.groupHom T.geomTwist.hom) a)) =
      T.incl (atGeom (CommGroupScheme.groupHom T.geomTwist.hom)
        (atGeom (CommGroupScheme.groupHom σ.hom) a))
    rw [← GeometricRoot.atGeom_comp, ← GeometricRoot.atGeom_comp, hθ]
  · change atGeom (CommGroupScheme.groupHom ρ.hom) (onPoints T.norm a) =
      onPoints T.norm (atGeom (CommGroupScheme.groupHom σ.hom) a)
    rw [WeylPoints.onPoints_eq_atGeom, WeylPoints.onPoints_eq_atGeom, ← WeylPoints.atGeom_comp',
      ← WeylPoints.atGeom_comp']
    have h2 : (GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm ≫
        CommGroupScheme.groupHom ρ.hom = CommGroupScheme.groupHom σ.hom ≫
          (GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm :=
      congrArg CommGroupScheme.groupHom hN.symm
    rw [h2]

/-- A normalizing point of the geometric torus whose automorphism commutes with the twist and
descends through the norm carries the torus to itself. -/
theorem carries_of_isNormalizingPoint
    {n : rationalPoints (overClosure L.group)} {σ : geometric T.R.T ≅ geometric T.R.T}
    (hn : IsNormalizingPoint T.geomT n σ)
    (hθ : σ.hom ≫ T.geomTwist.hom = T.geomTwist.hom ≫ σ.hom)
    {ρ : geometric T.coinv ≅ geometric T.coinv}
    (hN : σ.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm ≫ ρ.hom) :
    T.Carries T (geomEquiv L.group n) (WeylPoints.torusMulAut ρ) := by
  refine ⟨moves_of_isNormalizingPoint hn hθ hN, ?_⟩
  have hθ' : σ.inv ≫ T.geomTwist.hom = T.geomTwist.hom ≫ σ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hθ, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hN' : σ.inv ≫ geomTorusMap T.norm = geomTorusMap T.norm ≫ ρ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hN, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h := moves_of_isNormalizingPoint (ρ := ρ.symm) hn.inv hθ' hN'
  rw [map_inv] at h
  exact h

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
