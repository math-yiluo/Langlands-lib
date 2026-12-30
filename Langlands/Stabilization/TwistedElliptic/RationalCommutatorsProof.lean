import Langlands.Stabilization.TwistedElliptic.RationalCommutators
import Langlands.Stabilization.TwistedElliptic.AlignedCommutatorsProof
import Langlands.Stabilization.TwistedElliptic.EnlargedCorrectionProof
import Langlands.Stabilization.TwistedElliptic.FixedTateClasses

/-! # The commutators at a rational base point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1 SpecialPrenormInner TestIso

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace RationalCommutators

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    {P : Enlargement M R} {w : Geom L.group}
    (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))

private theorem torus (x : Geom T.T.toGrp) :
    geomIso (transport D (onPoints M.i A.k * w)) (onPoints T.t x) = onPoints R.t (geomIso A.t x) := by
  rw [geomIso_transport, A.ambient]
  group

variable {A} (N : A.GeometricMaps)

private theorem projected (m : Geom T.CI) :
    geomIso (transport D (onPoints M.i A.k * w)) (onPoints (T.lift ≫ T.πG ≫ T.dG) m) =
      onPoints (R.lift ≫ R.πG ≫ R.dG) (geomIso N.covers.stable m) := by
  rw [StableIndexCount.onPoints_comp, StableIndexCount.onPoints_comp R.lift]
  rw [WeylPoints.geomIso_eq_atGeom, WeylPoints.geomIso_eq_atGeom N.covers.stable,
    WeylPoints.onPoints_eq_atGeom (T.πG ≫ T.dG), WeylPoints.onPoints_eq_atGeom T.lift,
    WeylPoints.onPoints_eq_atGeom (R.πG ≫ R.dG), WeylPoints.onPoints_eq_atGeom R.lift]
  simp only [← WeylPoints.atGeom_comp', Category.assoc, ← N.covers.squareG]
  rw [← Category.assoc, ← N.covers.square, Category.assoc]

private theorem stable_diagonal (hG : IsConnectedReductive G) (m : Geom T.CI) :
    (N.tests hG).covers.stable (diagonal T.CI m) = diagonal R.CI (geomIso N.covers.stable m) := by
  change (ofClosure N.covers.stable).wide _ = _
  rw [ofClosure_wide]
  exact FixedTate.diagonal_transport N.covers.stable.hom m

private theorem cancel_tori {H : Type*} [Group H] {b k s x y : H}
    (hb : Commute b y) (hs : Commute s x) (h : b * k * s * x * (b * k * s)⁻¹ = y) :
    k * x * k⁻¹ = y := by
  calc
    _ = b⁻¹ * (b * k * s * x * (b * k * s)⁻¹) * b := by
      rw [mul_assoc (b * k) s x, hs.eq]
      group
    _ = _ := by rw [h, hb.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]

private theorem injective (P : Enlargement M R) : Function.Injective P.constantPoint := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  have hinj : Function.Injective (diagonal L.group) :=
    CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
      (S := F) (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F))
  exact (TransporterConcrete.wideMap_injective P.closedJ).comp hinj

private theorem constant_torus (P : Enlargement M R) (x : Geom R.T.toGrp) :
    P.constantPoint (onPoints R.t x) = wideMap P.t (wideMap P.incl (diagonal R.T.toGrp x)) := by
  rw [← wideMap_comp, P.incl_spec, wideMap_comp, wideMap_diagonal]
  rfl

private theorem constant_cover (P : Enlargement M R) (m : Geom R.CI) :
    P.constantPoint (onPoints (R.lift ≫ R.πG ≫ R.dG) m) = wideMap P.stableCover (diagonal R.CI m) := by
  change wideMap P.j (diagonal L.group _) = _
  rw [wideMap_diagonal, wideMap_diagonal]
  apply congrArg (diagonal P.H)
  change onPoints P.j (onPoints _ m) = onPoints P.stableCover m
  rw [← StableIndexCount.onPoints_comp]
  simp only [Enlargement.stableCover, Enlargement.ambientCover, Category.assoc]

private theorem conjugates (O : P.Factorization D (P.constantPoint (onPoints M.i A.k * w)))
    (σ : Gal F) (m : Geom R.CI) (hm : diagonal R.CI m = O.k σ) (x : Geom T.T.toGrp) :
    let g := onPoints (R.lift ≫ R.πG ≫ R.dG) m
    g * onPoints R.t (σ • geomIso A.t x) * g⁻¹ = onPoints R.t (geomIso A.t (σ • x)) := by
  have h := geomIso_transport_smul D (onPoints M.i A.k * w) σ (onPoints T.t x)
  rw [← onPoints_smul, torus A, torus A, ← onPoints_smul] at h
  have hh := congrArg P.constantPoint h.symm
  rw [map_mul, map_mul, map_inv, ← RationalGeometric.discrepancy, O.discrepancy_eq] at hh
  dsimp only
  apply injective P
  rw [map_mul, map_mul, map_inv, constant_cover, hm]
  refine cancel_tori ?_ ?_ hh
  · obtain ⟨b, hb⟩ := (enlargementCentre P).2.1 _ (O.centerJ σ)
    change onPoints R.t b = O.b σ at hb
    rw [← hb]
    exact (Commute.all b _).map ((P.constantPoint).comp (onPoints R.t))
  · rw [constant_torus, Enlargement.stableTorus, wideMap_comp]
    exact (Commute.all _ _).map (wideMap P.t)

end RationalCommutators

theorem rationalCommutators : RationalCommutatorsStatement.{u} := by
  intro F _ _ G hG θ L D q M p w _ T R A B φ hφ P Q N O hO _
  refine alignedCommutators enlargedCorrection A B φ hφ Q (N.tests hG).covers
    (geomIso (transport D (onPoints M.i A.k * w))) (RationalCommutators.torus A) O.k ?_
  intro σ
  obtain ⟨n, hn⟩ := hO.k σ
  obtain ⟨m, rfl⟩ := (geomIso N.covers.stable).surjective n
  refine ⟨m, (RationalCommutators.stable_diagonal N hG m).trans hn, ?_⟩
  rw [RationalCommutators.projected N]
  exact RationalCommutators.conjugates (A := A) O σ _ hn

end Langlands.Stabilization.TwistedElliptic
