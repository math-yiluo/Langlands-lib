import Langlands.Stabilization.TwistedElliptic.RelativeShift
import Langlands.Stabilization.TwistedElliptic.InnerAlignmentProof
import Langlands.Stabilization.TwistedElliptic.InnerCorrectionProof
import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementProof
import Langlands.Stabilization.TwistedElliptic.InducedTransportProof
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry

/-! # Lifting relative transport to the ambient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Adelic Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace TorusResolution

variable {F : Type u} [Field F] [NumberField F] {G I : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}

namespace Alignment.Correction

variable {e : Geom G → Geom G} {A : R.Alignment S e} (B : A.Correction)

private theorem actT_wide (σ : Gal F) (x : WidePoints R.T.toGrp) :
    action S.T.toGrp σ (atWide A.t.hom x) = atWide A.t.hom (action R.T.toGrp σ x) *
      wideMap S.r (wideMap S.f (atWide (B.Z σ) (action R.T.toGrp σ x)) *
        atWide (B.V σ) (action R.V.toGrp σ (wideMap R.v x))) := by
  rw [action_atWide_of_geom R.maxT.1 S.maxT.1 σ A.t.hom (B.twistT σ) (B.twistT_apply σ),
    action_wideMap]
  simp only [twistT, atWide_mul, atWide_comp, atWide_baseChange]

/-- Evaluate the corrected alignment on adelic classes, keeping the map
of ambient tori and the correction on its whole source. -/
def toRelativeLift : R.RelativeLift S where
  φ := B.transport
  t := atClasses A.t.hom
  Z σ := (atClasses (B.Z σ)).comp (classAction R.T σ)
  lcZ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      exact (B.lcZ.prodMk (AdelicCoefficient.isLocallyConstant_points R.T R.maxT.1 y)).comp
        fun p => proj S.Ssc (atWide p.1 p.2)
  bijA := classes_bijective A.a _ (fun _ => rfl)
  bijB := classes_bijective A.b _ (fun _ => rfl)
  bijC := classes_bijective A.c _ (fun _ => rfl)
  bijT := classes_bijective A.t _ (fun _ => rfl)
  squareR x := by
    induction x using QuotientGroup.induction_on with
    | _ y => exact congrArg (proj S.T) (A.cover_wide y)
  squareV x := by
    induction x using QuotientGroup.induction_on with
    | _ y => exact congrArg (proj S.V) (A.quotient_wide y).symm
  squareU σ x := by
    induction x using QuotientGroup.induction_on with
    | _ y => exact congrArg (fun z => proj S.Ssc (atWide (B.Z σ) z)) (action_wideMap R.r σ y)
  actT σ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.T) (B.actT_wide σ y)
      rw [map_mul (proj S.T)] at h
      exact h
  actZ σ τ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.Ssc) (B.secondZ_wide σ τ y)
      rw [map_div (proj S.Ssc), map_mul (proj S.Ssc)] at h
      exact h

end Alignment.Correction

omit [NumberField F] in
private theorem geomIso_refl (x : Geom G) : geomIso (Iso.refl (overClosure G)) x = x := by
  change geomEquiv G (rationalPoints.map (𝟙 (overClosure G)) ((geomEquiv G).symm x)) = x
  exact (geomEquiv G).apply_symm_apply x

/-- For the identity comparison of pairs the normalizers are the Galois
translates of the aligning conjugator multiplied by its inverse. -/
theorem relativeLift_of_pair (R S : TorusResolution i) (P : AdelicPair S)
    (hprod : ∀ x : Geom G, x ∈ (SubgroupFunctor.range i).carrier _ →
      ∃ z : Geom G, IsCentralPoint z ∧ ∃ y : Geom (identityComponent I),
        z * onPoints (identityComponentι I ≫ i) y = x) : Nonempty (R.RelativeLift S) := by
  obtain ⟨A⟩ := alignment_of_square R S (e := Iso.refl _) (d := Iso.refl _) (by simp)
  let n (σ : Gal F) := onPoints i ((σ • A.k) * A.k⁻¹)
  have hl : IsLocallyConstant n :=
    (StableIndexCount.smul_locallyConstant I A.k).comp (fun k => onPoints i (k * A.k⁻¹))
  have ha (σ : Gal F) (x : Geom R.T.toGrp) : onPoints S.t (σ • geomIso A.t x) =
      n σ * onPoints S.t (geomIso A.t (σ • x)) * (n σ)⁻¹ := by
    rw [onPoints_smul, A.ambient, A.ambient, geomIso_refl, geomIso_refl, onPoints_smul,
      smul_mul', smul_mul', smul_inv']
    simp only [n, map_mul, map_inv, onPoints_smul]
    group
  obtain ⟨B⟩ := InnerCorrection.correction_of_normalizers A P n hl
    (fun σ => ⟨_, rfl⟩) ha (fun hn => S.ker_divisible_mod_center_of_product hprod hn)
  exact ⟨B.toRelativeLift⟩

end TorusResolution

/-- The stable centralizer admits relative lifts between any two resolutions. -/
theorem relativeLift : RelativeLiftStatement.{u} := by
  intro F _ _ G hG θ p hp R S
  obtain ⟨P⟩ := adelicEnlargement hG θ p hp S
  apply R.relativeLift_of_pair S P
  intro x hx
  obtain ⟨z, hz, d, hd, he⟩ :=
    ((stableCentralizer hG θ p).2.2.2.2.1 (AlgebraicClosure F) x).mp hx
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp (range_identityComponent_full_le hG θ p _ hd)
  exact ⟨z, hz.1, y, (congrArg (z * ·) hy).trans he⟩

end Langlands.Stabilization.TwistedElliptic
