import Langlands.Stabilization.TwistedElliptic.EnlargedCorrection
import Langlands.Stabilization.TwistedElliptic.EnlargedTorusParts

/-! # Transporting the two homotopy identities to the enlarged torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom H} {A : R.Alignment S e} (B : A.Correction) (P : AdelicPair R)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem enlarged_second (Z : Gal F → (overClosure P.T.toGrp ⟶ overClosure S.Ssc.toGrp))
    (hZ : ∀ σ t x, P.HasPart (onPoints P.t t) (onPoints R.t x) → atGeom (Z σ) t = atGeom (B.Z σ) x)
    (σ τ : Gal F) (t : WidePoints P.T.toGrp) :
    action S.Ssc.toGrp σ (atWide (Z τ) (action P.T.toGrp τ t)) =
      atWide (Z (σ * τ)) (action P.T.toGrp (σ * τ) t) /
        (atWide (B.W σ τ) (action R.V.toGrp (σ * τ) (wideMap P.v t)) *
          atWide (Z σ) (action P.T.toGrp σ (action P.T.toGrp τ t))) := by
  let g := Z (σ * τ) / (((bc).map P.v ≫ B.W σ τ) * Z σ)
  have hg : ∀ y, atGeom g (σ • y) = σ • atGeom (Z τ) y := by
    intro y
    obtain ⟨u, rfl⟩ := (MulAction.bijective τ).surjective y
    obtain ⟨x, hx⟩ := P.exists_torus_part u
    have hv : onPoints P.v u = onPoints R.v x := hx.quotient
    rw [hZ _ _ _ (hx.smul_torus τ), B.secondZ]
    simp only [g, atGeom_div, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
      onPoints_smul, mul_smul, hv]
    rw [hZ _ _ _ ((hx.smul_torus τ).smul_torus σ), hZ _ _ _ ((hx.smul_torus τ).smul_torus σ)]
  rw [action_atWide_of_geom P.maxT.1 S.maxSsc.1 σ (Z τ) g hg]
  have hv : action R.V.toGrp (σ * τ) (wideMap P.v t) =
      wideMap P.v (action P.T.toGrp (σ * τ) t) := (map_action P.v _ t).symm
  rw [hv, map_mul (action P.T.toGrp)]
  simp only [g, atWide_div, atWide_mul, atWide_comp, atWide_baseChange]
  rfl

/-- The first correction on an arbitrary enlarged source torus. -/
theorem enlargedCorrection : EnlargedCorrectionStatement.{u} := by
  intro F _ _ G H I J _ _ _ _ i j R S e A B φ hφ P
  choose Z hr hZ using fun σ => P.extend_torus S.maxSsc.1 (B.Z σ) (B.center σ)
  have hl : IsLocallyConstant Z := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [B.lcZ.eventually_eq σ] with τ hτ
    apply hom_ext_geom_torus P.maxT.1 S.maxSsc.1
    intro t
    obtain ⟨x, hx⟩ := P.exists_torus_part t
    rw [hZ _ _ _ hx, hZ _ _ _ hx, hτ]
  let z : Gal F → Classes P.T →* Classes S.Ssc := fun σ =>
    (QuotientGroup.map _ _ (wideTransport (Z σ)) (by
      rintro _ ⟨x, rfl⟩
      exact atWide_diagonal_mem (Z σ) x)).comp (classAction P.T σ)
  have hz : ∀ σ t, z σ (proj P.T t) = proj S.Ssc
      (atWide (Z σ) (action P.T.toGrp σ t)) := fun _ _ => rfl
  refine ⟨Z, ⟨z, ?_, ?_, ?_⟩, hl, hZ, hz⟩
  · intro t
    induction t using QuotientGroup.induction_on with
    | _ x =>
      exact (hl.prodMk (AdelicCoefficient.isLocallyConstant_points P.T P.maxT.1 x)).comp
        fun p => proj S.Ssc (atWide p.1 p.2)
  · intro σ b
    induction b using QuotientGroup.induction_on with
    | _ x =>
      change z σ (proj P.T (wideMap (R.r ≫ P.incl) x)) = φ.U σ (proj R.Tsc x)
      rw [hz, hφ.2.2.2.1, ← wideMap_action, wideMap_comp, ← atWide_baseChange,
        ← atWide_comp, hr]
  · intro σ τ t
    induction t using QuotientGroup.induction_on with
    | _ x =>
      have hw : (φ.W σ τ (proj R.V (wideMap P.v x)) : Classes S.Ssc) =
          proj S.Ssc (atWide (B.W σ τ) (action R.V.toGrp (σ * τ) (wideMap P.v x))) :=
        hφ.2.2.2.2.2 σ τ (wideMap P.v x)
      have he := congrArg (proj S.Ssc) (enlarged_second B P Z hZ σ τ x)
      rw [map_div, map_mul (proj S.Ssc), ← hw] at he
      exact he

end Langlands.Stabilization.TwistedElliptic.TorusResolution
