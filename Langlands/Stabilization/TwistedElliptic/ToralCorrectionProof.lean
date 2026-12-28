import Langlands.Stabilization.TwistedElliptic.ToralCorrection
import Langlands.Stabilization.TwistedElliptic.CorrectionSecond
import Langlands.Stabilization.TwistedElliptic.CorrectionClasses
import Langlands.Stabilization.TwistedElliptic.InnerAction
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof

/-! # Extending the correction to classes of the ambient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 GaloisPointComparison Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]

omit [NumberField F] in
private theorem conjugate_eq_of_geom {K : Type u} [Field K] [Algebra F K] [IsAlgClosed K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) (σ : K ≃ₐ[F] K) (f g : baseChanged F K G ⟶ baseChanged F K H)
    (h : ∀ x, rationalPoints.map g (rationalConjugate F K G σ x) =
        rationalConjugate F K H σ (rationalPoints.map f x)) :
    descentConjugate (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f = g := by
  have hGK := IsConnectedReductive.baseChange_fieldPoint hG (baseMap F K)
  have hHK := IsConnectedReductive.baseChange_fieldPoint hH (baseMap F K)
  have := hGK.smooth
  have := hHK.isAffineHom
  have : IsReduced (baseChanged F K G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ (baseChanged F K G).X.hom
  refine ext_of_points _ _ fun x => ?_
  obtain ⟨y, rfl⟩ := (rationalConjugate F K G σ).surjective x
  exact (map_descentConjugate_rationalConjugate σ f y).trans (h y).symm

omit [NumberField F] in
private theorem geom_conjugate {G H : GroupScheme (Spec (CommRingCat.of F))}
    (σ : Gal F) (f g : overClosure G ⟶ overClosure H)
    (h : ∀ x, atGeom g (σ • x) = σ • atGeom f x) (w : rationalPoints (overClosure G)) :
    rationalPoints.map g (rationalConjugate F (AlgebraicClosure F) G σ w) =
      rationalConjugate F (AlgebraicClosure F) H σ (rationalPoints.map f w) := by
  apply (geomEquiv H).injective
  have hg (C : GroupScheme (Spec (CommRingCat.of F))) (a : rationalPoints (overClosure C)) :
      geomEquiv C (rationalConjugate F (AlgebraicClosure F) C σ a) = σ • geomEquiv C a :=
    baseChangeCoeffEquiv_rationalConjugate F (AlgebraicClosure F) C σ a
  have hp := h (geomEquiv G w)
  unfold atGeom at hp
  rw [← hg, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, ← hg] at hp
  exact hp

/-- Check a Galois conjugacy identity on geometric torus points and use
it on geometric adelic points. -/
theorem action_atWide_of_geom {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (σ : Gal F)
    (f g : overClosure T.toGrp ⟶ overClosure U.toGrp)
    (h : ∀ x, atGeom g (σ • x) = σ • atGeom f x) (x : WidePoints T.toGrp) :
    action U.toGrp σ (atWide f x) = atWide g (action T.toGrp σ x) := by
  have he := conjugate_eq_of_geom hT.isConnectedReductive_of_fieldSplitting
    hU.isConnectedReductive_of_fieldSplitting σ f g (geom_conjugate σ f g h)
  exact action_wideTransport_of_eq σ f g he x

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

variable {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom H} {A : R.Alignment S e} (B : A.Correction)

namespace Alignment.Correction

include B

theorem secondZ_wide (σ τ : Gal F) (x : WidePoints R.T.toGrp) :
    action S.Ssc.toGrp σ (atWide (B.Z τ) (action R.T.toGrp τ x)) =
      atWide (B.Z (σ * τ)) (action R.T.toGrp (σ * τ) x) /
        (atWide (B.W σ τ) (action R.V.toGrp (σ * τ) (wideMap R.v x)) *
          atWide (B.Z σ) (action R.T.toGrp σ (action R.T.toGrp τ x))) := by
  let g := B.Z (σ * τ) / (((bc).map R.v ≫ B.W σ τ) * B.Z σ)
  have hg : ∀ y, atGeom g (σ • y) = σ • atGeom (B.Z τ) y := by
    intro y
    obtain ⟨z, rfl⟩ := (MulAction.bijective τ).surjective y
    rw [B.secondZ]
    simp only [g, atGeom_div, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom, onPoints_smul, mul_smul]
  rw [action_atWide_of_geom R.maxT.1 S.maxSsc.1 σ (B.Z τ) g hg]
  have hv : action R.V.toGrp (σ * τ) (wideMap R.v x) =
      wideMap R.v (action R.T.toGrp (σ * τ) x) := (map_action R.v _ x).symm
  rw [hv, map_mul (action R.T.toGrp)]
  simp only [g, atWide_div, atWide_mul, atWide_comp, atWide_baseChange]
  rfl

end Alignment.Correction

/-- The semilinear first correction acts on the full ambient torus before
restriction along the covering map. -/
theorem toralCorrection : ToralCorrectionStatement.{u} := by
  intro F _ _ G H I J _ _ _ _ i j R S e A B φ hφ
  let Z : Gal F → Classes R.T →* Classes S.Ssc := fun σ =>
    (QuotientGroup.map _ _ (wideTransport (B.Z σ)) (by
      rintro _ ⟨x, rfl⟩
      exact atWide_diagonal_mem (B.Z σ) x)).comp (classAction R.T σ)
  have hz : ∀ σ x, Z σ (proj R.T x) = proj S.Ssc
      (atWide (B.Z σ) (action R.T.toGrp σ x)) := fun _ _ => rfl
  refine ⟨⟨Z, ?_, ?_, ?_⟩, hz⟩
  · intro t
    induction t using QuotientGroup.induction_on with
    | _ x =>
      exact (B.lcZ.prodMk (AdelicCoefficient.isLocallyConstant_points R.T R.maxT.1 x)).comp
        fun p => proj S.Ssc (atWide p.1 p.2)
  · intro σ b
    induction b using QuotientGroup.induction_on with
    | _ x =>
      change Z σ (proj R.T (wideMap R.r x)) = φ.U σ (proj R.Tsc x)
      rw [hz, hφ.2.2.2.1]
      exact congrArg (fun z => proj S.Ssc (atWide (B.Z σ) z)) (map_action R.r σ x).symm
  · intro σ τ t
    induction t using QuotientGroup.induction_on with
    | _ x =>
      have hw : (φ.W σ τ (proj R.V (wideMap R.v x)) : Classes S.Ssc) =
          proj S.Ssc (atWide (B.W σ τ) (action R.V.toGrp (σ * τ) (wideMap R.v x))) :=
        hφ.2.2.2.2.2 σ τ (wideMap R.v x)
      have he := congrArg (proj S.Ssc) (B.secondZ_wide σ τ x)
      rw [map_div, map_mul (proj S.Ssc), ← hw] at he
      exact he

end Langlands.Stabilization.TwistedElliptic.TorusResolution
