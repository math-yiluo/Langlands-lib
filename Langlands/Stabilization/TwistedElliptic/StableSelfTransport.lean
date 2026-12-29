import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.Stabilization.TwistedElliptic.TransportCalculus

/-! # A comparison with the identity transport for stable conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Adelic TorusResolution

universe u

namespace SpecialIndexProof

section

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

private theorem geomIso_id (x : Geom G) :
    geomIso (Iso.refl (overClosure G)) x = x := by
  change geomEquiv G (rationalPoints.map (𝟙 (overClosure G)) ((geomEquiv G).symm x)) = x
  exact (geomEquiv G).apply_symm_apply x

private theorem atGeom_zero (x : Geom G) :
    atGeom (0 : overClosure G ⟶ overClosure H) x = 1 := by
  rw [atGeom, rationalPoints.map_apply, Grp.zero_hom, Mon.zero_hom, ← Hom.one_def,
    MonObj.comp_one, map_one]

private theorem atWide_zero [NumberField F] (x : WidePoints G) :
    atWide (0 : overClosure G ⟶ overClosure H) x = 1 := by
  rw [atWide, Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one, map_one]

end

section

variable {F : Type u} [Field F] [NumberField F]
  {G I : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G}
  (R : TorusResolution i) {e : Geom G → Geom G}
  (v : Geom I) (he : ∀ g, e g = (onPoints i v)⁻¹ * g * onPoints i v)

/-- With the compensating point `v`, the alignment acts by the identity on
the four tori. -/
private def selfAlignment (he : ∀ g, e g = (onPoints i v)⁻¹ * g * onPoints i v) :
    R.Alignment R e where
  k := v
  t := Iso.refl _
  a := Iso.refl _
  b := Iso.refl _
  c := Iso.refl _
  ambient x := by rw [geomIso_id, he]; group
  cover x := by rw [geomIso_id, geomIso_id]
  stable x := by rw [geomIso_id, geomIso_id]
  quotient x := by rw [geomIso_id, geomIso_id]

private def selfCorrection : (selfAlignment R v he).Correction where
  Z _ := 0
  V _ := 0
  W _ _ := 0
  lcZ := IsLocallyConstant.const _
  lcV := IsLocallyConstant.const _
  lcW := IsLocallyConstant.const _
  center _ _ _ _ := atGeom_zero _
  discrepancy _ _ := by simp [selfAlignment, geomIso_id, atGeom_zero]
  second _ _ _ := by simp [atGeom_zero]

private theorem selfInduces :
    (selfAlignment R v he).Induces (selfCorrection R v he)
      (CoeffComplex.Transport.refl R.tori.classes) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun σ x => ?_, fun σ x => ?_, fun σ τ x => ?_⟩
  all_goals
    simp only [selfAlignment, selfCorrection, CoeffComplex.Transport.refl, Iso.refl_hom,
      atWide_id, atWide_zero, map_one]
    rfl

end

set_option maxHeartbeats 800000 in
/-- An identification by a point of the stable subgroup induces the identity
on the full relative class group. -/
theorem transports_of_mem (hCor : InnerCorrectionStatement.{u})
    (hInd : InducedTransportStatement.{u}) (hHom : InnerHomotopyStatement.{u})
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    (X : SpecialData D) (t : Geom L.group) (ht : t ∈ L.I X.point)
    (h : D.Identifies X.point X.point t) :
    X.Transports X t (ContinuousMulEquiv.refl _) := by
  refine ⟨h, ?_⟩
  rw [← X.model.range_onPoints] at ht
  obtain ⟨v, hv⟩ := ht
  let e := (overClosure L.group).innerIso ((geomEquiv L.group).symm t⁻¹)
  have hcomp : InnerComparison X.model.i X.point e := h.innerComparison X.model X.model
  have he : ⇑(geomIso e) = (fun g => t⁻¹ * g * t) := by
    funext g
    unfold e
    rw [InnerFormTransport.geomIso_innerIso, inv_inv]
  have hv' : ∀ g, geomIso e g = (onPoints X.model.i v)⁻¹ * g * onPoints X.model.i v := by
    intro g
    rw [he, hv]
  rw [← he]
  let hL := L.quasiSplit.isConnectedReductive
  refine ⟨⟨selfAlignment X.R v hv'⟩, fun A => ⟨hCor hL X.model e hcomp X.R X.R A,
    fun B => ⟨hInd X.R X.R _ A B, fun φ hφ z => ?_⟩⟩⟩
  obtain ⟨H⟩ := hHom hL X.model e hcomp X.R X.R A _ B _ φ _ hφ (selfInduces X.R v hv')
  rw [H.onH0_eq, CoeffComplex.Transport.onH0_refl]
  rfl

end SpecialIndexProof

end Langlands.Stabilization.TwistedElliptic
