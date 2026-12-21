import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareTransport
import Langlands.TraceFormula.TwistedDiscrete.InducingFormPullbackStatement
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicCharacterParameterPullback
import Langlands.Global.InfinitePlaceLeviIwasawaBaseChange

/-! # Character transport and the image Iwasawa compact -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y X' Y' : InducingParabolic D M}

local notation "Ad" => AdelicGroupPoints F G

variable {tauA : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
variable (H : X.Transport Y tauA) (H' : X'.Transport Y' tauA)

private theorem radical_norm (Z : InducingParabolic D M) :
    parabolicUnipotentImage F Z.p Z.iU ≤ normOneSubgroup F G := by
  rintro _ ⟨u, rfl⟩
  apply (characterLog_eq_zero_iff F G _).mp
  change characterLog F G (map F Z.U G (Z.iU ≫ Z.p) u) = 0
  rw [characterLog_map, characterLog_eq_zero_of_isUnipotent
    Z.hUR.isGeometricUnipotentRadical.2.2.2.1, map_zero]

include H in
private theorem continuous_transport : Continuous tauA := by
  rw [show (⇑tauA) = ⇑(map F G G H.ambient.hom) from (funext H.adelic).symm]
  exact (map F G G H.ambient.hom).continuous

include H H' in
theorem character (ω ξ : Ad →* Circle)
    (hω : ∀ x ∈ parabolicQuotientSubgroup F X'.p X'.iU X'.l, ω x = 1)
    (hr : ∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, ω x = 1)
    (cω : Continuous ω) (cξ : Continuous ξ) (hξ : ∀ x ∈ normOneSubgroup F G, ξ x = 1)
    (law : ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ξ (tauA z) = ξ z * ω z) :
    let χ := (ξ * ω) / ξ.comp tauA.toMonoidHom
    Continuous χ ∧ (∀ z ∈ RestrictionSplitCentre.canonicalRationalSubgroup F G, χ z = 1) ∧
      ∀ r ∈ parabolicUnipotentImage F X'.p X'.iU, χ r = 1 := by
  let χ := (ξ * ω) / ξ.comp tauA.toMonoidHom
  have hχ (x) : χ x = (ξ x * ω x) / ξ (tauA x) := rfl
  have cA : ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, χ z = 1 :=
    fun z hz => div_eq_one.mpr (law z hz).symm
  have cR : ∀ z ∈ AdelicGroupPoints.rationalSubgroup F G, χ z = 1 := by
    intro z hz
    rw [hχ, hr z hz, hξ z (rationalSubgroup_le_normOneSubgroup F G hz), one_mul]
    obtain ⟨r, rfl⟩ := hz
    rw [show tauA _ = _ from (H.adelic _).symm, map_rational_eq_rational,
      hξ _ (rationalSubgroup_le_normOneSubgroup F G ⟨_, rfl⟩), div_one]
  have hk : RestrictionSplitCentre.canonicalRationalSubgroup F G ≤ χ.ker :=
    sup_le (fun z hz => cA z hz) (fun z hz => cR z hz)
  refine ⟨(cξ.mul cω).div' (cξ.comp (continuous_transport H)), fun _ hz => hk hz, ?_⟩
  intro r hr'
  change χ r = 1
  rw [hχ, hω _ (Subgroup.mem_sup_left hr'), hξ _ (radical_norm X' hr'),
    hξ _ (radical_norm Y' ((radical_mem H' r).mpr hr')), mul_one, div_one]

include H in
private theorem inverse (g : Ad) : map F G G H.ambient.inv g = tauA.symm g := by
  apply tauA.injective
  rw [← H.adelic, ← map_comp_apply_of_hom, Iso.inv_hom_id, MulEquiv.apply_symm_apply]
  change g ≫ 𝟙 G.X = g
  exact Category.comp_id _

private theorem map_factor {q : AdelicGroupPoints F X.P} {k g : Ad}
    (hg : map F X.P G X.p q * k = g) :
    map F Y.P G Y.p (map F X.P Y.P H.parabolic.hom q) * tauA k = tauA g := by
  rw [← hg, map_mul, ← map_comp_apply_of_hom, ← H.mapP, map_comp_apply_of_hom, H.adelic]

include H in
theorem imageCompact :
    IsIwasawaCompact Y.p (D.K.map tauA.toMonoidHom) ∧
    IsMaximalCompactSubgroup F G (D.K.map tauA.toMonoidHom) := by
  have cinv : Continuous tauA.symm := by
    rw [← funext (inverse H)]
    exact (map F G G H.ambient.inv).continuous
  let e : Ad ≃ₜ* Ad :=
    { tauA with continuous_toFun := continuous_transport H, continuous_invFun := cinv }
  have hmax : IsMaximalCompactSubgroup F G (D.K.map tauA.toMonoidHom) :=
    CompactIwasawa.IsMaximalCompact.map D.hmax e
  refine ⟨⟨hmax.1, Set.eq_univ_of_forall fun g => ?_⟩, hmax⟩
  obtain ⟨x, rfl⟩ := tauA.surjective g
  obtain ⟨q, k, hk, hg⟩ := X.hK.exists_eq x
  exact ⟨_, ⟨_, rfl⟩, tauA k, ⟨k, hk, rfl⟩, map_factor H hg⟩

set_option maxHeartbeats 1400000 in
include H in
theorem form (pull : InducingFormPullbackStatement)
    (hL : IsIwasawaCompact Y.p (D.K.map tauA.toMonoidHom))
    (χ : Ad →* Circle) (hc : Continuous χ)
    (hr : ∀ z ∈ RestrictionSplitCentre.canonicalRationalSubgroup F G, χ z = 1)
    (v : Ad → ℂ) (hv : X.IsForm v) :
    IsSquareIntegrableInducedForm (D.K.map tauA.toMonoidHom) hL.isCompact D.rho D.hsmooth
      D.hcalc Y.p Y.iU Y.l (transportSection tauA χ v) := by
  let L := D.K.map tauA.toMonoidHom
  have hmax := (imageCompact H).2
  obtain ⟨meas, hμ, hμ'⟩ := iwasawaCompatibleMeasureExistence F G Y.P M Y.U Y.A Y.p Y.iU Y.l Y.a
    Y.r D.hG Y.hUR L hL hmax
  let D' : InductionData F G := { D with K := L, hmax := hmax }
  let Z : InducingParabolic D' M :=
    { Y with hK := hL, μM := meas, haar := hμ, hμM := hμ' }
  have ep : H.parabolic.inv ≫ X.p = Y.p ≫ H.ambient.inv := by
    rw [← cancel_mono H.ambient.hom, Category.assoc, H.mapP, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have em : Y.l ≫ H.parabolic.inv = H.levi.inv ≫ X.l := by
    rw [← cancel_mono H.parabolic.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, H.mapM, Iso.inv_hom_id_assoc]
  have eu : Y.iU ≫ H.parabolic.inv = H.radical.inv ≫ X.iU := by
    rw [← cancel_mono H.parabolic.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, H.mapU, Iso.inv_hom_id_assoc]
  have ek (g : Ad) : map F G G H.ambient.inv g ∈ D.K ↔ g ∈ L := by
    rw [inverse H]
    constructor
    · exact fun hg => ⟨_, hg, tauA.apply_symm_apply g⟩
    · rintro ⟨a, ha, rfl⟩
      exact (tauA.symm_apply_apply a).symm ▸ ha
  have he : transportSection tauA χ v = packetPullback H.ambient χ v := by
    funext g
    change _ = (χ (map F G G H.ambient.inv g) : ℂ) * v (map F G G H.ambient.inv g)
    rw [inverse H]; rfl
  rw [he]
  exact (pull X Z H.ambient H.parabolic.symm H.levi.symm H.radical.symm
    ep em eu ek χ hc hr v).mp hv

theorem twist (hL : IsIwasawaCompact Y.p (D.K.map tauA.toMonoidHom))
    (χ : Ad →* Circle) (v : Ad → ℂ) (s : ComplexCharacterParameter F Y.P) (g : Ad) :
    hL.parameterTwist (transportSection tauA χ v) s (tauA g) =
      (χ g : ℂ) * X.hK.parameterTwist v (parameterRestrict H.parabolic.hom s) g := by
  obtain ⟨q, k, hk, hg⟩ := X.hK.exists_eq g
  unfold IsIwasawaCompact.parameterTwist IsIwasawaCompact.heightPower transportSection
  rw [MulEquiv.symm_apply_apply, X.hK.height_eq hk hg,
    hL.height_eq (show tauA k ∈ D.K.map tauA.toMonoidHom from ⟨k, hk, rfl⟩) (map_factor H hg),
    mul_assoc, characterLog_map, complexParameterPairing_parameterRestrict]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare
