import Langlands.Stabilization.TwistedElliptic.CharacterTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicLift

/-! # Geometric conditions for recovery by a character -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot WeylPoints Elliptic Elliptic.DualRealization Elliptic.AdelicLocalization
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
  TorusDual TorusClass Coefficient StandardModel
open Elliptic.GlobalTateNakayama TorusClass.AtLevel
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {Idx : Type*} {V : Idx → Type*} [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)]
  {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {A A' : EllipticEndoscopy L} {B : TwistedMatrixLGroup S.WeilGroup}
  {b : S.WeilGroup → ComplexGL B.n} {U U' : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group U')
  (hp : Q.projection = S.toGalois.toMonoidHom) {K : Level F}
  (i : ∀ j, V j →ₜ* S.WeilGroup) (ht : SplitsAt A'.E.torus.R.T K)
  (hP : P.AmbientMarking) (hQ : Q.AmbientMarking) (N : Q.NormalSection)
  (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
  (hp' : P.projection = Q.projection)
  {e : A.Mark ≅ A'.Mark} {C : A.I.Space ≃ₜ* A'.I.Space}

local notation "D₀" => Q.characterDatum S hp i ht hQ N
local notation "D" => GlobalEndoscopicDatum.ofDatum P.cocycle U i

open GaloisH1 Endoscopy.TransferFactor
open private dual_ext full_align carries_of_squares conjugate_twist from
  Langlands.Stabilization.TwistedElliptic.MarkedAmbient
open private discrepancy_eq aligns_conj weyl_of_aligns marked_lift from
  Langlands.Stabilization.TwistedElliptic.MarkedGalois
open private refl from Langlands.Stabilization.TwistedElliptic.MatrixClasses
open private pair_transport from Langlands.Stabilization.TwistedElliptic.MarkedRoots

local notation "Γ" => Gal(AlgebraicClosure F/F)
variable {χ : Q.localCharacters S hp K i} {x : ComplexGL B.n}

include hP hQ agree in
/-- Alignment in the ambient dual group already gives transport of the twisted tori. -/
theorem carries_of_aligns (hx : x ∈ B.dual) (ha : P.Aligns Q e x) :
    ∃ y, A.I.T.Carries A'.I.T y (markPoints e) := by
  obtain ⟨f,hf⟩ := full_align P Q hP hQ hx ha
  refine carries_of_squares (T := A.E.torus) (S := A'.E.torus) e f ?_ ?_ ?_
  · have h := P.ambient.model.compare A.E.torus.choice A'.E.torus.choice f
    rw [P.ambient.dual_eq, agree] at h
    refine h.mpr ⟨x⁻¹, inv_mem hx, fun z => ?_⟩
    rw [← hf z]
    group
  · apply dual_ext A.E.torus.choice A'.E.torus.choice
    intro z
    erw [← dualPullback_comp A.E.torus.choice A'.E.torus.choice A'.E.torus.choice
      f.hom A'.E.torus.geomTwist.hom z, ← dualPullback_comp A.E.torus.choice
      A.E.torus.choice A'.E.torus.choice A.E.torus.geomTwist.hom f.hom z]
    apply (P.ambient.model.isDual A.E.torus.choice).1
    apply (MulAut.conj x).injective
    simp only [MulAut.conj_apply]
    rw [hf, ← hP.twist]
    obtain ⟨c,hc⟩ := P.twistDifference_mem Q hQ hx ha
    symm
    refine conjugate_twist ((eq_mul_inv_iff_mul_eq.mp hc).symm) ?_ ?_
    · rw [← map_mul,← map_mul]
      apply congrArg Q.fullMark
      apply MonoidHom.ext
      intro v
      exact mul_comm _ _
    · rw [hf,hQ.twist]
  · apply dual_ext A.E.torus.choice A'.markedChoice
    intro z
    erw [← dualPullback_comp A.E.torus.choice A'.E.torus.choice A'.markedChoice
      f.hom (geomTorusMap A'.E.torus.norm) z, ← dualPullback_comp A.E.torus.choice
      A.markedChoice A'.markedChoice (geomTorusMap A.E.torus.norm) e.hom z]
    apply (P.ambient.model.isDual A.E.torus.choice).1
    apply (MulAut.conj x).injective
    simp only [MulAut.conj_apply]
    rw [hf, ← hQ.norm, ← hP.norm, ha]

include hp' in
private theorem simultaneous_normalLift (σ : Γ) :
    ∃ w g, P.target.LiftsAction A.markedChoice w σ g ∧
      Q.target.LiftsAction A'.markedChoice w σ (Q.normalLift w) := by
  have ho := ((torusAction_open A.markedChoice).inter (torusAction_open A'.markedChoice)).preimage
    (show Continuous (fun τ : Γ => σ * τ⁻¹) from continuous_const.mul continuous_inv)
  obtain ⟨w, hw⟩ := P.dense.exists_mem_open ho ⟨σ, by
    simp only [Set.mem_preimage, mul_inv_cancel, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨one_mem _, one_mem _⟩⟩
  obtain ⟨g,hg⟩ := marked_lift P w σ ((MonoidHom.eq_iff _).mpr (by
    rw [inv_inv]
    exact hw.1))
  have he : torusAction A'.markedChoice (Q.projection w)⁻¹ = torusAction A'.markedChoice σ⁻¹ :=
    (MonoidHom.eq_iff _).mpr (by rw [inv_inv,← hp']; exact hw.2)
  have hn := Q.normalLift_spec w
  exact ⟨w,g,hg,hn.1,fun z => by rw [← he]; exact hn.2 z⟩

private theorem character_lift_mem (χ : Q.localCharacters S hp K i) (w : S.WeilGroup) :
    (Q.translatedWeil (Q.liftCharacter S hp K χ.val).M w,w) ∈ ((D₀) χ).val.datum.group := by
  let R := Q.liftCharacter S hp K χ.val
  apply (Q.mem_translatedDatum R.M hQ (refl _) (R.sectionOfCharacter ht hQ N) _).mpr
  change Q.translatedWeil R.M w * (Q.translatedWeil R.M w)⁻¹ ∈ Q.translatedH R.M
  rw [mul_inv_cancel]
  exact (Q.translatedH R.M).one_mem

private theorem adjust_conj {G : Type*} [Group G] (a b : G) {t y : G} (hc : y * t = t * y) :
    a * (t * b)⁻¹ * y * (a * (t * b)⁻¹)⁻¹ = a * b⁻¹ * y * (a * b⁻¹)⁻¹ := by
  calc
    _ = a * b⁻¹ * (t⁻¹ * (y * t)) * (a * b⁻¹)⁻¹ := by group
    _ = _ := by rw [hc,inv_mul_cancel_left]

include hp' in
/-- The discrepancy for the inverse alignment lies in the original source Weyl group.
The translation of the Weil lift only inserts a factor centralizing the marking. -/
theorem discrepancy_of_recoversAt (hr : P.RecoversAt S Q hp i ht hQ N e χ) (σ : Γ) :
    A'.I.discrepancy A.I (markPoints e).symm σ ∈ A.I.Weyl := by
  obtain ⟨x,hx,ha⟩ := hr
  have ha' : Q.Aligns P e.symm x⁻¹ := by
    intro z
    rw [Iso.symm_hom, ← (P.aligns_iff Q e x).mp ha z]
    group
  obtain ⟨w,g,hg,hn⟩ := P.simultaneous_normalLift S Q hp' σ
  let R := Q.liftCharacter S hp K χ.val
  let b' := Q.translatedWeil R.M w
  have hb : (b',w) ∈ ((D₀) χ).val.datum.group := Q.character_lift_mem S hp i ht hQ N χ w
  have hc : Q.fullMark (R.M.u w) ∈ Subgroup.centralizer (Q.mark.range : Set _) := by
    have hu : Q.fullMark (R.M.u w) ∈ Q.fullMark.range := ⟨_,rfl⟩
    rw [← hQ.centralizer] at hu
    exact hu.2
  have hf : Q.Aligns P (GaloisConj.iso σ e.symm) (g * x⁻¹ * b'⁻¹) := by
    have h := aligns_conj Q P ha' hn hg
    intro z
    have hc' := Subgroup.mem_centralizer_iff.mp hc
      _ (show Q.mark (dualPullback A'.markedChoice A.markedChoice (GaloisConj.iso σ e.symm).hom z)
        ∈ Q.mark.range from ⟨_,rfl⟩)
    exact (adjust_conj (g * x⁻¹) (Q.normalLift w) hc').trans (h z)
  change A'.I.discrepancy A.I (markPoints e.symm) σ ∈ A.I.Weyl
  rw [discrepancy_eq]
  refine weyl_of_aligns Q P ha' hf ?_
  have hmul := U.group.mul_mem ((mem_conj_iff hx.symm.2.1 b' w).mp hb) (U.group.inv_mem hg.1)
  change (x⁻¹ * b' * (x⁻¹)⁻¹ * g⁻¹, w * w⁻¹) ∈ U.group at hmul
  rw [mul_inv_cancel] at hmul
  rw [show x⁻¹ * (g * x⁻¹ * b'⁻¹)⁻¹ = x⁻¹ * b' * (x⁻¹)⁻¹ * g⁻¹ by group]
  exact hmul

include hP agree hp' in
/-- For a realized translation, only the root pairs remain to be tested. -/
theorem related_iff_matchesRoots (hr : P.RecoversAt S Q hp i ht hQ N e χ) :
    A.I.Related A'.I (markPoints e) ↔ A.I.MatchesRoots A'.I (markPoints e) := by
  refine ⟨fun h => h.2.1, fun hm => ?_⟩
  have hd := P.discrepancy_of_recoversAt S Q hp i ht hQ N hp' hr
  obtain ⟨x,hx,ha⟩ := hr
  obtain ⟨y,hy⟩ := P.carries_of_aligns S Q hP hQ agree hx.1 ha
  have hi : A'.I.Related A.I (markPoints e).symm := ⟨⟨y⁻¹,hy.symm⟩,hm.symm,hd⟩
  exact hi.symm

/-- Geometric alignments whose canonical transport gives the specified ratio. -/
def ratioAlignments (A A' : EllipticEndoscopy L) (χ : A'.E.torus.R.K) :
    Set (A.Mark ≅ A'.Mark) :=
  {e | ∃ d, A.I.Transports A'.I (markPoints e) d ∧ χ = ratio (A := A) (A' := A') d}

include hP agree hp' in
theorem mem_ratioAlignments_iff (h : P.ArithmeticTests Q (Q.absoluteLevel S hp K)) :
    e ∈ ratioAlignments A A' χ.val ↔
      P.RecoversAt S Q hp i ht hQ N e χ ∧ A.I.MatchesRoots A'.I (markPoints e) := by
  have hr := (P.arithmeticTests_iff_recoversAt S Q hp i ht hP hQ N agree hp').mp h
  constructor
  · rintro ⟨d,hd,he⟩
    obtain ⟨ψ,hψ,hx⟩ := hr e d hd
    exact ⟨(show ψ = χ from Subtype.ext (hψ.trans he.symm)) ▸ hx,hd.1.2.1⟩
  · rintro ⟨hx,hm⟩
    have hg := (P.related_iff_matchesRoots S Q hp i ht hP hQ N agree hp' hx).mpr hm
    obtain ⟨d,hd⟩ := ((endoscopicTransport A.I A.good).2 A'.I A'.good).1 _ hg
    obtain ⟨ψ,hψ,hy⟩ := hr e d ⟨hg,hd⟩
    have he := P.recoversAt_unique S Q hp i ht hP hQ N agree hp' ⟨hg,hd⟩ hx hy
    exact ⟨d,⟨hg,hd⟩,(congrArg Subtype.val he).trans hψ⟩

/-- For an alignment that also carries the original dual subgroups, both
directions of root transport follow from the dual models. -/
theorem matchesRoots_of_aligns (ha : P.Aligns Q e x)
    (hd : ∀ g, g ∈ U.dual ↔ x * g * x⁻¹ ∈ U'.dual) :
    A.I.MatchesRoots A'.I (markPoints e) := by
  have hd' (g : ComplexGL B.n) : g ∈ U'.dual ↔ x⁻¹ * g * (x⁻¹)⁻¹ ∈ U.dual := by
    rw [hd, show x * (x⁻¹ * g * (x⁻¹)⁻¹) * x⁻¹ = g by group]
  refine ⟨e, fun _ => rfl, fun p => ⟨pair_transport P Q hd ha p, fun h => ?_⟩⟩
  have ha' : Q.Aligns P e.symm x⁻¹ := by
    intro z
    rw [Iso.symm_hom, ← (P.aligns_iff Q e x).mp ha z]
    group
  have h' := pair_transport Q P hd' ha' _ h
  change (e.hom ≫ e.inv ≫ p.1, (p.2 ≫ e.hom) ≫ e.inv) ∈ A.I.T.endoPairs A.I.κ at h'
  rw [e.hom_inv_id_assoc, Category.assoc, e.hom_inv_id] at h'
  erw [Category.comp_id] at h'
  exact h'

include hP agree hp' in
theorem mem_ratioAlignments_iff_toral (h : P.ArithmeticTests Q (Q.absoluteLevel S hp K))
    (hu : U.dual = P.mark.range) (hu' : U'.dual = Q.mark.range) :
    e ∈ ratioAlignments A A' χ.val ↔ P.RecoversAt S Q hp i ht hQ N e χ := by
  rw [P.mem_ratioAlignments_iff S Q hp i ht hP hQ N agree hp' h]
  refine ⟨And.left, fun hr => ⟨hr,?_⟩⟩
  obtain ⟨x,_,ha⟩ := hr
  apply P.matchesRoots_of_aligns S Q ha
  rw [hu,hu']
  exact (P.aligns_iff_range Q x).mp ⟨e,ha⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
