import Langlands.Stabilization.TwistedElliptic.NormPoint

/-! # The absolute Weil class of an endoscopic character -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
open TorusDual WeilChain EndoscopicTorus
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)

namespace TorusClass.AtLevel

variable (E : Level F) (p : S.WeilGroup →* Gal F) (hp : p = S.toGalois.toMonoidHom)
  (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

local notation "f₀" => T₀.R.r ≫ T₀.R.v
local notation "cE" => ClassExtension.representative (arithmeticClasses F E)
local notation "q" => ContinuousMonoidHom.toMonoidHom (S.toLevel E)

include hp in
private theorem compatible (w : S.WeilGroup) : (q w).right = resE F E (p w) := by
  rw [hp]
  exact level_compatible E S w

local notation "tr₀" => transfer E cE p q (compatible S E p hp) T₀ h hr hv

private theorem regular (χ : T₀.R.K) :
    RegularBars p f₀ ((Circle.toUnits.comp χ.toMonoidHom).comp tr₀) := by
  subst p
  have he : Continuous Circle.toUnits := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
  exact regularBars_of_continuous E S T₀ h hr hv _ (he.comp χ.continuous)

/-- The finite-level transfer embeds the endoscopic characters in continuous
cohomology on the absolute Weil group with its given Galois projection. -/
def characterClass : T₀.R.K →* H1 p f₀ :=
  MonoidHom.mk' (fun χ => dualClass E cE p q (compatible S E p hp) T₀ h hr hv
    (Circle.toUnits.comp χ.toMonoidHom) (regular S E p hp T₀ h hr hv χ)) (by
      intro χ ψ
      apply pairing_injective p f₀
      rw [map_mul, pairing_dualClass, pairing_dualClass, pairing_dualClass]
      exact MonoidHom.ext fun x => map_mul Circle.toUnits (χ (tr₀ x)) (ψ (tr₀ x)))

theorem pairing_characterClass (χ : T₀.R.K) :
    pairing p f₀ (characterClass S E p hp T₀ h hr hv χ) =
      (Circle.toUnits.comp χ.toMonoidHom).comp tr₀ :=
  pairing_dualClass E cE p q (compatible S E p hp) T₀ h hr hv _ (regular S E p hp T₀ h hr hv χ)

theorem characterClass_injective : Function.Injective (characterClass S E p hp T₀ h hr hv) := by
  intro χ ψ he
  have e := congrArg (pairing p f₀) he
  rw [pairing_characterClass, pairing_characterClass] at e
  refine ContinuousMonoidHom.ext fun t => ?_
  obtain ⟨z,rfl⟩ := transfer_surjective E cE (ClassExtension.cohomologyClass_representative _)
    p q (compatible S E p hp) (Langlands.Stabilization.Local.WeilAbelianization.level_surjective S E) T₀ h hr hv t
  exact Subtype.ext (congrArg Units.val (DFunLike.congr_fun e z))

local instance affineLast : IsAffine T₀.R.V.X.left :=
  SplittingAssembly.isAffine_of_isTorus _ T₀.R.torusV

theorem ideleCharacter_characterClass (χ : T₀.R.K) (x : Lattice T₀.R.V) (a : Ideles E) :
    ideleCharacter S E hv f₀ (characterClass S E S.toGalois.toMonoidHom rfl T₀ h hr hv χ)
      x (QuotientGroup.mk a) =
      Circle.toUnits (χ (T₀.R.tori.classEdge (normPoint E (finiteLattice E hv x).toAdd a))) := by
  rw [ideleCharacter_eq_norm E S T₀ h hr hv _ _
    (pairing_characterClass S E _ rfl T₀ h hr hv χ), normEdge_mk]
  rfl

end TorusClass.AtLevel

namespace MatrixPairing

open TorusClass.AtLevel

variable {A A' : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n}
  {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)

/-- The transported character divided by the target character, on the target resolution. -/
def ratio (C : A.I.Space ≃ₜ* A'.I.Space) : A'.E.torus.R.K := by
  have ht : Continuous (toPre A'.D.torus) :=
    CoinducedGroupTopology.continuous_of_continuous_comp A'.E.torus.R.tori.classEdge rfl _
      (CoinducedGroupTopology.continuous_map (preEdge A'.D.torus) rfl)
  exact ⟨(A.D.character.toMonoidHom.comp
    (C.symm.toMulEquiv.toMonoidHom.comp (toPre A'.D.torus))) / A'.E.character.toMonoidHom,
    (A.D.character.continuous.comp (C.symm.continuous.comp ht)).div' A'.E.character.continuous⟩

variable (hp : Q.projection = S.toGalois.toMonoidHom) (K : Level F)

local notation "D₀" => Q.absoluteLevel S hp K
local notation "f₀" => A'.E.torus.R.r ≫ A'.E.torus.R.v

/-- The Weil class attached to the ratio of the two characters after transport. -/
def ratioClass (C : A.I.Space ≃ₜ* A'.I.Space) : H1 Q.projection f₀ :=
  characterClass S (D₀).E Q.projection hp A'.E.torus A'.D.elliptic (D₀).hr (D₀).hv
    (ratio (A := A) (A' := A') C)

theorem pairing_ratioClass (C : A.I.Space ≃ₜ* A'.I.Space) :
    TorusDual.pairing Q.projection f₀ (ratioClass S Q hp K (A := A) C) =
      (characterRatio (A := A) (A' := A') C).comp (D₀).onCycles :=
  pairing_characterClass S (D₀).E Q.projection hp A'.E.torus A'.D.elliptic (D₀).hr (D₀).hv
    (ratio (A := A) (A' := A') C)

theorem ratioClass_eq_one (ha : PreCharacterStatement.{0}) (C : A.I.Space ≃ₜ* A'.I.Space) :
    ratioClass S Q hp K (A := A) C = 1 ↔ ∀ z, A'.D.character (C z) = A.D.character z := by
  rw [← characterRatio_eq_one (A := A) (A' := A') ha C]
  constructor
  · intro he
    have e := pairing_ratioClass S Q hp K (A := A) C
    rw [he,map_one] at e
    refine MonoidHom.ext fun t => ?_
    obtain ⟨z,rfl⟩ := (D₀).onto_classes t
    exact DFunLike.congr_fun e.symm z
  · intro he
    apply pairing_injective Q.projection f₀
    rw [pairing_ratioClass,he,map_one]
    rfl

attribute [local instance] WeilTower.absolute_baire

theorem arithmeticTests_iff_ratioClass
    (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp' : P.projection = Q.projection) :
    P.ArithmeticTests Q D₀ ↔
      ∀ (e : A.Mark ≅ A'.Mark) C (hc : A.I.Transports A'.I (markPoints e) C),
        P.markedClass Q hP hQ agree hp' hc = ratioClass S Q hp K (A := A) C := by
  rw [P.arithmeticTests_iff Q D₀ hP hQ agree hp']
  refine forall_congr' fun e => forall_congr' fun C => forall_congr' fun hc => ?_
  rw [← pairing_ratioClass S Q hp K (A := A) C]
  exact (pairing_injective Q.projection f₀).eq_iff

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
