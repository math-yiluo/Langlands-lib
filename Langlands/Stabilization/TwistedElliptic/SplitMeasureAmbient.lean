import Langlands.Stabilization.TwistedElliptic.SplitMeasure
import Langlands.Global.LogBoxHaar
import Langlands.Global.AdelicLogSection
import Langlands.Global.CharacterRestrictionRealDualTorsion
import Langlands.Global.AdelicSplitComponentIndependence
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndexProof
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof

/-! # The split Haar normalization on the positive centre of the ambient group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The logarithm on the positive centre, as a map to the real dual of the
rational characters. -/
def centreLog (H : GroupScheme (Spec (CommRingCat.of F))) (a : positiveCentre H) :
    rationalCharacters H →+ ℝ :=
  characterLog F H a.val

theorem logBox_eq_box {H : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (χ : Fin n → rationalCharacters H) : logBox χ = LogBox.box (centreLog H) χ := rfl

omit [NumberField F] in
theorem isCharacterBasis_iff {H : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (χ : Fin n → rationalCharacters H) : IsCharacterBasis χ ↔ LogBox.IsBasis χ := Iff.rfl

/-- If the positive centre is the positive image of a split torus whose
character restriction has torsion kernel and finite-index range, then the
logarithm identifies the positive centre with the real character dual. -/
theorem isLogChart_of_imageSubgroup {H : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ H)
    (hT : IsSplitTorus T.toGrp)
    (hk : (characterRestrict i).ker ≤ AddCommGroup.torsion (rationalCharacters H))
    (hfi : (characterRestrict i).range.FiniteIndex)
    (hP : positiveCentre H = PositiveRealTorus.imageSubgroup F T H i) :
    LogBox.IsLogChart (centreLog H) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have := Fintype.ofFinite I
  let Ψ := PositiveRealTorus.positiveLogEquiv F T I e
  let E := realCharacterDualTorsionEquiv F H T.toGrp i hk
  have hlog (b : PositiveRealTorus.intrinsicSubgroup F T) :
      characterLog F H (PositiveRealTorus.positivePointMap F H T i b) =
        E (Multiplicative.toAdd (Ψ b)) :=
    characterLog_map F T.toGrp H i b.val
  have hmem (b : PositiveRealTorus.intrinsicSubgroup F T) :
      PositiveRealTorus.positivePointMap F H T i b ∈ positiveCentre H := by
    rw [hP]
    exact ⟨b.val, b.property, rfl⟩
  let g : RealCharacterDual F H → positiveCentre H := fun ℓ =>
    ⟨PositiveRealTorus.positivePointMap F H T i (Ψ.symm (Multiplicative.ofAdd (E.symm ℓ))),
      hmem _⟩
  have hg : Continuous g :=
    ((PositiveRealTorus.positivePointMap F H T i).continuous.comp
      (Ψ.symm.continuous.comp (continuous_ofAdd.comp E.symm.continuous))).subtype_mk _
  let ℒ : positiveCentre H → RealCharacterDual F H := fun a => characterLog F H a.val
  have hleft : Function.LeftInverse g ℒ := by
    intro a
    have ha : a.val ∈ PositiveRealTorus.imageSubgroup F T H i := hP ▸ a.property
    obtain ⟨b, hb, hbeq⟩ := ha
    apply Subtype.ext
    change PositiveRealTorus.positivePointMap F H T i
      (Ψ.symm (Multiplicative.ofAdd (E.symm (characterLog F H a.val)))) = a.val
    have hb' : PositiveRealTorus.positivePointMap F H T i ⟨b, hb⟩ = a.val := hbeq
    rw [← hb', hlog, ContinuousLinearEquiv.symm_apply_apply, ofAdd_toAdd,
      ContinuousMulEquiv.symm_apply_apply]
  have hright : Function.RightInverse g ℒ := by
    intro ℓ
    change characterLog F H (PositiveRealTorus.positivePointMap F H T i
      (Ψ.symm (Multiplicative.ofAdd (E.symm ℓ)))) = ℓ
    rw [hlog, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd,
      ContinuousLinearEquiv.apply_symm_apply]
  have hcont : Continuous ℒ :=
    (continuous_characterLog F H).comp continuous_subtype_val
  refine ⟨fun a b => characterLog_mul F H a.val b.val,
    ⟨hleft.injective, hright.surjective⟩, ?_⟩
  have hind : IsInducing (fun (ℓ : RealCharacterDual F H) (x : rationalCharacters H) => ℓ x) :=
    ⟨rfl⟩
  exact hind.comp (hleft.isEmbedding hg hcont).isInducing

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The positive centre of a connected reductive group carries a logarithmic chart. -/
theorem isLogChart_centreLog (hG : IsConnectedReductive G) :
    LogBox.IsLogChart (centreLog G) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  obtain ⟨A, i, hs⟩ := exists_isSplitComponent G
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter
    hG hs
  refine isLogChart_of_imageSubgroup i hs.1.1.1 (fun x hx => ?_)
    (characterRestrictionFiniteIndexStatement F G hG A i hs)
    (positiveCentre_eq_imageSubgroup hs)
  rw [hi (hx.trans (map_zero _).symm)]
  exact zero_mem _

/-- A logarithmic chart and finitely generated rational characters give a unique
split Haar measure. -/
theorem existsUnique_isSplitHaar {H : GroupScheme (Spec (CommRingCat.of F))}
    (hL : LogBox.IsLogChart (centreLog H)) [Module.Finite ℤ (rationalCharacters H)] :
    ∃! μ : Measure (positiveCentre H), IsSplitHaar μ := by
  obtain ⟨n, χ, hχ⟩ := LogBox.exists_isBasis (X := rationalCharacters H)
  have hfin : Finite (characterTorsion H) := LogBox.finite_torsion
  have hc0 : (Nat.card (characterTorsion H) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hc : (Nat.card (characterTorsion H) : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.card_pos.ne')
  obtain ⟨μ, ⟨hμ, hbox⟩, huniq⟩ := LogBox.existsUnique_haar hL hχ hc0 hc
  exact ⟨μ, ⟨hμ, hfin, ⟨n, χ, hχ⟩, hbox⟩, fun ν hν => huniq ν ⟨hν.1, hν.2.2.2⟩⟩

/-- The first clause of the split measure statement: the positive centre of a
connected reductive group has a unique split Haar measure. -/
theorem existsUnique_isSplitHaar_ambient (hG : IsConnectedReductive G) :
    ∃! μ : Measure (positiveCentre G), IsSplitHaar μ := by
  have := (rationalCharacterLattice F G hG).2
  exact existsUnique_isSplitHaar (isLogChart_centreLog hG)

end Langlands.Stabilization.TwistedElliptic
