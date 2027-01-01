import Langlands.Stabilization.TwistedElliptic.CocenterAmbient
import Langlands.Stabilization.TwistedElliptic.CocenterDomains
import Langlands.Stabilization.TwistedElliptic.GaugeQuotient
import Langlands.Stabilization.TwistedElliptic.StripCovolume
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.HomDescent
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Adelic integration along the simply connected derived group -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ENNReal CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints StripChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

namespace CocenterIntegration

variable {F : Type u} [Field F] {D B H : GroupScheme (Spec (CommRingCat.of F))}
  {i : D ⟶ B} {π : B ⟶ H}

private theorem characters [QuasiCompact π.hom.hom.left]
    (hD : IsSemisimple D) (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π) :
    Function.Bijective (characterRestrict π) := by
  constructor
  · intro χ ψ h
    exact congrArg Additive.ofMul (FppfQuotientComparison.hom_ext hp
      (show π ≫ χ.toMul = π ≫ ψ.toMul from congrArg Additive.toMul h))
  · intro χ
    have := hD.subsingleton_rationalCharacters
    have := hp.1
    have := hp.2.1
    have hk : kernelι π ≫ χ.toMul = 0 := by
      apply Grp.hom_ext
      change (kernelι π).hom.hom ≫ χ.toMul.hom.hom = 1
      obtain ⟨y, hy⟩ := (kernel_iff hp (kernelι π).hom.hom).mpr
        (kernelPointsEquiv π _ (𝟙 _)).property
      have hc : i ≫ χ.toMul = 1 := congrArg Additive.toMul
        (Subsingleton.elim (characterRestrict i χ) 0)
      rw [← hy, Category.assoc, ← Grp.comp_hom_hom i, hc]
      exact MonObj.comp_one _
    exact ⟨Additive.ofMul (FpqcHomDescent.hom π χ.toMul hk),
      congrArg Additive.ofMul (FpqcHomDescent.fac π χ.toMul hk)⟩

variable [NumberField F]

private theorem rational_image (f : B ⟶ H) :
    (rationalSubgroup F B).map (AdelicGroupPoints.map F B H f).toMonoidHom ≤
      rationalSubgroup F H := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨B.affinePointsTarget f _ x, DFunLike.congr_fun (rational_naturality F B f) x⟩

private theorem mass (hB : IsConnectedReductive B) {m : AdelicMeasure B} {t : ℝ}
    (hm : IsCovolume m t) {n : ℕ} {χ : Fin n → rationalCharacters B}
    (hχ : IsCharacterBasis χ) (T : Set (AdelicGroupPoints F B))
    (hT : IsFundamentalDomain (rationalSubgroup F B) T m) :
    m (T ∩ logStrip χ) = ENNReal.ofReal t := by
  obtain ⟨hf₀, hfin⟩ := rationalCharacterLattice F B hB
  have ht := torsion_eq_zero (Module.finBasis ℤ (rationalCharacters B))
  have : Subsingleton (characterTorsion B) :=
    ⟨fun x y => Subtype.ext ((ht x).trans (ht y).symm)⟩
  have : Nonempty (characterTorsion B) := ⟨0⟩
  have e := hm.2.2.2.2.2 n χ hχ T hT
  rw [Nat.card_unique, Nat.cast_one, one_mul] at e
  have hne := (ENNReal.toReal_pos_iff.mp (e.symm ▸ hm.2.1 :
    0 < (m (T ∩ logStrip χ)).toReal)).2
  rw [← e, ENNReal.ofReal_toReal hne.ne]

private theorem kernel_mass (hD : IsSemisimple D) {m : AdelicMeasure D}
    (hm : IsCovolume m 1) {T : Set (AdelicGroupPoints F D)}
    (hT : IsFundamentalDomain (rationalSubgroup F D) T m) : m T = 1 := by
  have := hD.subsingleton_rationalCharacters
  let χ : Fin 0 → rationalCharacters D := Fin.elim0
  have hχ : IsCharacterBasis χ :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hs : logStrip χ = Set.univ := Set.eq_univ_of_forall fun _ j => Fin.elim0 j
  simpa only [hs, Set.inter_univ, ENNReal.ofReal_one] using mass hD.isConnectedReductive hm hχ T hT

private theorem right_invariant [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom]
    (hB : IsConnectedReductive B) (m : AdelicMeasure B) [m.IsHaarMeasure] :
    m.IsMulRightInvariant := by
  have : (Measure.haar : AdelicMeasure B).IsMulRightInvariant := adelicHaarUnimodularity.2 F B hB
  rw [Measure.isMulLeftInvariant_eq_smul m Measure.haar]
  infer_instance

end CocenterIntegration

open CocenterIntegration

/-- Integrate along a simply connected derived subgroup, with the quotient
function extended by zero outside the image on adelic points. -/
theorem cocenterIntegration : CocenterIntegrationStatement.{u} := by
  intro F _ _ D B H i π hi hD ht hp dd db dh hd hb hh
  obtain ⟨hB,x,hx,ox⟩ := hb
  obtain ⟨hH,y,hy,oy⟩ := hh
  obtain rfl := order_eq hi hD hp hB ht hH ox oy
  have hred := hD.isSemisimple.isConnectedReductive
  have := hred.isAffineHom
  have := hB.isAffineHom
  have := hH.isAffineHom
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have := hred.smooth
  have := hB.smooth
  have := hH.smooth
  have : LocallyOfFiniteType D.X.hom := inferInstance
  have : LocallyOfFiniteType B.X.hom := inferInstance
  have : LocallyOfFiniteType H.X.hom := inferInstance
  have : QuasiCompact π.hom.hom.left := inferInstance
  have := hd.1
  have := hx.1
  have := hy.1
  have := right_invariant hred dd
  have := right_invariant hB db
  have := right_invariant hH dh
  let j := (AdelicGroupPoints.map F D B i).toMonoidHom
  let p := (AdelicGroupPoints.map F B H π).toMonoidHom
  have hj : Function.Injective j := by
    have := hi.1.mono_overHom
    intro a b e
    exact (cancel_mono i.hom.hom).mp e
  have he : j.range = p.ker := by
    ext b
    exact kernel_iff hp b
  have hex : (rationalSubgroup F D).map j = rationalSubgroup F B ⊓ p.ker := by
    refine le_antisymm (le_inf (rational_image i) ?_) ?_
    · rw [← he]
      rintro _ ⟨k, _, rfl⟩
      exact ⟨k,rfl⟩
    · rintro b ⟨hb,hk⟩
      rw [← he] at hk
      obtain ⟨k,rfl⟩ := hk
      exact ⟨k,rational_comap hi.1 hred hB k hb,rfl⟩
  have him : (rationalSubgroup F B).map p = rationalSubgroup F H ⊓ p.range := by
    refine le_antisymm (le_inf (rational_image π) ?_) ?_
    · rintro _ ⟨b, _, rfl⟩
      exact ⟨b,rfl⟩
    · rintro _ ⟨hh, b, rfl⟩
      exact rational_lift hi.1 hD hp hB hH b hh
  obtain ⟨hf₀, hfin⟩ := rationalCharacterLattice F H hH
  let a := Module.finBasis ℤ (rationalCharacters H)
  let e := LinearEquiv.ofBijective (characterRestrict π).toIntLinearMap
    (characters hD.isSemisimple hp)
  have hs : p ⁻¹' logStrip a = logStrip (a.map e) := by
    ext b
    change (∀ l, characterLog F H (AdelicGroupPoints.map F B H π b) (a l) ∈ Set.Ico 0 1) ↔
      ∀ l, characterLog F B b (a.map e l) ∈ Set.Ico 0 1
    rw [characterLog_map]
    rfl
  have hm := kernel_mass hD.isSemisimple hd
    (LeftCosetSpace.isFundamentalDomain _ (isDiscrete_rationalSubgroup F D) dd)
  intro f g hf _ hg
  refine integrate_domains j p (rationalSubgroup F D) (rationalSubgroup F B)
    (rationalSubgroup F H) dd db dh hj (AdelicGroupPoints.map F D B i).continuous
    (AdelicGroupPoints.map F B H π).continuous he hex him (factor hi hD hp hB hH)
    (isDiscrete_rationalSubgroup F H) (LeftCosetSpace.measurableSet_fundamentalDomain _ _)
    (LeftCosetSpace.fundamentalDomain_unique _ _) hm (measurableSet_logStrip a)
    (ENNReal.ofReal_pos.mpr hx.2.1).ne' ENNReal.ofReal_ne_top ?_
    (mass hH hy (isCharacterBasis_of_basis a)) f g hf hg.1 hg.2
  intro T hT
  rw [hs]
  exact mass hB hx (isCharacterBasis_of_basis (a.map e)) T hT

end Langlands.Stabilization.TwistedElliptic
