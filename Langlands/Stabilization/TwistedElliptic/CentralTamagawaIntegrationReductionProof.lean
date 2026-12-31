import Langlands.Stabilization.TwistedElliptic.CentralAdaptedStrip
import Langlands.Stabilization.TwistedElliptic.CentralStripIntegrationProof
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # From the central index identity to connected Tamagawa integration -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ENNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints StripChart CentralSequence

universe u

namespace CentralSequence

private theorem right_invariant {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (m : AdelicMeasure G) [m.IsHaarMeasure] : m.IsMulRightInvariant := by
  have : (Measure.haar : AdelicMeasure G).IsMulRightInvariant := adelicHaarUnimodularity.2 F G hG
  rw [Measure.isMulLeftInvariant_eq_smul m Measure.haar]
  infer_instance

private theorem strip_equality {x y z : ℝ} {L E D : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hL : 0 < L) (h : x * z * E = y * L * D) :
    D * ENNReal.ofReal y = E * (ENNReal.ofReal x * (L : ℝ≥0∞)⁻¹) * ENNReal.ofReal z := by
  have he := congrArg ENNReal.ofReal h
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ x * z),
    ENNReal.ofReal_mul (by positivity : 0 ≤ y * L), ENNReal.ofReal_mul hx.le,
    ENNReal.ofReal_mul hy.le, ENNReal.ofReal_natCast] at he
  have hl : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL.ne'
  calc
    _ = ENNReal.ofReal y * L * D * (L : ℝ≥0∞)⁻¹ := by
      rw [show ENNReal.ofReal y * L * D * (L : ℝ≥0∞)⁻¹ =
        D * ENNReal.ofReal y * (L * (L : ℝ≥0∞)⁻¹) by ac_rfl,
        ENNReal.mul_inv_cancel hl (ENNReal.natCast_ne_top _), mul_one]
    _ = _ := by rw [← he]; ac_rfl

private theorem strip_invariant {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {n : ℕ} (χ : Fin n → rationalCharacters G)
    (q : rationalSubgroup F G) (x : AdelicGroupPoints F G) :
    (q : AdelicGroupPoints F G) * x ∈ logStrip χ ↔ x ∈ logStrip χ :=
  Set.ext_iff.mp (logStrip_invariant χ q) x

end CentralSequence

set_option maxHeartbeats 1200000 in
/-- The arithmetic order identity fixes the common scale in strip integration. -/
theorem centralTamagawaIntegrationReduction : CentralTamagawaIntegrationReductionStatement.{u} := by
  intro hidx F _ _ B H K k π htor h dk db dh hdk hdb hdh
  obtain ⟨hK, x, hx, ox⟩ := hdk
  obtain ⟨hB, y, hy, oy⟩ := hdb
  obtain ⟨hH, z, hz, oz⟩ := hdh
  obtain ⟨hL, hE, hD, he⟩ := hidx k π htor h hK hB hH x y z hx.2.1 hy.2.1 hz.2.1 ox oy oz
  have := hK.isAffineHom
  have := hB.isAffineHom
  have := hH.isAffineHom
  have : IsAffine K.toGrp.X.left := isAffine_of_isAffineHom K.toGrp.X.hom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have := hK.smooth
  have := hB.smooth
  have := hH.smooth
  have : LocallyOfFiniteType K.toGrp.X.hom := inferInstance
  have : LocallyOfFiniteType B.X.hom := inferInstance
  have : LocallyOfFiniteType H.X.hom := inferInstance
  have : QuasiCompact π.hom.hom.left := inferInstance
  have := hx.1
  have := hy.1
  have := hz.1
  have := right_invariant hK dk
  have := right_invariant hB db
  have := right_invariant hH dh
  let j := AdelicGroupPoints.map F K.toGrp B k
  let p := AdelicGroupPoints.map F B H π
  have : p.toMonoidHom.range.Normal := h.adelic_normal
  obtain ⟨_, _, χ, ψ, hχ, hψ, hr, hm⟩ := h.adapted_strips hK hB hH hL hx
  have hY := mass_logStrip hB hy hχ
  have hW := mass_logStrip hH hz hψ
  have hmain := centralStripIntegration j.toMonoidHom p.toMonoidHom
    (rationalSubgroup F K.toGrp) (rationalSubgroup F B) (rationalSubgroup F H) dk db dh
    h.adelic_injective j.continuous.measurable p.continuous h.adelic_exact h.adelic_central
    h.rational_exact (rational_le π) hD.ne' hE.ne'
    rationalDomain rationalDomain (logStrip χ) rationalDomain (logStrip ψ)
    (ENNReal.ofReal x * (characterIndex k : ℝ≥0∞)⁻¹)
    (LeftCosetSpace.isFundamentalDomain _ _ _) (LeftCosetSpace.fundamentalDomain_unique _ _)
    (LeftCosetSpace.isFundamentalDomain _ _ _)
    ((LeftCosetSpace.measurableSet_fundamentalDomain _ _).inter (measurableSet_logStrip χ))
    (measurableSet_logStrip ψ) (strip_invariant χ) (strip_invariant ψ) hr hm
    (hY.symm ▸ (ENNReal.ofReal_pos.mpr hy.2.1).ne') (hY.symm ▸ ENNReal.ofReal_ne_top)
    (by rw [hY, hW]; exact strip_equality hx.2.1 hy.2.1 hz.2.1 hL he)
  exact fun f g hf _ hg => hmain f g hf hg.1 hg.2

end Langlands.Stabilization.TwistedElliptic
