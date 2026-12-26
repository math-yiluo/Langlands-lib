import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylImage
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIsolationProof

/-! # Proof of the realization of stabilizer sums on normalized induction -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
open Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open WeylOrbits WeylSections WeylDescent InvariantComparison Association

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxHeartbeats 3000000 in
theorem weylImage : WeylImageStatement.{u, uV} := by
  classical
  intro F _ _ _ _ G _ _ hG S i T _ a ha _ _ _ _ mu _ d C _ hi ν hν K hK hPK hspecial hsrc
    N _ ρ hρ hd hmu hindex Q hQ hmem hsw hdelta hT t lift hlift A z
  have := hG.finite_relativeWeylGroup i hi
  have := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
  have : Nonempty (CompactOpenSubgroup (rationalPoints G)) := ⟨⟨K, hK⟩⟩
  have : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  intro hsq E e hE
  obtain ⟨v, _, _, hv⟩ := weylIsolation F G hG S i T a ha mu d C t lift (hindex t.1) A z
  have hp := weylPacket F G hG S i T a ha mu d C hi ν hν K hK hPK hspecial hsrc
    N ρ hρ hd hmu hindex Q hQ hmem hsw hdelta hT t v lift hlift t.2
  let c : ℂ := sourceWeylScale hG C.presentation hK t.1
  have hc : c ≠ 0 := by
    have hpos : 0 < sourceWeylScale hG C.presentation hK t.1 :=
      mul_pos (SourceConstants.gammaReal_pos (C.presentation t.1) K hK)
        (pow_pos (SourceConstants.cReal_pos (C.presentation t.1) K hK hi) 2)
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  let f₀ := schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t v
  let f := c⁻¹ • f₀
  have hf : rationalSemistandardFourierFamily hG hi hν hK hPK ρ hsw a ha mu d hdelta hT f t A =
      stabilizerSum C t lift A z := by
    unfold f
    rw [map_smul]
    change c⁻¹ • (rationalSemistandardFourierFamily hG hi hν hK hPK ρ hsw a ha mu d hdelta hT
      f₀ ⟨t.1, t.2⟩) A = _
    rw [hp]
    change c⁻¹ • c • (packetSection C t lift v t.2).val A = _
    rw [inv_smul_smul₀ hc, hv]
  refine ⟨⟨f, hf⟩, ?_⟩
  let deg := representationFormalDegree _ _ (mu t.1) (compactOpenCofinal t.1 (d t.1))
    hsq A.val.property.1
  refine ⟨(deg : ℂ) • Space.check (rationalXi_inv hG hi hν K.isOpen hK hPK)
    (rationalHeight_inv ρ) f, ?_⟩
  rw [map_smul, ← hf]
  exact (rationalSemistandardFourier_operator hG hi hν hK hPK ρ hsw t.1 (d t.1) (hdelta t.1)
    A.val.obj _ _ (mu t.1) hsq A.val.property.1 (hT t.1 A.val hsq) f).symm

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
