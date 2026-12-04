import Langlands.TraceFormula.CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement
import Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesProof
import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentReduction
import Langlands.Automorphic.Unramified.CyclicCuspidalDescentFibre
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangePairMultiplicityProof
import Langlands.Automorphic.OperatorDeterminantTwistClasses
import Langlands.BaseChange.CyclicNormDeterminant

/-!
# Cyclic stable descent with its fibre at two non-split places, from local matching

`CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement` (Arthur–Clozel 1989, Chapter III,
Theorem 4.2(d), for cusps supercuspidal at two places that do not split) follows from the
local matching of cusp forms for a `σ`-stable supercuspidal representation,
`TwistedSupercuspidalCuspFormMatchingStatement`. The module states this implication as
`CyclicStableCuspidalDescentFibreAtNonsplitPlacesReductionStatement` and proves it
(`cyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction`). The existence of the descent
comes from the two-place descent `cyclicStableCuspidalDescentAtNonsplitPlacesReduction`; the
fibre and the distinctness of the twists come from
`weakBaseChange_iff_existsUnique_normKernelTwist`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.TraceFormula

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open CyclicStableDescentReduction

/-- **Stable descent with its fibre at two non-split places, from the local matching of cusp
forms.** The matching of cusp forms for a `σ`-stable irreducible supercuspidal representation
of `GL_n` of a cyclic extension of nonarchimedean local fields of characteristic zero, with
both local fields and the representation space in the universe `uF` of the base number field,
implies the cyclic stable descent with its fibre of norm-kernel twists at two non-split
supercuspidal places, `CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement`, at
independent universes `uF`, `uE`, `uV`, `uW`. -/
def CyclicStableCuspidalDescentFibreAtNonsplitPlacesReductionStatement : Prop :=
  TwistedSupercuspidalCuspFormMatchingStatement.{uF, uF, uF} →
    CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.{uF, uE, uV, uW}

/-- The two-place cuspidal descent implies the descent with its fibre at two non-split
places. -/
theorem cyclicStableCuspidalDescentFibreAtNonsplitPlaces_of_twoNonsplitPlaces
    (hDescent : CyclicStableCuspidalDescentAtNonsplitPlacesStatement.{uF, uV, uW}) :
    CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ σ l hl hcyc v w hw v' w' hv' hw' η hη r T hT hst hs hs'
  have : IsGalois F E := hcyc.isGalois
  have hrank : Module.finrank F E = l := hcyc.2.1
  have : Fact (Module.finrank F E).Prime := ⟨hrank ▸ hl⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨P, hp, hp'⟩ := exists_presentation_supercuspidal_pair T w.1 w'.1 hs hs'
  obtain ⟨S, hS, hbc⟩ := exists_unitaryCuspidalDescent_of_twoNonsplitPlaces hDescent σ hl hcyc
    v w hw v' w' hv' hw' T P hT hst hp hp'
  subst hrank
  have hnorm (i : ℕ) : (η ^ i).IsTrivialOnNorm E := isTrivialOnNorm_pow hη.isTrivialOnNorm i
  have hfib (c : IsoClass F r) :=
    weakBaseChange_iff_existsUnique_normKernelTwist
      cyclicWeakBaseChangePairMultiplicityUniverseZero.{uV, uW} hS hT hbc η hη c
  have hback (i : ℕ) (c : IsoClass F r)
      (htw : IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) S.isoClass c) :
      IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass c :=
    cuspidalWeakBaseChangeNormTwist F E r S.isoClass c T.isoClass _ (hnorm i) htw hbc
  refine ⟨S.isoClass, hbc, fun i _ => ⟨_,
    IsoClass.isFiniteOrderDeterminantTwist_determinantTwist _ _ ((hnorm i).hasFiniteOrder E)⟩,
    fun c => ⟨fun hc => ?_, fun ⟨i, _, htw⟩ => hback i c htw⟩, ?_⟩
  · obtain ⟨i, hi, -⟩ := (hfib c).mp hc
    exact ⟨i, i.isLt, hi⟩
  · intro i j c hi hj hci hcj
    obtain ⟨k, -, huniq⟩ := (hfib c).mp (hback i c hci)
    have hik : (⟨i, hi⟩ : Fin (Module.finrank F E)) = k := huniq ⟨i, hi⟩ hci
    have hjk : (⟨j, hj⟩ : Fin (Module.finrank F E)) = k := huniq ⟨j, hj⟩ hcj
    exact congrArg Fin.val (hik.trans hjk.symm)

/-- The local matching of cusp forms implies the cyclic stable descent with its fibre at two
non-split places: compose the two-place descent
`cyclicStableCuspidalDescentAtNonsplitPlacesReduction` with
`cyclicStableCuspidalDescentFibreAtNonsplitPlaces_of_twoNonsplitPlaces`. -/
theorem cyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction :
    CyclicStableCuspidalDescentFibreAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW} :=
  fun hCusp => cyclicStableCuspidalDescentFibreAtNonsplitPlaces_of_twoNonsplitPlaces
    (cyclicStableCuspidalDescentAtNonsplitPlacesReduction.{uF, uV, uW} hCusp)

end Langlands.TraceFormula
