import Langlands.Stabilization.TwistedElliptic.TamagawaCornerMoments
import Langlands.Stabilization.TwistedElliptic.TamagawaSphericalComparison
import Langlands.Representation.Hecke.SphericalCharacterBound
import Langlands.Representation.Hecke.HyperspecialCornerCommutativityProof
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityReduction
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Local moments for a good model with split generic fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Hecke Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe u

/-- Transport the compact subgroup, normalized Haar measure and corner element
along an isomorphism of topological groups. -/
theorem HasSphericalMoments.comap {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (d : G ≃ₜ* H) (h : HasSphericalMoments H) : HasSphericalMoments G := by
  obtain ⟨ν, hν, V, hV, b, h1, hL, hm⟩ := h
  let U := V.comap d.toMonoidHom d.continuous
  have hU : IsCompact (U : Set G) := d.toHomeomorph.isCompact_preimage.mpr hV
  let m := ν.map d.symm
  have : m.IsHaarMeasure := d.symm.isHaarMeasure_map ν
  have hd : MeasurePreserving d m ν := IntegralFamilyCorner.measurePreserving_map_symm d ν
  have hUV : ∀ g, d g ∈ V ↔ g ∈ U := fun _ => Iff.rfl
  let e := cornerCoordinateEquiv d m ν U V hU hV hUV hd
  refine ⟨m, inferInstance, U, hU, e b, ?_, ?_, ?_⟩
  · exact (hd.measure_preimage V.isOpen.measurableSet.nullMeasurableSet).trans h1
  · exact (integral_norm_cornerCoordinateEquiv d m ν U V hU hV hUV hd b).trans_le hL
  · have he : e (star b) = star (e b) := cornerCoordinateEquiv_star d m ν U V hU hV hUV hd b
    have heval (k : ℕ) : ((star (e b) * e b) ^ k) 1 = ((star b * b) ^ k) 1 := by
      rw [← he, ← map_mul, ← map_pow]
      change ((star b * b) ^ k) (d 1) = _
      rw [map_one]
    simpa only [heval] using hm

set_option maxHeartbeats 1000000 in
/-- A split nontrivial simply connected generic fibre and connected reductive
special fibre permit the character criterion at the model's integral points. -/
theorem moments_of_model (hft : ReductiveCornerFiniteTypeStatement.{u})
    (hu : SplitSphericalCharacterUnboundedStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsSimplyConnected G)
    (hs : HasSplitMaximalTorus G) (hn : HasNontrivialPoints G)
    (M : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)) :
    haveI : IsAffineHom G.X.hom := hG.isSemisimple.isConnectedReductive.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    haveI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : MeasurableSpace (rationalPoints G) := borel (rationalPoints G)
    haveI : BorelSpace (rationalPoints G) := ⟨rfl⟩
    HasSphericalMoments (rationalPoints G) := by
  have hr := hG.isSemisimple.isConnectedReductive
  have : IsAffineHom G.X.hom := hr.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hr.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : MeasurableSpace (rationalPoints G) := borel (rationalPoints G)
  have : BorelSpace (rationalPoints G) := ⟨rfl⟩
  have : T2Space F := BruhatTits.localField_t2Space F
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : SecondCountableTopology (rationalPoints G) :=
    Aubert.General.RationalPointFamily.reductiveRationalPoint_secondCountable F G hr
  have : NonarchimedeanGroup (rationalPoints G) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let K : OpenSubgroup (rationalPoints G) := ⟨M.integralPoints, M.isOpen_integralPoints_localField⟩
  have hK : IsCompact (K : Set (rationalPoints G)) := M.isCompact_integralPoints_localField
  let C : TopologicalSpace.PositiveCompacts (rationalPoints G) :=
    ⟨⟨K, hK⟩, ⟨1, (K.isOpen.interior_eq).symm ▸ K.one_mem⟩⟩
  let m := Measure.haarMeasure C
  have h1 : m (K : Set (rationalPoints G)) = 1 := Measure.haarMeasure_self (K₀ := C)
  have hmod := Aubert.General.RationalPointFamily.rationalReductiveUnimodularity F G hr
    standardCocharacter
  have : m.IsMulRightInvariant :=
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one hmod m
  have : m.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant m
  obtain ⟨b, hL, hm⟩ := cornerLaurentMoments (rationalPoints G) m K hK h1
    (hyperspecialCornerCommutativity F G hr M hM K hK rfl m)
    (hft F G hr K hK m) (hu F G hG hs hn M hM K hK rfl m h1)
  exact ⟨m, inferInstance, K, hK, b, h1, hL, hm⟩

end Langlands.Stabilization.TwistedElliptic.TraceDensity
