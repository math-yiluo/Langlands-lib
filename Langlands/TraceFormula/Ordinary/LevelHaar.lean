import Langlands.TraceFormula.Ordinary.LevelNormalization
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Local Haar measures on the height domain -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

theorem CentralFibre.closed_domain_map {B : GroupScheme (Spec (CommRingCat.of F))}
    (hB : IsConnectedReductive B) (i : B ⟶ G) :
    IsClosed (domain (AdelicGroupPoints.map F B G i).toMonoidHom.range : Set (AdelicGroupPoints F G)) := by
  have := hB.isAffineHom
  let : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  obtain ⟨T,j,hj⟩ := (splitComponentStatement F B hB).1
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hB hj
  let := characterRestrictionFiniteIndexStatement F B hB T j hj
  obtain ⟨I,hI,⟨e⟩⟩ := hj.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let φ := realCharacterDualRestrictionEquiv F B T.toGrp j hinj
  have : FiniteDimensional ℝ (RealCharacterDual F B) := LinearEquiv.finiteDimensional
    (φ.toLinearEquiv.symm.trans (PositiveRealTorus.dualCoordinatesEquiv F T I e)).symm
  have he : (domain (AdelicGroupPoints.map F B G i).toMonoidHom.range : Set (AdelicGroupPoints F G)) =
      characterLog F G ⁻¹' (LinearMap.range (realCharacterDualMap F B G i) : Set _) :=
    Set.ext (mem_domain_map hB i)
  rw [he]
  exact (LinearMap.range (realCharacterDualMap F B G i)).closed_of_finiteDimensional.preimage
    (continuous_characterLog F G)

namespace CentralDatum.Level

variable [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

private def awayHom : AdelicGroupPoints F G →ₜ* awaySubgroup F G L.V where
  toFun := awayPart F G L.V
  map_one' := congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_one)
  map_mul' x y := congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_mul x y)
  continuous_toFun := (placesDecomposition F G L.V).symm.continuous.snd

/-- Elements of the global height domain that are trivial outside `V`. -/
def supported : Subgroup (AdelicGroupPoints F G) :=
  domain A.Z ⊓ L.awayHom.toMonoidHom.ker

theorem supported_normal : L.supported.Normal := by
  unfold supported domain
  infer_instance

theorem closed_supported (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G))) :
    IsClosed (L.supported : Set (AdelicGroupPoints F G)) :=
  hd.inter (isClosed_singleton.preimage L.awayHom.continuous)

theorem supported_eq (x : L.supported) : ofPlaces F G L.V (atPlaces F G L.V x.val) = x.val := by
  have h : awayPart F G L.V x.val = 1 := x.property.2
  have he := congrArg Subtype.val h
  exact (inv_mul_eq_one.mp he)

/-- Extension by the identity outside `V` on the local height domain. -/
def supportedEquiv : L.Domain ≃ₜ* L.supported where
  toFun x := ⟨ofPlaces F G L.V x.val, x.property, by
    change awayPart F G L.V (ofPlaces F G L.V x.val) = 1
    apply Subtype.ext
    change (ofPlaces F G L.V (atPlaces F G L.V (ofPlaces F G L.V x.val)))⁻¹ *
      ofPlaces F G L.V x.val = 1
    rw [atPlaces_ofPlaces, inv_mul_cancel]⟩
  invFun x := ⟨atPlaces F G L.V x.val, by
    change ofPlaces F G L.V (atPlaces F G L.V x.val) ∈ domain A.Z
    rw [L.supported_eq]
    exact x.property.1⟩
  left_inv x := Subtype.ext (atPlaces_ofPlaces F G L.V x.val)
  right_inv x := Subtype.ext (L.supported_eq x)
  map_mul' x y := Subtype.ext (map_mul (ofPlaces F G L.V) x.val y.val)
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (ofPlaces F G L.V).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (atPlaces F G L.V).continuous.comp continuous_subtype_val

variable [LocallyOfFiniteType G.X.hom]
attribute [local instance] secondCountableDomain CentralDatum.invariant

theorem locallyCompact_domain (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G))) :
    LocallyCompactSpace L.Domain := by
  have : LocallyCompactSpace L.supported := (L.closed_supported hd).locallyCompactSpace
  exact L.supportedEquiv.toHomeomorph.isClosedEmbedding.locallyCompactSpace

theorem exists_haar (hG : IsConnectedReductive G)
    (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G))) :
    ∃ dg : Measure L.Domain, dg.IsHaarMeasure ∧ dg.IsMulRightInvariant := by
  have : LocallyCompactSpace L.supported := (L.closed_supported hd).locallyCompactSpace
  have := L.supported_normal
  let : MeasurableSpace (LeftQuotient L.supported) := borel _
  have : BorelSpace (LeftQuotient L.supported) := ⟨rfl⟩
  have := adelicHaarUnimodularity.2 F G hG
  have : (Measure.haar : Measure L.supported).IsMulRightInvariant :=
    isMulRightInvariant_closedNormalSubgroup L.supported (L.closed_supported hd)
      Measure.haar Measure.haar
  exact ⟨_, L.supportedEquiv.symm.isHaarMeasure_map Measure.haar,
    isMulRightInvariant_map L.supportedEquiv.symm Measure.haar⟩

theorem exists_measures (hG : IsConnectedReductive G)
    (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G))) :
    ∃ d : L.Measures, @BorelSpace (LeftQuotient L.centre) _ d.quot := by
  have := L.locallyCompact_domain hd
  obtain ⟨dg,hg,hr⟩ := L.exists_haar hG hd
  have : LocallyCompactSpace L.centre := L.closed_centre.locallyCompactSpace
  have : SecondCountableTopology L.centre :=
    TopologicalSpace.Subtype.secondCountableTopology (L.centre : Set L.Domain)
  have := Subgroup.normal_of_le_center L.centre_le
  let : MeasurableSpace (LeftQuotient L.centre) := borel _
  have : BorelSpace (LeftQuotient L.centre) := ⟨rfl⟩
  have : (Measure.haar : Measure L.centre).IsMulRightInvariant :=
    isMulRightInvariant_closedNormalSubgroup L.centre L.closed_centre dg Measure.haar
  obtain ⟨dq,hq⟩ := compatibleMeasureExists L.centre L.closed_centre dg Measure.haar
  exact ⟨{ dg := dg, dz := Measure.haar, dq := dq, compat := hq }, ⟨rfl⟩⟩

theorem exists_atLevel (hG : IsConnectedReductive G)
    (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G)))
    [MeasurableSpace (LeftQuotient (kernel A.Z))] [BorelSpace (LeftQuotient (kernel A.Z))]
    {dg : Measure (normOneSubgroup F G)} {ν : Measure (LeftQuotient (kernel A.Z))}
    (hν : IsCompatible (kernel A.Z) dg A.dz ν) :
    ∃ d : L.Measures, @BorelSpace (LeftQuotient L.centre) _ d.quot ∧ AtLevel d ν := by
  obtain ⟨d,hb⟩ := L.exists_measures hG hd
  obtain ⟨c,hc,he⟩ := exists_scale_atLevel d hb hν
  exact ⟨d.scale c hc,hb,he⟩

end CentralDatum.Level
end Langlands.TraceFormula.Ordinary
