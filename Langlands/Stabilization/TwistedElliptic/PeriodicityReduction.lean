import Langlands.Stabilization.TwistedElliptic.PeriodicityClass
import Langlands.Stabilization.TwistedElliptic.PeriodicityLift
import Langlands.Stabilization.TwistedElliptic.PeriodicitySign
import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof

/-! # The special orbital integrals have periods modulo the ambient image -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer AdelicGroupPoints Periodicity

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

namespace Enlargement.Volume

set_option maxHeartbeats 1000000

/-- A common finite level for the enlarged twisted conjugations gives periodicity.
The ambient class accompanying each shift need not be small. -/
theorem periodic_of_invariance (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hi : R.tori.classEdge.range.FiniteIndex) {dx : P.Volume D} {Y : P.Inner D}
    (hdx : Y.Measures dx) (N : Y.Model) {f : Test G}
    (hf : letI := Y.reductive.isAffineHom
      letI : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
      ∀ᶠ g in 𝓝 (1 : AdelicGroupPoints F Y.B), infinite F Y.B g = 1 →
        ∀ x y : AdelicGroupPoints F G,
          map F G Y.B N.j y = g⁻¹ * map F G Y.B N.j x * map F Y.B Y.B N.twist.hom g →
          f y = f x) : dx.Periodic f := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := P.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
  have hD := (specialSpaceStatement hG D P hq).1
  apply periodic_of_finiteIndex
  apply P.finiteIndex_of_finite_shifts hi _ le_sup_left
  let W : Set (AdelicGroupPoints F Y.B) := {g | infinite F Y.B g = 1 →
    ∀ x y : AdelicGroupPoints F G,
      map F G Y.B N.j y = g⁻¹ * map F G Y.B N.j x * map F Y.B Y.B N.twist.hom g →
      f y = f x}
  have hW : W ∈ 𝓝 1 := hf
  filter_upwards [N.small_lift hG hW] with t ht
  intro hinf
  obtain ⟨g, hg, hginf, hmatch⟩ := ht hinf
  obtain ⟨z, hz⟩ := Inner.classOf_translate (R.innerLaws hG D) P.translateLaws hD hq
    transporterClassStatement g t hmatch
  refine mem_sup_periods_of_translate hD hdx g z hz (fun a => ?_) (fun a => ?_)
  · exact value_conj N.closed N.normal N.onGroup hginf (N.endpoint_translate hD g a)
  · exact hg hginf _ _ (N.endpoint_translate hD g a)

/-- The finite index of the degree-zero class edge suffices both for a test and
for all of its fixed central averages. -/
theorem periodic_of_classEdge (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hi : R.tori.classEdge.range.FiniteIndex) {dx : P.Volume D} (hdx : dx.Tamagawa)
    {f : Test G} (hf : IsTest hG f) :
    dx.Periodic f ∧ ∀ dz : Measure (positiveTwistedCentre θ), dx.Periodic (fixedAverage dz f) := by
  obtain ⟨Y, hY⟩ := hdx
  obtain ⟨N⟩ := Y.exists_model hG
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have h := test_invariance N.j N.closed N.twist hf
  refine ⟨periodic_of_invariance hG hq hi hY N h, fun dz =>
    periodic_of_invariance hG hq hi hY N ?_⟩
  filter_upwards [h] with g hg
  intro hinf x y he
  exact fixedAverage_invariance N.j N.twist hinf (hg hinf) dz he

end Enlargement.Volume

end Langlands.Stabilization.TwistedElliptic
