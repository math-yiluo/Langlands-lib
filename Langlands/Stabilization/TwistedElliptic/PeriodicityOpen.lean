import Langlands.Stabilization.TwistedElliptic.PeriodicityIndex
import Langlands.Global.SimilitudeNormMultiplierGeometry
import Langlands.Global.AdelicArchimedeanTripleCell
import Langlands.Global.AdelicSmoothLocalOpen
import Langlands.Global.AdelicSpaceLocalFields
import Langlands.GroupScheme.SplitSolvableSmoothExtension
import Langlands.Global.AdelicGroupProductNaturality

/-! # Open images and passage from finite shifts to all torus classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints Langlands.AlgebraicGeometry.PointTopology
open Automorphic.GroupSchemeFunctions

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {G H I : GroupScheme (Spec (CommRingCat.of F))}

namespace Periodicity

/-- An fppf quotient of connected reductive groups with represented connected
reductive kernel is open on the full adelic groups. -/
theorem adelic_open (hG : IsConnectedReductive G) (hI : IsConnectedReductive I)
    [IsAffineHom H.X.hom] [Smooth H.X.hom] {i : I ⟶ G} (hi : IsClosedSubgroup i)
    {p : G ⟶ H} (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p) :
    IsOpenMap (map F G H p) := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hI.isAffineHom
  have := hI.smooth
  have := hI.connectedSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Surjective p.hom.hom.left := hp.2.1
  have : Smooth p.hom.hom.left := smooth_of_surjective_affineHom_charZero p
  have : GeometricallyConnected p.hom.hom.left :=
    hp.geometricallyConnected_of_connected_kernel (i := i) ⟨hi.mono_overHom, rfl⟩
  exact isOpenMap_of_smooth_surjective_geometricallyConnected p

section Infinite

variable [IsAffine G.X.left] [IsAffine H.X.left]

omit [NumberField F] in
/-- Smooth openness at one archimedean completion in the coefficient topology. -/
theorem open_at_infinite (p : G ⟶ H) [Smooth p.hom.hom.left] (v : NumberField.InfinitePlace F) :
    IsOpenMap (X := InfinitePlaceGroupPoints F G v) (Y := InfinitePlaceGroupPoints F H v)
      (G.affinePointsTarget p (CommAlgCat.of F v.Completion)) := by
  let : NontriviallyNormedField v.Completion := AdelicSpaceLocalFields.infiniteNormedField F v
  have hopen := isOpenMap_completeFieldCoefficientSmoothPointMap F v.Completion p.hom.hom
  rw [schemePointTopology_eq_affine, schemePointTopology_eq_affine] at hopen
  let A := CommAlgCat.of F v.Completion
  let : TopologicalSpace A := inferInstanceAs (TopologicalSpace v.Completion)
  let : TopologicalSpace (G.affinePoints A) := G.affinePointsTopologicalSpace A
  let : TopologicalSpace (H.affinePoints A) := H.affinePointsTopologicalSpace A
  let eG := G.affinePointsRingPointHomeomorph A
  let eH := H.affinePointsRingPointHomeomorph A
  have he : (fun x => eH.symm (eG x ≫ p.hom.hom)) = G.affinePointsTarget p A := by
    funext x
    apply eH.injective
    rw [eH.apply_symm_apply]
    exact (G.affinePointsRingPointHomeomorph_postcomp A p.hom.hom x).symm
  rw [← he]
  exact eH.symm.isOpenMap.comp (hopen.comp eG.isOpenMap)

/-- At infinity no connectedness hypothesis on the kernel is needed. -/
theorem infinite_open (p : G ⟶ H) [Smooth p.hom.hom.left] :
    IsOpenMap (infiniteMap F G H p) := by
  let f : ∀ v : NumberField.InfinitePlace F,
      InfinitePlaceGroupPoints F G v → InfinitePlaceGroupPoints F H v :=
    fun v => G.affinePointsTarget p (CommAlgCat.of F v.Completion)
  let a := InfiniteAdelicGroupPoints.completions F G
  let b := InfiniteAdelicGroupPoints.completions F H
  have he : ⇑(infiniteMap F G H p) = b.symm ∘ (Pi.map f) ∘ a := by
    funext x
    apply b.injective
    rw [Function.comp_apply, b.apply_symm_apply]
    funext v
    exact atPlace_affinePointsTarget p v x
  rw [he]
  exact b.symm.toHomeomorph.isOpenMap.comp
    ((IsOpenMap.piMap (f := f) (open_at_infinite p)
      (Filter.eventually_cofinite.mpr (Set.toFinite _))).comp a.toHomeomorph.isOpenMap)

/-- Removing the archimedean part commutes with applying a group homomorphism. -/
theorem map_finitePart (p : G ⟶ H) (x : AdelicGroupPoints F G) :
    map F G H p (ofFinite F G (finite F G x)) = ofFinite F H (finite F H (map F G H p x)) := by
  rw [ofFinite_eq_pair, ofFinite_eq_pair, map_pair, map_one, finite_map]

theorem map_infinitePart (p : G ⟶ H) (x : InfiniteAdelicGroupPoints F G) :
    map F G H p (ofInfinite F G x) = ofInfinite F H (infiniteMap F G H p x) := by
  rw [ofInfinite_eq_pair, ofInfinite_eq_pair, map_pair, map_one]
  rfl

theorem infinitePart_mul_finitePart (x : AdelicGroupPoints F G) :
    ofInfinite F G (infinite F G x) * ofFinite F G (finite F G x) = x := by
  rw [ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections]

end Infinite

/-- A neighbourhood of finite points and an open image at infinity together
supply a neighbourhood of the identity in the full torus. -/
theorem full_nhds_of_finite {T V : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hV : IsTorus V.toGrp) (p : T.toGrp ⟶ V.toGrp)
    (hp : Surjective p.hom.hom.left) (U : Subgroup (Adelic.Points V 𝔸[F]))
    (hu : ∀ a, map F _ _ p a ∈ U)
    (hf : letI := hV.isConnectedReductive_of_fieldSplitting.isAffineHom
      letI : IsAffine V.toGrp.X.left := isAffine_of_isAffineHom V.toGrp.X.hom
      ∀ᶠ x in 𝓝 (1 : Adelic.Points V 𝔸[F]), ofFinite F V.toGrp (finite F V.toGrp x) ∈ U) :
    ∀ᶠ x in 𝓝 (1 : Adelic.Points V 𝔸[F]), x ∈ U := by
  have := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hV.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hT.smooth
  have := hV.smooth
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : IsAffine V.toGrp.X.left := isAffine_of_isAffineHom V.toGrp.X.hom
  have : Smooth p.hom.hom.left := smooth_of_surjective_affineHom_charZero p
  have ho := (infinite_open p).isOpen_range.preimage (infinite F V.toGrp).continuous
  have h1 : (1 : Adelic.Points V 𝔸[F]) ∈ infinite F V.toGrp ⁻¹' Set.range (infiniteMap F _ _ p) :=
    ⟨1, by rw [map_one, map_one]⟩
  filter_upwards [hf, ho.mem_nhds h1] with x hx hi
  obtain ⟨a, ha⟩ := hi
  change infiniteMap F _ _ p a = infinite F V.toGrp x at ha
  have h := hu (ofInfinite F T.toGrp a)
  rw [map_infinitePart, ha] at h
  simpa only [infinitePart_mul_finitePart] using U.mul_mem h hx

end Periodicity

open Periodicity

namespace Enlargement

variable {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} (P : Enlargement M R)

/-- It is enough to find the shifts arising from small adelic points of the enlarged
maximal torus with trivial infinite component. -/
theorem finiteIndex_of_finite_shifts (hi : R.tori.classEdge.range.FiniteIndex)
    (U : Subgroup R.ClassH0) (ha : R.ambientToClasses.range ≤ U)
    (hf : letI := P.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
      letI : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
      ∀ᶠ t in 𝓝 (1 : Adelic.Points P.T 𝔸[F]), infinite F P.T.toGrp t = 1 →
        R.tori.classEdge (map F _ _ P.v t) ∈ U) : U.FiniteIndex := by
  have := P.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
  have := R.torusV.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := R.torusV.smooth
  have : IsAffine R.V.toGrp.X.left := isAffine_of_isAffineHom R.V.toGrp.X.hom
  have hopen := adelic_open P.maxT.1.isConnectedReductive_of_fieldSplitting
    P.torusS.isConnectedReductive_of_fieldSplitting
    P.closedS P.quotient
  let W := U.comap R.tori.classEdge
  have ha' (a : Adelic.Points R.T 𝔸[F]) : map F _ _ R.v a ∈ W := by
    apply ha
    exact ⟨R.ambientEdge a, R.ambientToClasses_ambientEdge a⟩
  apply R.tori.finiteIndex_of_classEdge hi U
  refine full_nhds_of_finite R.maxT.1 R.torusV R.v R.quotient.2.1 W ha' ?_
  have hfin : Filter.Tendsto (fun t => ofFinite F P.T.toGrp (finite F P.T.toGrp t))
      (𝓝 1) (𝓝 1) := ((ofFinite F _).continuous.comp (finite F _).continuous).tendsto'
        _ _ (by
          change ofFinite F P.T.toGrp (finite F P.T.toGrp 1) = 1
          rw [map_one, map_one])
  have he := hopen.map_nhds_eq (x := 1) (map F _ _ P.v).continuous.continuousAt
  rw [map_one] at he
  rw [← he, Filter.eventually_map]
  filter_upwards [hfin.eventually hf] with t ht
  rw [← map_finitePart]
  exact ht (infinite_ofFinite _ _ _)

end Enlargement

end Langlands.Stabilization.TwistedElliptic
