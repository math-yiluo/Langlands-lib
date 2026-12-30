import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacterTopology
import Langlands.Stabilization.TwistedElliptic.CriterionAdelic
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Torus.SplitPartCharacters
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.Global.AdelicNormOneDecomposition
import Langlands.Global.AdelicTorusCompactCover

/-! # Open subgroups and the index of a subgroup of adelic classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints PositiveRealTorus

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace Adelic

/-- Every open subgroup of a torus over the adeles containing the principal points
has finite index. The positive part lies in the subgroup by connectedness. -/
theorem finiteIndex_of_open_of_rational {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (U : Subgroup (Points T 𝔸[F]))
    (ho : IsOpen (U : Set (Points T 𝔸[F])))
    (hr : ∀ x : RationalGroupPoints F T.toGrp, rational F T.toGrp x ∈ U) : U.FiniteIndex := by
  have := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : LocallyOfFiniteType T.toGrp.X.hom := inferInstance
  have := isTopologicalGroup_points hT
  obtain ⟨A, i, hi⟩ := exists_largestSplitSubtorus T
  have hin := hi.characterRestrict_injective hT
  have : (characterRestrict i).range.FiniteIndex :=
    CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict i
      ⟨hi.1, isCentral_to_commGroupScheme i⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := hi.1.1
  let : Fintype I := Fintype.ofFinite I
  let σ := logSection F T.toGrp A i hin I e
  have hσ : Set.range σ ⊆ (U : Set (Points T 𝔸[F])) := by
    have hconn : IsPreconnected (Set.range σ) := by
      have : PreconnectedSpace (Multiplicative (RealCharacterDual F T.toGrp)) :=
        inferInstanceAs (PreconnectedSpace (RealCharacterDual F T.toGrp))
      exact isPreconnected_range σ.continuous
    exact hconn.subset_isClopen ⟨U.isClosed_of_isOpen ho, ho⟩ ⟨1, ⟨1, σ.map_one⟩, U.one_mem⟩
  let q := QuotientGroup.mk' U
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk _).continuous
  have : DiscreteTopology (Points T 𝔸[F] ⧸ U) := QuotientGroup.discreteTopology ho
  obtain ⟨K, hK, hcover⟩ := hasCompactNormOneRationalCover_of_isTorus F T.toGrp hT
  have hfin := (hK.image (hq.comp continuous_subtype_val)).finite_of_discrete
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Set.finite_univ_iff.mp
  refine hfin.subset fun y _ => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U y
  let n := normOneFactor F T.toGrp A i hin I e x
  obtain ⟨a, ha⟩ := hcover n
  refine ⟨_, ha, ?_⟩
  change q (rational F T.toGrp a * ((σ (characterLogHom F T.toGrp x))⁻¹ * x)) = q x
  have h₁ : q (rational F T.toGrp a) = 1 := (QuotientGroup.eq_one_iff _).mpr (hr a)
  have h₂ : q (σ (characterLogHom F T.toGrp x)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hσ ⟨_, rfl⟩)
  rw [map_mul, map_mul, map_inv, h₁, h₂, inv_one, one_mul, one_mul]

end Adelic

namespace ThreeTori

variable (D : ThreeTori F)

/-- A principal point becomes diagonal in the geometric adeles. -/
theorem classEdge_rational (a : RationalGroupPoints F D.C.toGrp) :
    D.classEdge (rational F D.C.toGrp a) = 1 := by
  let p := (GaloisPointComparison.rationalCoeffEquiv F D.C.toGrp).symm a
  have hp : adelicPoint p = rational F D.C.toGrp a := by
    rw [adelicPoint, show GaloisPointComparison.rationalCoeffEquiv F D.C.toGrp p = a from
      MulEquiv.apply_symm_apply _ _]
    rfl
  have he : proj D.C (extend D.C.toGrp (adelicPoint p)) = 1 := by
    rw [extend_adelicPoint]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  rw [← hp]
  refine (D.projection.onH0_edge (P := Points D.C 𝔸[F])
    (extend D.C.toGrp) (action_extend D.C.toGrp) (adelicPoint p)).trans ?_
  change D.classes.classOf _ = 1
  rw [← map_one D.classes.classOf]
  apply congrArg D.classes.classOf
  apply Subtype.ext
  change ((1, 1, proj D.C (extend D.C.toGrp (adelicPoint p))) : D.classes.Triples) = (1, 1, 1)
  rw [he]
  rfl

/-- It suffices that the degree-zero adelic edge have finite-index range and that
the given subgroup contain the image of a neighbourhood of the identity. -/
theorem finiteIndex_of_classEdge (hi : D.classEdge.range.FiniteIndex)
    (U : Subgroup D.classes.H0)
    (hu : ∀ᶠ x in 𝓝 (1 : Points D.C 𝔸[F]), D.classEdge x ∈ U) : U.FiniteIndex := by
  have := isTopologicalGroup_points D.torusC
  let W := U.comap D.classEdge
  have ho : IsOpen (W : Set (Points D.C 𝔸[F])) := W.isOpen_of_mem_nhds (g := 1) hu
  have hw : W.FiniteIndex := finiteIndex_of_open_of_rational D.torusC W ho (fun a => by
    change D.classEdge _ ∈ U
    rw [D.classEdge_rational]
    exact U.one_mem)
  have : (W.map D.classEdge).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map, sup_eq_left.mpr
      (show D.classEdge.ker ≤ W from fun x hx => show D.classEdge x ∈ U from
        (show D.classEdge x = 1 from hx).symm ▸ U.one_mem)]
    exact mul_ne_zero hw.index_ne_zero hi.index_ne_zero
  exact Subgroup.finiteIndex_of_le (Subgroup.map_comap_le _ _ : W.map D.classEdge ≤ U)

end ThreeTori

end Langlands.Stabilization.TwistedElliptic
