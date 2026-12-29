import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.GroupScheme.Rational.PureInnerTwistTorusReduction
import Langlands.GroupScheme.Rational.GeometricPointHom
import Langlands.GroupScheme.Absolute.StronglyRegularTorusPointProof

/-! # A strongly regular point from a twisted torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylLift

open GroupScheme GaloisH1 GeometricRoot TorusResolution WeylPoints
open Langlands.AlgebraicGeometry.PointTopology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {D : GroupScheme (Spec (CommRingCat.of F))}
  {C T : CommGroupScheme (Spec (CommRingCat.of F))} {i : C.toGrp ⟶ D}

local notation "K" => AlgebraicClosure F
local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

private theorem fixed_section (σ : Gal F) (x : rationalPoints D) :
    σ • geomEquiv D (baseChangeSectionHom (algebraBaseMap F K) D x) =
      geomEquiv D (baseChangeSectionHom (algebraBaseMap F K) D x) := by
  change D.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
    (baseChangeBasePointsEquiv (algebraBaseMap F K) D _) =
      baseChangeBasePointsEquiv (algebraBaseMap F K) D _
  rw [baseChangeSectionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, affinePointMap_apply]
  change _ ≫ (toUnit _ ≫ x) = toUnit _ ≫ x
  rw [← Category.assoc]
  exact congrArg (· ≫ x) (toUnit_unique _ _)

variable [NumberField F]

theorem regular_point (hD : IsConnectedReductive D) (hi : IsMaximalTorus i)
    (hT : IsTorus T.toGrp) (f : geometric T ≅ geometric C) :
    ∃ t : Geom T.toGrp, (∀ σ : Gal F, σ • t = t) ∧
      ∀ {Z : Over (Spec (CommRingCat.of K))} (c : Z ⟶ (overClosure D).X),
        let z := onPoints i (geomIso (CommGroupScheme.groupIso f) t)
        c * (toUnit Z ≫ (geomEquiv D).symm z) = (toUnit Z ≫ (geomEquiv D).symm z) * c →
        ∃ s : Z ⟶ (geometric C).X, s ≫ ((bc).map i).hom.hom = c := by
  have := hD.smooth
  have := hD.isAffineHom
  have hiK := (maximalTorusBaseChange F K D C i hi.1 hi.2.1).mp hi
  obtain ⟨U,hU,hne,hreg⟩ := algClosedStronglyRegularTorusPoint K _
    hD.baseChange_toAlgebraicClosure _ _ hiK
  let φ := (CommGroupScheme.groupHom f.hom).hom.hom.left
  let W : Set (geometric T).X.left := φ ⁻¹' U
  have hW : IsOpen W := hU.preimage φ.continuous
  have hWne : W.Nonempty := by
    obtain ⟨u,hu⟩ := hne
    refine ⟨(CommGroupScheme.groupHom f.inv).hom.hom.left u,?_⟩
    have hi' : CommGroupScheme.groupHom f.inv ≫ CommGroupScheme.groupHom f.hom = 𝟙 _ := by
      change CommGroupScheme.groupHom (f.inv ≫ f.hom) = _
      rw [f.inv_hom_id]
      rfl
    have e := congrArg (fun ψ => ψ.hom.hom.left u) hi'
    simp only [Grp.comp_hom_hom, Over.comp_left, Scheme.Hom.comp_apply] at e
    change φ ((CommGroupScheme.groupHom f.inv).hom.hom.left u) ∈ U
    exact e.symm ▸ hu
  have hdense : HasDenseRationalPoints F T.X :=
    IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting torusFiniteGaloisSplitting hT
  obtain ⟨y,hyW,hy⟩ :=
    (dense_geometricRationalPointHom («K» := K) T.toGrp hdense).inter_open_nonempty W hW hWne
  simp only [Set.mem_iUnion, Set.mem_range] at hy
  obtain ⟨p,a,rfl⟩ := hy
  let q := baseChangeSectionHom (algebraBaseMap F K) T.toGrp p
  let v : rationalPoints (geometric C).toGrp := q ≫ (CommGroupScheme.groupHom f.hom).hom.hom
  have hv : Set.range v.left ⊆ U := by
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    rintro _ ⟨a',rfl⟩
    rw [Subsingleton.elim (α := Spec (CommRingCat.of K)) a' a]
    exact hyW
  refine ⟨geomEquiv T.toGrp q,fun σ => fixed_section σ p,?_⟩
  intro Z c z hz
  have eq : (geomEquiv D).symm (onPoints i (geomIso (CommGroupScheme.groupIso f)
      (geomEquiv T.toGrp q))) = v ≫ ((bc).map i).hom.hom := by
    rw [onPoints_eq_atGeom, geomIso_eq_atGeom, atGeom, atGeom, MulEquiv.symm_apply_apply,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    rfl
  apply hreg v hv c
  unfold z at hz
  rw [eq] at hz
  exact hz

omit [NumberField F] in
theorem mem_torus {z t : Geom D}
    (hcent : ∀ {Z : Over (Spec (CommRingCat.of K))} (c : Z ⟶ (overClosure D).X),
      c * (toUnit Z ≫ (geomEquiv D).symm z) = (toUnit Z ≫ (geomEquiv D).symm z) * c →
      ∃ s : Z ⟶ (geometric C).X, s ≫ ((bc).map i).hom.hom = c)
    (ht : t * z = z * t) : t ∈ (onPoints i).range := by
  rw [← (geomEquiv D).apply_symm_apply t, ← mem_range_carrier_iff]
  apply SubgroupFunctor.mem_range.mpr
  apply hcent
  rw [toUnit_unique (toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))) (𝟙 _), Category.id_comp, ← map_mul, ← map_mul, ht]

end Langlands.Stabilization.TwistedElliptic.WeylLift
