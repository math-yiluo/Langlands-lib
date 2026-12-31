import Langlands.TraceFormula.Local.TwistedCentralizerReductiveStatement
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed
import Langlands.Endoscopy.SimultaneousTransfer.GeometricClassClosedReduction
import Langlands.GroupScheme.AffineClosedOrbit
import Langlands.GroupScheme.Absolute.CentralizerProductClosedness
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof

/-! # Reductivity from the closed twisted orbit -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.SimultaneousTransfer.TwistedClassClosed

universe u

namespace TwistedCentralizer

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

theorem orbit_formula (θ : G ≅ G) (s : rationalPoints G)
    {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ G.X) :
    g ≫ (twistedSubgroupSchemeAction (𝟙 G) θ.hom).orbitMap s =
      g * (toUnit T ≫ s) * (g ≫ θ.hom.hom.hom)⁻¹ := by
  rw [SchemeAction.comp_orbitMap]
  change lift g (toUnit T ≫ s) ≫ twistedSubgroupAction (𝟙 G) θ.hom = _
  rw [lift_twistedSubgroupAction]
  simp

theorem orbit_eq {B : Type*} [Group B] (g h s r t : B) :
    g * s * r⁻¹ = h * s * t⁻¹ ↔ s * (r⁻¹ * t) * s⁻¹ = g⁻¹ * h := by
  constructor
  · intro e
    calc
      _ = g⁻¹ * (g * s * r⁻¹) * t * s⁻¹ := by group
      _ = _ := by rw [e]; group
  · intro e
    calc
      _ = g * (s * (r⁻¹ * t) * s⁻¹) * s * t⁻¹ := by group
      _ = _ := by rw [e]; group

theorem orbit_fibers (θ : G ≅ G) (s : rationalPoints G)
    {H : GroupScheme (Spec (CommRingCat.of k))} (i : H ⟶ G)
    (hi : (endomorphismFixedSubgroup (adjointAt θ s).hom).IsRepresentedBy i)
    (T : Over (Spec (CommRingCat.of k))) (g h : T ⟶ G.X) :
    let a := twistedSubgroupSchemeAction (𝟙 G) θ.hom
    g ≫ a.orbitMap s = h ≫ a.orbitMap s ↔ g⁻¹ * h ∈ (SubgroupFunctor.range i).carrier T := by
  dsimp only
  rw [orbit_formula, orbit_formula, orbit_eq, hi.2, mem_endomorphismFixedSubgroup,
    adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    MonObj.mul_comp, GrpObj.inv_comp]
  rfl

variable [IsAlgClosed k]

theorem closed_range [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (s : rationalPoints G)
    (Z : Set G.X.left) (hZ : IsClosed Z)
    (he : ∀ y : rationalPoints G, y.left (IsLocalRing.closedPoint k) ∈ Z ↔
      ∃ g, y = (rationalTwist θ).conj g s) :
    IsClosed (Set.range ((twistedSubgroupSchemeAction (𝟙 G) θ.hom).orbitMap s).left) := by
  let a := twistedSubgroupSchemeAction (𝟙 G) θ.hom
  let f := a.orbitMap s
  have hf (g : rationalPoints G) : g ≫ f = (rationalTwist θ).conj g⁻¹ s := by
    rw [show f = (twistedSubgroupSchemeAction (𝟙 G) θ.hom).orbitMap s from rfl, orbit_formula]
    have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ s = s := by
      exact (congrArg (fun q => q ≫ s) (toUnit_unique _ (𝟙 _))).trans (Category.id_comp s)
    rw [hu]
    change g * s * (rationalPoints.mapEquiv θ g)⁻¹ = g⁻¹⁻¹ * s * rationalPoints.mapEquiv θ g⁻¹
    rw [inv_inv, map_inv]
  have : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
  have hr : Set.range f.left ⊆ Z := by
    rintro _ ⟨x, rfl⟩
    by_contra hx
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (show (f.left ⁻¹' Zᶜ).Nonempty from ⟨x, hx⟩)
      (hZ.isOpen_compl.preimage f.left.continuous).isLocallyClosed
    change IsClosed {y} at hyc
    let g : rationalPoints G :=
      Over.homMk (pointOfClosedPoint G.X.hom y hyc) (pointOfClosedPoint_comp G.X.hom y hyc)
    have hg := (he (g ≫ f)).2 ⟨g⁻¹, hf g⟩
    apply hy
    let x₀ : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
    change f.left (pointOfClosedPoint G.X.hom y hyc x₀) ∈ Z at hg
    rwa [pointOfClosedPoint_apply] at hg
  apply CentralizerProduct.isClosed_range_of_rational_closure_points f
  intro y hy
  obtain ⟨g, hg⟩ := (he y).1 (closure_minimal hr hZ (hy ⟨_, rfl⟩))
  refine ⟨g⁻¹, ?_⟩
  rw [hf, inv_inv, ← hg]

set_option maxHeartbeats 1300000 in
theorem geometric [CharZero k] (hG : IsConnectedReductive G)
    (θ : G ≅ G) (s : rationalPoints G)
    {H : GroupScheme (Spec (CommRingCat.of k))} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (i : H ⟶ G) (hi : IsClosedSubgroup i)
    (hrep : (endomorphismFixedSubgroup (adjointAt θ s).hom).IsRepresentedBy i)
    (Z : Set G.X.left) (hZ : IsClosed Z)
    (he : ∀ y : rationalPoints G, y.left (IsLocalRing.closedPoint k) ∈ Z ↔
      ∃ g, y = (rationalTwist θ).conj g s) :
    IsConnectedReductive (identityComponent H) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let a := twistedSubgroupSchemeAction (𝟙 G) θ.hom
  have hclosed := closed_range θ s Z hZ he
  let Q := a.quotientOfClosedAffineOrbit s i hi inferInstance (orbit_fibers θ s i hrep) hclosed
  have : IsAffine Q.scheme.left :=
    a.quotientOfClosedAffineOrbit_affine s i hi inferInstance (orbit_fibers θ s i hrep) hclosed
  exact affineHomogeneousQuotientReductive k G hG H i hi inferInstance Q inferInstance

end TwistedCentralizer

set_option maxHeartbeats 1800000 in
theorem twistedCentralizerReductive : TwistedCentralizerReductiveStatement.{u} := by
  intro F _ _ G hG θ hθ s A
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hi : IsClosedSubgroup A.i := by
    obtain ⟨Z, z, hz, hzc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ s).hom
    rw [← A.represents.isoOfIsRepresentedBy_hom_comp hz]
    exact (IsClosedSubgroup.of_iso (A.represents.isoOfIsRepresentedBy hz)).comp hzc
  refine ⟨(IdentityComponent.isClosedSubgroup_identityComponentι A.Z).comp hi, ?_⟩
  let K := AlgebraicClosure F
  let bm := toAlgebraicClosure F
  let b := GroupScheme.baseChange bm
  let G' := b.obj G
  have : IsAffineHom G'.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom bm))
  have : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
  have : LocallyOfFiniteType G'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom bm))
  let e := GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G
  have hadj : (b.mapIso (adjointAt θ s)).hom = (adjointAt (b.mapIso θ) (e s)).hom := by
    simp only [adjointAt, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
    rw [baseChange_innerIso_hom, rationalExtend_eq_baseChangeBasePoint]
  obtain ⟨Z, hZ, hZp⟩ := twistedClassZariskiClosed (AlgebraicClosure F) G'
    hG.baseChange_toAlgebraicClosure (b.mapIso θ) hθ (e s) (by
      obtain ⟨B, T, i, j, hij, e', d, h1, h2⟩ := A.semisimple
      exact ⟨B, T, i, j, hij, e', d, hadj ▸ h1, hadj ▸ h2⟩)
  have hrep : (endomorphismFixedSubgroup (adjointAt (b.mapIso θ) (e s)).hom).IsRepresentedBy
      (b.map A.i) := by
    rw [← hadj, Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact A.represents.baseChange bm
  apply IsConnectedReductive.of_fieldExtension (K := K)
  exact IsConnectedReductive.of_iso (IdentityComponent.baseChangeIso A.Z (algebraMap F K))
    (TwistedCentralizer.geometric hG.baseChange_toAlgebraicClosure (b.mapIso θ) (e s)
      (b.map A.i) (hi.baseChange bm) hrep Z hZ hZp)

end Langlands.TraceFormula.Local
