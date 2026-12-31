import Langlands.Stabilization.TwistedElliptic.TwistedOrbitInertia
import Langlands.Stabilization.TwistedElliptic.TwistedOrbitCompact
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Stabilization.TwistedElliptic.IdeleValueMap
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed

/-! # Inertia and components of integral twisted orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme GroupScheme.Lie GaloisPointComparison Endoscopy.SimultaneousTransfer Centralizer
universe u

namespace OrbitInertia

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  (θ : G ≅ G) (p : rationalPoints G)

private theorem constant_base :
    G.constantPoint p ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K K))) =
      rationalCoeffEquiv K G p := by
  apply Over.OverMorphism.ext
  rw [rationalCoeffEquiv_left]
  change Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ p.left = p.left
  simp

private theorem constant_eq {E : Type u} [Field E] [Algebra K E] :
    G.constantPoint p ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K E))) =
      affineMap G (Algebra.ofId K E) (rationalCoeffEquiv K G p) := by
  rw [← constant_base, affineMap_apply, constantPoint_naturality]

private theorem mem_full (hG : IsConnectedReductive G) {E : Type u} [Field E] [Algebra K E]
    (d : AffinePoints G E)
    (hd : orb θ (rationalCoeffEquiv K G p) d =
      affineMap G (Algebra.ofId K E) (rationalCoeffEquiv K G p)) :
    d ∈ fullPts (full hG θ p).hom E := by
  unfold fullPts pts
  rw [(full hG θ p).represents.2, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constant_eq]
  unfold orb act at hd
  rw [mul_inv_eq_iff_eq_mul]
  rwa [mul_assoc, inv_mul_eq_iff_eq_mul] at hd

private theorem closedClass_of_rational
    (h : ∃ Z : Set G.X.left, IsClosed Z ∧ ∀ y : rationalPoints G,
      y.left (IsLocalRing.closedPoint K) ∈ Z ↔ ∃ g, y = (rationalTwist θ).conj g p) :
    ClosedClass θ (rationalCoeffEquiv K G p) := by
  obtain ⟨Z, hZ, hz⟩ := h
  have he (g : rationalPoints G) : rationalCoeffEquiv K G ((rationalTwist θ).conj g p) =
      orb θ (rationalCoeffEquiv K G p) (rationalCoeffEquiv K G g) := by
    change rationalCoeffEquiv K G (g⁻¹ * p * rationalPoints.map θ.hom g) = _
    rw [map_mul, map_mul, map_inv, rationalCoeffEquiv_map, orb,
      show Algebra.ofId K K = AlgHom.id K K from rfl, affineMap_id]
    rfl
  refine ⟨Z, hZ, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := (rationalCoeffEquiv K G).surjective y
  rw [rationalCoeffEquiv_left]
  refine (hz x).trans ?_
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, he g⟩
  · rintro ⟨d, hd⟩
    obtain ⟨g, rfl⟩ := (rationalCoeffEquiv K G).surjective d
    exact ⟨g, (rationalCoeffEquiv K G).injective (hd.trans (he g).symm)⟩

variable {F : Type u} [Field F] {L : QuasiSplitChart F}
  {E : Type u} [Field E] [Algebra F E] [Algebra (AlgebraicClosure F) E]
  [IsScalarTower F (AlgebraicClosure F) E]

local notation "B" => overClosure L.group
local notation "Ω" => AlgebraicClosure F
local notation "res" => affineBaseChangeEquiv F Ω L.group

private theorem res_const (q : Geom L.group) :
    res E (affineMap B (Algebra.ofId Ω E) (rationalCoeffEquiv Ω B ((geomEquiv L.group).symm q))) =
      affineMap L.group (IsScalarTower.toAlgHom F Ω E) q := by
  have h (x : rationalPoints B) : res Ω (rationalCoeffEquiv Ω B x) = geomEquiv L.group x := by
    apply Over.OverMorphism.ext
    rw [affineBaseChangeEquiv_left, rationalCoeffEquiv_left, geomEquiv, baseChangeCoeffEquiv_left]
    rfl
  rw [affineBaseChangeEquiv_naturality, h, MulEquiv.apply_symm_apply]
  rfl

private theorem res_orb (q : Geom L.group) (g : AffinePoints B E) :
    res E (orb L.twistClosure (rationalCoeffEquiv Ω B ((geomEquiv L.group).symm q)) g) =
      act L.twist (affineMap L.group (IsScalarTower.toAlgHom F Ω E) q) (res E g) := by
  rw [orb, act, map_mul, map_mul, map_inv, res_const, act]
  exact congrArg (_ * ·) (affineBaseChangeEquiv_comp F Ω L.twist.hom E g)

variable [NumberField F]

private theorem transfer {q r y : Geom L.group}
    (hy : (geomChart L.twist).conj y q = r) (M : StableModel L r)
    (c : AffinePoints B E)
    (hc : c ∈ neutralPts (full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).hom E) :
    let Y := affineMap L.group (IsScalarTower.toAlgHom F Ω E) y
    Y⁻¹ * res E c * Y ∈ (M.I.affinePointsTarget M.i (CommAlgCat.of F E)).range := by
  have hy' : (geomChart L.twist).conj y⁻¹ r = q := by
    rw [← hy, ← Endoscopy.TwistedSpace.conj_mul, mul_inv_cancel]
    change (1 : Geom L.group)⁻¹ * q * geomAut L.twist 1 = q
    rw [inv_one, one_mul, map_one, mul_one]
  have h : c ∈ pts (SubgroupFunctor.range (L.stableInclusion q)) E :=
    neutral_le_stable L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q) _ hc
  rw [← M.range_conj hy', inv_inv] at h
  obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp h
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constant_eq] at hd
  refine ⟨affineBaseChangeEquiv F Ω M.I E d, ?_⟩
  rw [← hd, map_mul, map_mul, map_inv, res_const,
    affineBaseChangeEquiv_comp F Ω M.i E]
  dsimp only
  rw [GroupScheme.affinePointsTarget_apply]
  group

private theorem fixing_neighbourhood (F : Type u) [Field F] (D : Finset (AlgebraicClosure F)) :
    ∃ W : Set (Gal F), W ∈ 𝓝 1 ∧ ∀ σ ∈ W, ∀ k ∈ D, σ k = k := by
  let R := IntermediateField.adjoin F (D : Set (AlgebraicClosure F))
  have : FiniteDimensional F R := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨R.fixingSubgroup, R.fixingSubgroup_isOpen.mem_nhds (Subgroup.one_mem _), ?_⟩
  intro σ hσ k hk
  exact (IntermediateField.mem_fixingSubgroup_iff R σ).mp hσ k (IntermediateField.subset_adjoin F _ hk)

end OrbitInertia

open OrbitInertia

set_option maxHeartbeats 800000 in
private theorem inertia_of_closed
    (hc : ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F) (q : Geom L.group),
      Nonempty (L.PreservedPair q) → ClosedClass L.twistClosure
        (rationalCoeffEquiv (AlgebraicClosure F) (overClosure L.group) ((geomEquiv L.group).symm q))) :
    TwistedOrbitInertiaStatement.{u} := by
  intro F _ _ L q hq
  let K := AlgebraicClosure F
  let G := overClosure L.group
  let p := (geomEquiv L.group).symm q
  let C := full L.reductiveClosure L.twistClosure p
  have : IsAffineHom L.group.X.hom := L.quasiSplit.isConnectedReductive.isAffineHom
  have : IsAffineHom G.X.hom := L.reductiveClosure.isAffineHom
  have : Smooth G.X.hom := L.reductiveClosure.smooth
  have : ConnectedSpace G.X.left := L.reductiveClosure.connectedSpace
  have : IsDomain (coordinateAlgebra G) := CharacterLatticeProof.isDomain_coord G
  have : IsClosedImmersion C.hom.hom.hom.left := C.closed
  obtain ⟨D, S, h⟩ := finiteTests (F := F) (K := K) (G := L.group) (H := C.group)
    C.hom L.twistClosure (rationalCoeffEquiv K G p) (hc L q hq)
    (fun d => mem_full L.twistClosure p L.reductiveClosure d)
  obtain ⟨W, hw, hfix⟩ := fixing_neighbourhood F D
  refine ⟨D, W, S, D.finite_toSet, hw, S.finite_toSet, ?_⟩
  intro σ hσ E _ _ _ e τ V he ht hk g a b c hb hcentral y r hy M
  let : Algebra K E := e.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  let R := affineBaseChangeEquiv F K L.group E
  let d := R.symm g
  let w := R.symm (affineMap L.group τ.toAlgHom g)
  have hd : R d = g := R.apply_symm_apply g
  have hw' : R w = affineMap L.group τ.toAlgHom g := R.apply_symm_apply _
  have he' (k : K) (hkd : k ∈ D) : τ.toAlgHom (algebraMap K E k) = algebraMap K E k := by
    change τ (e k) = e k
    rw [he, hfix σ hσ k hkd]
  have hy' : R w = affineMap L.group τ.toAlgHom (R d) := by rw [hd, hw']
  have hdc : R (d * w⁻¹) = c := by rw [map_mul, map_inv, hd, hw']
  have hφ : R (orb L.twistClosure (rationalCoeffEquiv K G p) d) = b := by
    rw [res_orb (L := L) q d]
    change act L.twist a (R d) = b
    rw [hd]
    rfl
  have hc' : orb L.twistClosure (rationalCoeffEquiv K G p) (d * w⁻¹) =
      affineMap G (Algebra.ofId K E) (rationalCoeffEquiv K G p) := by
    apply R.injective
    rw [res_orb (L := L) q, res_const (L := L) q]
    change act L.twist a (R (d * w⁻¹)) = a
    rw [hdc]
    exact hcentral
  have hn := h E V τ.toAlgHom ht hk he' d w hy'
    (fun s hs => by rw [show affineBaseChangeEquiv F K L.group E _ = b from hφ]; exact hb s hs) hc'
  have hm := transfer hy M (d * w⁻¹) hn
  rw [show affineBaseChangeEquiv F K L.group E (d * w⁻¹) = c from hdc] at hm
  exact hm

private theorem restrictIso {K : Type u} [Field K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} {i : H ⟶ G} (hi : IsClosedSubgroup i)
    (a : G ≅ G) (h : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i) :
    ∃ e : H ≅ H, i ≫ a.hom = e.hom ≫ i := by
  have u : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have v : (SubgroupFunctor.range i).IsRepresentedBy (i ≫ a.hom) :=
    ⟨(hi.comp_iso a).mono_overHom, h⟩
  exact ⟨v.isoOfIsRepresentedBy u, (v.isoOfIsRepresentedBy_hom_comp u).symm⟩

/-- Inertia on the components of an integral twisted orbit. -/
theorem twistedOrbitInertia : TwistedOrbitInertiaStatement.{u} := by
  apply inertia_of_closed
  intro F _ _ L q hq
  obtain ⟨P⟩ := hq
  have : IsAffineHom (overClosure L.group).X.hom := L.reductiveClosure.isAffineHom
  have : IsAffine (overClosure L.group).X.left :=
    isAffine_of_isAffineHom (overClosure L.group).X.hom
  have : Smooth (overClosure L.group).X.hom := L.reductiveClosure.smooth
  apply closedClass_of_rational
  apply twistedClassZariskiClosedGeneral (AlgebraicClosure F) (overClosure L.group)
    L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)
  obtain ⟨e, he⟩ := restrictIso P.pair.1.isClosedSubgroup (L.actionAt q) P.preservesBorel
  obtain ⟨d, hd⟩ := restrictIso P.pair.2.1.2.1 (L.actionAt q) P.preservesTorus
  exact ⟨P.borel, P.torus, P.b, P.t, P.pair, e, d, he, hd⟩

end Langlands.Stabilization.TwistedElliptic
