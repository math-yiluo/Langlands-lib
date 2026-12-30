import Langlands.Stabilization.TwistedElliptic.SpecialEndpointLogProof
import Langlands.Stabilization.TwistedElliptic.OrbitalEndpointQuasiSemisimple
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Preserved Borel pairs over towers of fields -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialEndpoint

open GroupScheme GaloisPointComparison Endoscopy.SimultaneousTransfer RationalQuasiSemisimple

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section Pair

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

/-- Preservation of a Borel pair already over the given field. -/
def PreservesPair (a : G ⟶ G) : Prop :=
  ∃ (B : GroupScheme (Spec (CommRingCat.of k)))
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (b : B ⟶ G) (t : T.toGrp ⟶ G),
    IsBorelPair b t ∧ SubgroupFunctor.range (b ≫ a) = SubgroupFunctor.range b ∧
      SubgroupFunctor.range (t ≫ a) = SubgroupFunctor.range t

theorem PreservesPair.transport {a : G ⟶ G} {c : H ⟶ H} (h : PreservesPair a) (e : G ≅ H)
    (he : a ≫ e.hom = e.hom ≫ c) : PreservesPair c := by
  obtain ⟨B, T, b, t, ⟨hb, ht, f, hf⟩, hbr, htr⟩ := h
  refine ⟨B, T, b ≫ e.hom, t ≫ e.hom,
    ⟨hb.comp_iso e, ht.comp_iso e, f, by rw [← Category.assoc, hf]⟩, ?_, ?_⟩
  · rw [Category.assoc, ← he, ← Category.assoc]
    exact range_comp_congr _ hbr
  · rw [Category.assoc, ← he, ← Category.assoc]
    exact range_comp_congr _ htr

/-- Twisted conjugation preserves the existence of the pair. -/
theorem PreservesPair.conjugate {θ : G ≅ G} {p d : rationalPoints G}
    (h : PreservesPair (adjointAt θ p).hom) (y : rationalPoints G)
    (hy : y * d = p * (y ≫ θ.hom.hom.hom)) : PreservesPair (adjointAt θ d).hom := by
  apply h.transport (G.innerIso y).symm
  rw [Iso.symm_hom, eq_comm, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp only [adjointAt, Iso.trans_hom, Category.assoc]
  rw [RationalQuasiSemisimple.innerIso_hom_comp_assoc θ.hom, innerIso_hom_comp_innerIso_hom,
    innerIso_hom_comp_innerIso_hom, hy]

/-- Extend the Borel and torus simultaneously from an algebraically closed field. -/
theorem PreservesPair.extend [IsAlgClosed k] {a : G ⟶ G}
    (h : PreservesPair a) (hG : IsConnectedReductive G) (K : Type u) [Field K] [Algebra k K] :
    PreservesPair ((GroupScheme.baseChange (baseMap k K)).map a) := by
  obtain ⟨B, T, b, t, ⟨hb, ht, f, hf⟩, hbr, htr⟩ := h
  let c := baseMap k K
  let D := GroupScheme.baseChange c
  have hb' : IsGeometricBorelSubgroup b :=
    ⟨hb, IsBorelSubgroup.baseChange_of_bijective _
      IsAlgClosed.algebraMap_bijective_of_isIntegral hb⟩
  have := hG.smooth
  have := hG.isAffineHom
  have ht' : IsMaximalTorus (T := (CommGroupScheme.baseChange c).obj T) (D.map t) :=
    maximalTorusBaseChangeForward k K _ T t ht
  refine ⟨D.obj B, (CommGroupScheme.baseChange c).obj T, D.map b, D.map t,
    ⟨(hb'.baseChange hG c).1, ht', D.map f, ?_⟩, ?_, ?_⟩
  · rw [← Functor.map_comp, hf]
  · change SubgroupFunctor.range (D.map b ≫ D.map a) = _
    rw [← Functor.map_comp, SubgroupFunctor.range_baseChangeHom,
      SubgroupFunctor.range_baseChangeHom, hbr]
  · change SubgroupFunctor.range (D.map t ≫ D.map a) = _
    rw [← Functor.map_comp, SubgroupFunctor.range_baseChangeHom,
      SubgroupFunctor.range_baseChangeHom, htr]

end Pair

section Tower

variable (F K E : Type u) [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]
  [Algebra K E] [IsScalarTower F K E] (G : GroupScheme (Spec (CommRingCat.of F)))

local notation "B" => GroupScheme.baseChange

private theorem tower_natural (f : G ⟶ G) :
    (B (baseMap K E)).map ((B (baseMap F K)).map f) ≫ (towerBaseChangeIso F K E G).hom =
      (towerBaseChangeIso F K E G).hom ≫ (B (baseMap F E)).map f := by
  have hmap {S T : Scheme.{u}} (c : T ⟶ S) {H : GroupScheme S} (a : H ⟶ H) :
      ((B c).map a).hom.hom.left ≫ pullback.fst H.X.hom c =
        pullback.fst H.X.hom c ≫ a.hom.hom.left := pullback.lift_fst _ _ _
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
      towerBaseChangeIso_hom_fst, hmap, reassoc_of% towerBaseChangeIso_hom_fst]
    erw [reassoc_of% (hmap (baseMap K E) ((B (baseMap F K)).map f)), hmap]
    rfl
  · exact (Over.w _).trans (Over.w _).symm

private theorem tower_coeff (p : rationalPoints (baseChanged F K G)) :
    baseChangeCoeffEquiv F E G (rationalPoints.map (towerBaseChangeIso F K E G).hom
      (rationalExtend K E (baseChanged F K G) p)) =
      GaloisPoint.relativeExtend F K E G (baseChangeCoeffEquiv F K G p) := by
  rw [baseChangeCoeffEquiv_towerBaseChangeIso, baseChangeCoeffEquiv_rationalExtend,
    coefficientBaseChangeEquiv_extend, coefficientBaseChangeEquiv_rationalCoeffEquiv]

private theorem map_eq_of_coeff {H : GroupScheme (Spec (CommRingCat.of E))}
    (f : H ⟶ baseChanged F E G) (x : rationalPoints H) (z : Lie.AffinePoints G E)
    (h : baseChangeCoeffEquiv F E G (rationalPoints.map f x) = z) :
    x ≫ f.hom.hom = (baseChangeCoeffEquiv F E G).symm z := by
  exact (baseChangeCoeffEquiv F E G).eq_symm_apply.mpr h

private theorem tower_extend (p : rationalPoints (baseChanged F K G)) :
    rationalExtend K E (baseChanged F K G) p ≫ (towerBaseChangeIso F K E G).hom.hom.hom =
      (baseChangeCoeffEquiv F E G).symm
        (Lie.affineMap G (IsScalarTower.toAlgHom F K E) (baseChangeCoeffEquiv F K G p)) := by
  exact map_eq_of_coeff F E G (towerBaseChangeIso F K E G).hom
    (rationalExtend K E (baseChanged F K G) p) _ (tower_coeff F K E G p)

/-- The adjoint action on the common scalar extension, with its point
written in the original coefficient coordinates. -/
def commonAction (θ : G ≅ G) (p : Lie.AffinePoints G E) :=
  adjointAt ((B (baseMap F E)).mapIso θ) ((baseChangeCoeffEquiv F E G).symm p)

private theorem intertwine_action {S T : Scheme.{u}} (b : T ⟶ S)
    {H : GroupScheme S} {J : GroupScheme T} (e : (B b).obj H ≅ J)
    (θ : H ≅ H) (τ : J ≅ J)
    (p : Over.mk (𝟙 S) ⟶ H.X) (d : Over.mk (𝟙 T) ⟶ J.X)
    (hn : (B b).map θ.hom ≫ e.hom = e.hom ≫ τ.hom)
    (he : baseChangeBasePoint b H p ≫ e.hom.hom.hom = d) :
    (B b).map (θ.hom ≫ (H.innerIso p).hom) ≫ e.hom = e.hom ≫ τ.hom ≫ (J.innerIso d).hom := by
  rw [Functor.map_comp, baseChange_innerIso_hom, Category.assoc,
    RationalQuasiSemisimple.innerIso_hom_comp, he, ← Category.assoc, hn, Category.assoc]

private theorem rational_action {H : GroupScheme (Spec (CommRingCat.of K))}
    {J : GroupScheme (Spec (CommRingCat.of E))} (e : baseChanged K E H ≅ J)
    (θ : H ≅ H) (τ : J ≅ J) (p : rationalPoints H) (d : rationalPoints J)
    (hn : (B (baseMap K E)).map θ.hom ≫ e.hom = e.hom ≫ τ.hom)
    (he : rationalExtend K E H p ≫ e.hom.hom.hom = d) :
    (B (baseMap K E)).map (adjointAt θ p).hom ≫ e.hom = e.hom ≫ (adjointAt τ d).hom := by
  rw [rationalExtend_eq_baseChangeBasePoint] at he
  exact intertwine_action (baseMap K E) e θ τ p d hn he

private theorem tower_action (θ : G ≅ G) (p : rationalPoints (baseChanged F K G)) :
    (B (baseMap K E)).map (adjointAt ((B (baseMap F K)).mapIso θ) p).hom ≫
      (towerBaseChangeIso F K E G).hom = (towerBaseChangeIso F K E G).hom ≫
      (commonAction F E G θ (Lie.affineMap G (IsScalarTower.toAlgHom F K E)
        (baseChangeCoeffEquiv F K G p))).hom := by
  exact rational_action K E (towerBaseChangeIso F K E G)
    ((B (baseMap F K)).mapIso θ) ((B (baseMap F E)).mapIso θ) p _ (tower_natural F K E G θ.hom)
    (tower_extend F K E G p)

end Tower

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

local notation "bc" => GroupScheme.baseChange

private theorem common_iff (E : Type u) [Field E] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] (p : rationalPoints (baseChanged F K G)) :
    PreservesPair ((bc (baseMap K E)).map (adjointAt ((bc (baseMap F K)).mapIso θ) p).hom) ↔
      PreservesPair (commonAction F E G θ (Lie.affineMap G (IsScalarTower.toAlgHom F K E)
        (baseChangeCoeffEquiv F K G p))).hom := by
  have he := tower_action F K E G θ p
  constructor
  · exact fun h => h.transport (towerBaseChangeIso F K E G) he
  · intro h
    apply h.transport (towerBaseChangeIso F K E G).symm
    rw [Iso.symm_hom, eq_comm, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact he

private theorem common_conjugate {p d : Lie.AffinePoints G K}
    (h : PreservesPair (commonAction F K G θ p).hom) (y : Lie.AffinePoints G K)
    (hy : y * d = p * (y ≫ θ.hom.hom.hom)) : PreservesPair (commonAction F K G θ d).hom := by
  let c := baseChangeCoeffEquiv F K G
  apply h.conjugate (c.symm y)
  apply c.injective
  have he : c (c.symm y ≫ ((bc (baseMap F K)).map θ.hom).hom.hom) = y ≫ θ.hom.hom.hom := by
    exact (baseChangeCoeffEquiv_map F K θ.hom (c.symm y)).trans
      (congrArg (fun z => z ≫ θ.hom.hom.hom) (c.apply_symm_apply y))
  change c (c.symm y * c.symm d) = c (c.symm p * (c.symm y ≫
    ((bc (baseMap F K)).map θ.hom).hom.hom))
  rwa [map_mul, map_mul, he, c.apply_symm_apply, c.apply_symm_apply, c.apply_symm_apply]

/-- Compare the two paths to the larger algebraic closure. A geometric
translate of a point preserving a Borel pair is quasi-semisimple over `K`. -/
theorem quasiSemisimple_of_translate (hG : IsConnectedReductive G) (p : Geom G)
    (hp : PreservesPair (adjointAt ((bc (toAlgebraicClosure F)).mapIso θ)
      ((geomEquiv G).symm p)).hom) (d : rationalPoints (baseChanged F K G))
    (y : Lie.AffinePoints G (AlgebraicClosure K))
    (hy : y * Lie.affineMap G (IsScalarTower.toAlgHom F K (AlgebraicClosure K))
        (baseChangeCoeffEquiv F K G d) =
      Lie.affineMap G (algebraicClosureEmbedding F K) p * (y ≫ θ.hom.hom.hom)) :
    IsQuasiSemisimple ((bc (baseMap F K)).mapIso θ) d := by
  let : Algebra (AlgebraicClosure F) (AlgebraicClosure K) :=
    (algebraicClosureEmbedding F K).toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun a => ((algebraicClosureEmbedding F K).commutes a).symm
  have h := (common_iff (θ := θ) (AlgebraicClosure K) ((geomEquiv G).symm p)).mp
    (hp.extend (hG.baseChange_fieldPoint (toAlgebraicClosure F)) (AlgebraicClosure K))
  have he : baseChangeCoeffEquiv F (AlgebraicClosure F) G ((geomEquiv G).symm p) = p :=
    (geomEquiv G).apply_symm_apply p
  rw [he] at h
  exact (common_iff (θ := θ) (AlgebraicClosure K) d).mpr (common_conjugate h y hy)

/-- The inverse chart sends the preserved pair at the special point to one
on the original group over the algebraic closure. -/
theorem chart_pair [CharZero F] {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} (hq : D.IsSpecialPoint q) (p : Geom G) (hp : D.phi p = q) :
    PreservesPair (adjointAt ((bc (toAlgebraicClosure F)).mapIso θ)
      ((geomEquiv G).symm p)).hom := by
  obtain ⟨A, rfl, -⟩ := hq
  obtain ⟨P⟩ := A.quasiSemisimple
  have h : PreservesPair (L.actionAt A.point).hom :=
    ⟨P.borel, P.torus, P.b, P.t, P.pair, P.preservesBorel, P.preservesTorus⟩
  have he : ((geomEquiv G).symm p ≫ D.groupIso.hom.hom.hom) *
      (geomEquiv L.group).symm D.origin = (geomEquiv L.group).symm A.point := by
    apply (geomEquiv L.group).injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hp
  apply h.transport D.groupIso.symm
  rw [Iso.symm_hom, eq_comm, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  have hc := congrArg Iso.hom D.compatible
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hc
  simp only [adjointAt, QuasiSplitChart.actionAt, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [RationalQuasiSemisimple.innerIso_hom_comp D.groupIso.hom, reassoc_of% hc,
    innerIso_hom_comp_innerIso_hom, he]

end Langlands.Stabilization.TwistedElliptic.SpecialEndpoint
