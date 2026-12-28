import Langlands.Stabilization.TwistedElliptic.OrbitalEndpointQuasiSemisimpleStatement
import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.Stabilization.TwistedElliptic.RationalQuasiSemisimple
import Langlands.GroupScheme.Absolute.GeometricBorelBaseChange
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.PointCentralizer

/-! # Quasi-semisimplicity under field extension and passage to an adelic endpoint -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisPointComparison Endoscopy.SimultaneousTransfer

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {p : rationalPoints G}

private theorem preserved_range {S S' : Scheme.{u}} (a : S' ⟶ S)
    {G B : GroupScheme S} {H : GroupScheme S'} (b : B ⟶ G) (f : G ⟶ G)
    (e : (GroupScheme.baseChange a).obj G ≅ H) (g : H ⟶ H)
    (hf : SubgroupFunctor.range (b ≫ f) = SubgroupFunctor.range b)
    (he : (GroupScheme.baseChange a).map f ≫ e.hom = e.hom ≫ g) :
    SubgroupFunctor.range (((GroupScheme.baseChange a).map b ≫ e.hom) ≫ g) =
      SubgroupFunctor.range ((GroupScheme.baseChange a).map b ≫ e.hom) := by
  rw [Category.assoc, ← he, ← Category.assoc, ← Functor.map_comp]
  apply RationalQuasiSemisimple.range_comp_congr
  rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom, hf]

set_option maxHeartbeats 1000000 in
/-- Extend a preserved Borel pair along the embedding of algebraic closures. -/
theorem IsQuasiSemisimple.fieldExtension (hp : IsQuasiSemisimple θ p)
    (hG : IsConnectedReductive G) (K : Type u) [Field K] [Algebra F K] :
    IsQuasiSemisimple ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
      (rationalExtend F K G p) := by
  obtain ⟨B, T, b, t, ⟨hb, ht, f, hf⟩, hbr, htr⟩ := hp
  let a := algebraicClosureBaseMap F K
  let D := GroupScheme.baseChange a
  let e := (algebraicClosureBaseChangeIso F K).app G
  have h := hG.baseChange_fieldPoint (toAlgebraicClosure F)
  have hb' : IsGeometricBorelSubgroup b :=
    ⟨hb, IsBorelSubgroup.baseChange_of_bijective _
      IsAlgClosed.algebraMap_bijective_of_isIntegral hb⟩
  let : Algebra (AlgebraicClosure F) (AlgebraicClosure K) :=
    (algebraicClosureEmbedding F K).toRingHom.toAlgebra
  let : Smooth ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G).X.hom := h.smooth
  let : IsAffineHom ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G).X.hom :=
    h.isAffineHom
  have ht' : IsMaximalTorus (T := (CommGroupScheme.baseChange a).obj T) (D.map t) :=
    maximalTorusBaseChangeForward (AlgebraicClosure F) (AlgebraicClosure K) _ T t ht
  have he := algebraicClosureBaseChangeIso_hom_naturality F K (adjointAt θ p).hom
  have had : (GroupScheme.baseChange (baseMap F K)).map (adjointAt θ p).hom =
      (adjointAt ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
        (rationalExtend F K G p)).hom := by
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      rationalExtend_eq_baseChangeBasePoint]
    rfl
  rw [had] at he
  refine ⟨D.obj B, (CommGroupScheme.baseChange a).obj T, D.map b ≫ e.hom, D.map t ≫ e.hom,
    ⟨(hb'.baseChange h a).1.comp_iso e, ht'.comp_iso e, D.map f, ?_⟩,
    preserved_range a b _ e _ hbr he, preserved_range a t _ e _ htr he⟩
  exact (Category.assoc (D.map f) (D.map b) e.hom).symm.trans
    (congrArg (fun z => z ≫ e.hom) ((D.map_comp f b).symm.trans (congrArg D.map hf)))

namespace OrbitalSign

private abbrev closureTest (K : Type u) [Field K] :=
  (algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K (AlgebraicClosure K)))

private theorem geometricPoint_constant (q : rationalPoints G) :
    geometricPoint q = G.constantPoint q (closureTest F) := by
  apply Over.OverMorphism.ext
  change baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F G q).left =
    baseMap F (AlgebraicClosure F) ≫ q.left
  rw [rationalCoeffEquiv_left]

variable [NumberField F] {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {c : AdelicCoset i} {δ : AdelicGroupPoints F G} {K : Type u} [Field K] [Algebra F K]

/-- The equation for an endpoint at a geometric point of the adele spectrum. -/
theorem endpoint_geometric {L : Type u} [Field L] [IsAlgClosed L]
    (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of F))
    (v : Over.mk b ⟶ adelicSpec F) (hδ : c.HasEndpoint θ p δ) :
    ∃ x : Over.mk b ⟶ G.X, v ≫ δ = x⁻¹ * (v ≫ adelicPoint p) * (x ≫ θ.hom.hom.hom) := by
  obtain ⟨U, u, -, hs, hf, y, hy⟩ := c.localSection
  obtain ⟨w, hw⟩ := exists_lift_of_surjective (K := L) u.left v.left
  let a : Over.mk b ⟶ U := Over.homMk w (by rw [← Over.w u, reassoc_of% hw, Over.w])
  have ha : a ≫ u = v := Over.OverMorphism.ext hw
  have h := hδ _ _ _ (c.pull u a y hy)
  rw [ha] at h
  exact ⟨a ≫ y, h⟩

set_option maxHeartbeats 1000000 in
/-- Over the algebraic closure of the coefficient field, the projection of an
endpoint is twisted conjugate to the projection of the diagonal point. -/
theorem projected_endpoint_geometric (φ : 𝔸[F] →ₐ[F] K) (hδ : c.HasEndpoint θ p δ) :
    ∃ x : Geom (baseChanged F K G),
      endpoint ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ (adelicPoint p))) x =
      geometricPoint ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ)) := by
  let b := baseMap F K
  let T := closureTest K
  let r : (Over.map b).obj T ⟶ Over.mk b := Over.homMk T.hom (by simp)
  let v : Over.mk b ⟶ adelicSpec F := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom φ).op
  obtain ⟨y, hy⟩ : ∃ y : (Over.map b).obj T ⟶ G.X,
      (r ≫ v) ≫ δ = y⁻¹ * ((r ≫ v) ≫ adelicPoint p) * (y ≫ θ.hom.hom.hom) :=
    endpoint_geometric (L := AlgebraicClosure K) (T.hom ≫ b) (r ≫ v) hδ
  let E := baseChangePointsEquiv b G T
  have h (z : AdelicGroupPoints F G) :
      E (geometricPoint ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ z))) =
        (r ≫ v) ≫ z := by
    rw [geometricPoint_constant, Category.assoc]
    exact baseChangePointsEquiv_constantPoint_symm G b (v ≫ z) T
  refine ⟨E.symm y, E.injective ?_⟩
  have he : E ((baseChanged F K G).affinePointsTarget
      ((GroupScheme.baseChange b).mapIso θ).hom _ (E.symm y)) = y ≫ θ.hom.hom.hom := by
    change baseChangePointsEquiv b G T
      (E.symm y ≫ ((GroupScheme.baseChange b).map θ.hom).hom.hom) = _
    rw [baseChangePointsEquiv_comp]
    exact congrArg (fun z => z ≫ θ.hom.hom.hom) (E.apply_symm_apply y)
  rw [endpoint, map_mul, map_mul, map_inv]
  exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg Inv.inv (E.apply_symm_apply y))
    (h (adelicPoint p))) he).trans (hy.symm.trans (h δ).symm)

/-- At a field-valued point of the adele spectrum the diagonal remains quasi-semisimple. -/
theorem projected_diagonal_quasiSemisimple (hG : IsConnectedReductive G)
    (hp : IsQuasiSemisimple θ p) (φ : 𝔸[F] →ₐ[F] K) :
    IsQuasiSemisimple ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
      ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ (adelicPoint p))) := by
  rw [projected_adelicPoint]
  exact hp.fieldExtension hG K

/-- Geometric twisted conjugacy carries quasi-semisimplicity to a projected endpoint. -/
theorem projected_endpoint_quasiSemisimple (hG : IsConnectedReductive G)
    (hp : IsQuasiSemisimple θ p) (hδ : c.HasEndpoint θ p δ) (φ : 𝔸[F] →ₐ[F] K) :
    IsQuasiSemisimple ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
      ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ)) := by
  have h := hG.baseChange_fieldPoint (baseMap F K)
  let : IsAffineHom (baseChanged F K G).X.hom := h.isAffineHom
  let : Smooth (baseChanged F K G).X.hom := h.smooth
  obtain ⟨x, hx⟩ := projected_endpoint_geometric φ hδ
  exact EllipticTransport.quasiSemisimple _ hx (projected_diagonal_quasiSemisimple hG hp φ)

end OrbitalSign

open OrbitalSign

/-- Specialize the diagonal and endpoint results to finite and real projections. -/
theorem orbitalEndpointQuasiSemisimple : OrbitalEndpointQuasiSemisimpleStatement.{u} := by
  intro F _ _ G hG θ p hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun v => projected_diagonal_quasiSemisimple (K := FiniteCompletion F v) hG hp
      (adeleProjection F (.inr v))
  · exact fun w => projected_diagonal_quasiSemisimple (K := w.val.Completion) hG hp
      (adeleProjection F (.inl w.val))
  · intro I i c δ hδ
    constructor
    · exact fun v => projected_endpoint_quasiSemisimple (K := FiniteCompletion F v) hG hp hδ
        (adeleProjection F (.inr v))
    · exact fun w => projected_endpoint_quasiSemisimple (K := w.val.Completion) hG hp hδ
        (adeleProjection F (.inl w.val))

end Langlands.Stabilization.TwistedElliptic
