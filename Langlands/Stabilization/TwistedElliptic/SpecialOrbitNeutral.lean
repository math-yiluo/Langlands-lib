import Langlands.Stabilization.TwistedElliptic.SpecialEndpointLogProof
import Langlands.Stabilization.TwistedElliptic.ClosureTestIso
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry
import Langlands.Stabilization.TwistedElliptic.SpecialRationalFrameProof
import Langlands.Stabilization.TwistedElliptic.OrbitalEndpointQuasiSemisimple
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.AlgebraicGeometry.PointTopology.ProductRingPoints

/-! # Local neutral centralizers along a special orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global Centralizer GaloisPointComparison GaloisH1
open Endoscopy.SimultaneousTransfer InnerFormTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

namespace SpecialOrbit

section Field

variable {k : Type u} [Field k] [CharZero k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- If the conjugation by a geometric point agrees in a closed embedding with
conjugation by a rational point, it descends to a rational automorphism. -/
theorem descend_conj (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    {j : G ⟶ H} (hj : IsClosedSubgroup j) (g : rationalPoints H) (y : Geom G)
    (hy : ∀ a : Geom G, geometricPoint g * onPoints j a * (geometricPoint g)⁻¹ =
        onPoints j (y * a * y⁻¹)) :
    ∃ e : G ≅ G, ∀ a : Geom G, onPoints e.hom a = y * a * y⁻¹ := by
  let b := toAlgebraicClosure k
  let u := (overClosure G).innerIso ((geomEquiv G).symm y)
  have he : (GroupScheme.baseChange b).map j ≫
      ((overClosure H).innerIso (baseChangeBasePoint b H g)).hom =
      u.hom ≫ (GroupScheme.baseChange b).map j := by
    have hg : baseChangeBasePoint b H g = (geomEquiv H).symm (geometricPoint g) := by
      rw [← RationalQuasiSemisimple.geomEquiv_baseChangeBasePoint, MulEquiv.symm_apply_apply]
    rw [hg]
    apply TorusResolution.hom_ext_geom_reductive hG hH
    intro a
    rw [TorusResolution.atGeom_conj, WeylPoints.atGeom_comp', ← WeylPoints.geomIso_eq_atGeom,
      ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom]
    exact (hy a).trans (congrArg (onPoints j) (geomIso_innerIso y a).symm)
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc k (AlgebraicClosure k)
  have : Mono j.hom.hom := hj.mono_overHom
  let e := subgroupConjugacyIsoOfBaseChange b j j g u he
  have h : (GroupScheme.baseChange b).map e.hom = u.hom := by
    have hm := (hj.baseChange b).mono_overHom
    have hr : (SubgroupFunctor.range ((GroupScheme.baseChange b).map j)).IsRepresentedBy
        ((GroupScheme.baseChange b).map j) := ⟨hm, rfl⟩
    apply hr.hom_ext
    rw [← Functor.map_comp, subgroupConjugacyIsoOfBaseChange_hom_comp,
      Functor.map_comp, baseChange_innerIso_hom, he]
  refine ⟨e, fun a => ?_⟩
  rw [WeylPoints.onPoints_eq_atGeom, h]
  exact geomIso_innerIso y a

/-- The descended conjugation identifies the fixed subgroups and hence their
identity components. Geometric conjugacy alone suffices for quasi-semisimplicity. -/
theorem neutral_of_conj (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    {j : G ⟶ H} (hj : IsClosedSubgroup j) (g : rationalPoints H) {θ : G ≅ G}
    {p d : rationalPoints G} (y : Geom G) (hd : endpoint θ p y = geometricPoint d)
    (hy : ∀ a : Geom G, geometricPoint g * onPoints j a * (geometricPoint g)⁻¹ =
        onPoints j (y * a * y⁻¹)) :
    (IsQuasiSemisimple θ p → IsQuasiSemisimple θ d) ∧
    Nonempty (OrbitalSign.neutral θ p hG ≅ OrbitalSign.neutral θ d hG) := by
  have := hG.isAffineHom
  have := hG.smooth
  refine ⟨EllipticTransport.quasiSemisimple θ hd, ?_⟩
  obtain ⟨e, he⟩ := descend_conj hG hH hj g y hy
  have ha : e.hom ≫ (adjointAt θ p).hom = (adjointAt θ d).hom ≫ e.hom := by
    apply EllipticTransport.hom_ext_geom
    intro a
    rw [EllipticTransport.onPoints_comp, EllipticTransport.onPoints_comp, he, he]
    change G.affinePointsTarget (adjointAt θ p).hom _ (y * a * y⁻¹) =
      y * G.affinePointsTarget (adjointAt θ d).hom _ a * y⁻¹
    rw [EllipticTransport.adjoint_points, EllipticTransport.adjoint_points, ← hd, endpoint,
      map_mul, map_mul, map_inv]
    group
  have hr := (full hG θ p).represents.comp_iso e.symm
  rw [fixed_comap_inv e.symm (adjointAt θ p).hom (adjointAt θ d).hom ha] at hr
  exact ⟨IdentityComponent.mapIso (hr.isoOfIsRepresentedBy (full hG θ d).represents)⟩

end Field

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- The inclusion of the original group descends to the prescribed inner form. -/
theorem embedding (hG : IsConnectedReductive G) (Y : P.Inner D) :
    ∃ j : G ⟶ Y.B, IsClosedSubgroup j ∧
      D.groupIso.hom ≫ (bc).map P.j = (bc).map j ≫ Y.e.hom := by
  have := hG.smooth
  have := hG.isAffineHom
  have := Y.reductive.isAffineHom
  obtain ⟨j, hj⟩ := descends_of_geom_equivariant
    (D.groupIso.hom ≫ (bc).map P.j ≫ Y.e.symm.hom) (by
      intro σ x
      simp only [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
        ← WeylPoints.geomIso_eq_atGeom, InnerFormCochain.geomIso_symm_apply]
      apply (geomIso Y.e).injective
      rw [MulEquiv.apply_symm_apply, Y.descent, MulEquiv.apply_symm_apply, D.group_descent,
        map_mul, map_mul, map_inv, onPoints_smul])
  refine ⟨j, ?_, by simp [hj]⟩
  have : Surjective (toAlgebraicClosure F) := (fieldExtension_fpqc F (AlgebraicClosure F)).1
  have : Flat (toAlgebraicClosure F) := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  apply IsClosedSubgroup.of_baseChange_of_isAffine (toAlgebraicClosure F)
  rw [hj]
  exact (IsClosedSubgroup.of_iso D.groupIso).comp
    ((P.closedJ.baseChange (toAlgebraicClosure F)).comp_iso Y.e.symm)

open Enlargement CosetChart

variable {δ ε : AdelicGroupPoints F G} {x : WidePoints P.H}
  {Y : P.Inner D} {j : G ⟶ Y.B}

private theorem translated_eq {A : Type*} [Group A] (x g d e t u : A)
    (h : x * g * d * (u * t)⁻¹ = x * e * u⁻¹) : d = g⁻¹ * e * t := by
  calc
    d = (x * g)⁻¹ * (x * g * d * (u * t)⁻¹) * (u * t) := by group
    _ = _ := by rw [h]; group

private theorem central_cancel {A : Type*} [Group A] (z y d e t : A)
    (h : d = (z * y)⁻¹ * e * (z * t)) (hz : Commute z e) : d = y⁻¹ * e * t := by
  rw [h, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc e, ← hz.eq, mul_assoc z,
    inv_mul_cancel_left, mul_assoc]

private theorem central_conj {A : Type*} [Group A] (z y a : A)
    (hz : Commute z (y * a * y⁻¹)) : (z * y) * a * (z * y)⁻¹ = y * a * y⁻¹ := by
  calc
    _ = z * (y * a * y⁻¹) * z⁻¹ := by group
    _ = _ := by rw [hz.eq, mul_inv_cancel_right]

/-- At a geometric point of the adele spectrum the same element conjugates
both endpoints and acts on the original subgroup by the given translation. -/
theorem at_geometric (hj : D.groupIso.hom ≫ (bc).map P.j = (bc).map j ≫ Y.e.hom)
    (g : AdelicGroupPoints F Y.B) (hx : P.IsTransporter D ε x)
    (hb : P.IsTransporter D δ (Y.acts x g))
    {E : Type u} [Field E] [IsAlgClosed E]
    (b : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of F))
    (v : Over.mk b ⟶ geomAdelicSpec F) :
    ∃ y : Over.mk b ⟶ G.X, let r := v ≫ AdelicPair.scalarExtension F
      r ≫ δ = y⁻¹ * (r ≫ ε) * (y ≫ θ.hom.hom.hom) ∧
      ∀ a : Over.mk b ⟶ G.X, (r ≫ g) * (a ≫ j.hom.hom) * (r ≫ g)⁻¹ =
        (y * a * y⁻¹) ≫ j.hom.hom := by
  obtain ⟨V, u, z, f, -, hs, hp, he⟩ := P.local_factors (Y.wide (extend Y.B g))
  obtain ⟨w, hw⟩ := exists_lift_of_surjective (K := E) u.left v.left
  let p : Over.mk b ⟶ V := Over.homMk w (by rw [← Over.w u, reassoc_of% hw, Over.w])
  have ha : p ≫ u = v := Over.OverMorphism.ext hw
  obtain ⟨y, hy⟩ := chart_surjective D v (p ≫ f)
  have hv := congrArg (fun a => p ≫ a) he
  dsimp only at hv
  rw [← Category.assoc, ha, MonObj.comp_mul, ← Category.assoc p z,
    ← Category.assoc p f, ← hy] at hv
  have hz : (p ≫ z) ≫ P.z.hom.hom ∈ (center P.H).carrier (Over.mk b) :=
    P.central _ ⟨p ≫ z, rfl⟩
  refine ⟨y, of_chart_conj D v y ?_, ?_⟩
  · have hr := hb.1.trans hx.1.symm
    rw [Inner.acts, map_mul] at hr
    have ht := congrArg (fun a => v ≫ a) (translated_eq _ _ _ _ _ _ hr)
    change v ≫ D.phiAdelic δ ≫ P.j.hom.hom = v ≫ ((Y.wide (extend Y.B g))⁻¹ *
      (D.phiAdelic ε ≫ P.j.hom.hom) * (Y.wide (extend Y.B g) ≫ P.twist.hom.hom.hom)) at ht
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc v (Y.wide _), hv,
      MonObj.mul_comp, Category.assoc (p ≫ z), ← Grp.comp_hom_hom, P.onCenter,
      Category.assoc (chart D v y), ← Grp.comp_hom_hom, P.onGroup, Grp.comp_hom_hom] at ht
    have : Mono P.j.hom.hom := P.closedJ.mono_overHom
    apply (cancel_mono P.j.hom.hom).mp
    rw [Category.assoc, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      Category.assoc v, Category.assoc (chart D v y)]
    exact central_cancel _ _ _ _ _ ht (commute_of_mem_center hz _)
  · intro a
    have hsquare (t : Over.mk b ⟶ G.X) :
        (TestIso.ofClosure Y.e).atTest v (t ≫ j.hom.hom) = chart D v t ≫ P.j.hom.hom :=
      TestIso.ofClosure_square Y.e D.groupIso hj v t
    have hg : (TestIso.ofClosure Y.e).atTest v ((v ≫ AdelicPair.scalarExtension F) ≫ g) =
        v ≫ Y.wide (extend Y.B g) := by
      rw [Category.assoc]
      change (TestIso.ofClosure Y.e).atTest v (v ≫ extend Y.B g) = _
      rw [← TestIso.pull_wide, TestIso.ofClosure_wide]
      rfl
    apply ((TestIso.ofClosure Y.e).atTest v).injective
    rw [map_mul, map_mul, map_inv, hg, hv, hsquare, hsquare, chart_mul, chart_mul,
      chart_inv, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
    exact central_conj _ _ _ (commute_of_mem_center hz _)

open Langlands.AlgebraicGeometry.PointTopology

private abbrev closureTest (K : Type u) [Field K] :=
  (algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K (AlgebraicClosure K)))

private theorem geometricPoint_constant {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (a : rationalPoints H) :
    geometricPoint a = H.constantPoint a (closureTest k) := by
  apply Over.OverMorphism.ext
  change baseMap k (AlgebraicClosure k) ≫ (rationalCoeffEquiv k H a).left =
    baseMap k (AlgebraicClosure k) ≫ a.left
  rw [rationalCoeffEquiv_left]

variable {K : Type u} [Field K] [Algebra F K]

private def restrictTest (F K : Type u) [Field F] [Field K] [Algebra F K] :
    (Over.map (baseMap F K)).obj (closureTest K) ⟶ Over.mk (baseMap F K) :=
  Over.homMk (closureTest K).hom (by simp)

private theorem lift_projection (φ : 𝔸[F] →ₐ[F] K) :
    ∃ v : (Over.map (baseMap F K)).obj (closureTest K) ⟶ geomAdelicSpec F,
      v ≫ AdelicPair.scalarExtension F = restrictTest F K ≫ ringTestMap F φ := by
  let s : (Over.map (baseMap F K)).obj (closureTest K) ⟶ ringTest F (AlgebraicClosure K) :=
    Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact (baseMap_tower F K (AlgebraicClosure K)).symm)
  let i := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  let β : GeomAdeles F →ₐ[F] AlgebraicClosure K := Algebra.TensorProduct.lift
    (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] AlgebraicClosure K) (i.comp φ)
    (fun _ _ => Commute.all _ _)
  have hs : s ≫ ringTestMap F i = restrictTest F K := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  refine ⟨s ≫ ringTestMap F β, ?_⟩
  change (s ≫ ringTestMap F β) ≫
    ringTestMap F (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F) = _
  rw [Category.assoc, ← ringTestMap_comp, show β.comp Algebra.TensorProduct.includeRight =
    i.comp φ from Algebra.TensorProduct.lift_comp_includeRight' _ _ _, ringTestMap_comp,
    ← Category.assoc, hs]

/-- Evaluation of an adelic point as a rational point of the base change. -/
abbrev projected {H : GroupScheme (Spec (CommRingCat.of F))}
    (φ : 𝔸[F] →ₐ[F] K) (a : AdelicGroupPoints F H) :=
  (baseChangeCoeffEquiv F K H).symm (Lie.affineMap H φ a)

private theorem projected_point {H : GroupScheme (Spec (CommRingCat.of F))}
    (φ : 𝔸[F] →ₐ[F] K) (a : AdelicGroupPoints F H) :
    baseChangePointsEquiv (baseMap F K) H (closureTest K) (geometricPoint (projected φ a)) =
      (restrictTest F K ≫ ringTestMap F φ) ≫ a := by
  rw [geometricPoint_constant, Category.assoc]
  exact baseChangePointsEquiv_constantPoint_symm H (baseMap F K) (ringTestMap F φ ≫ a) (closureTest K)

set_option maxHeartbeats 1500000 in
/-- The neutral centralizers are isomorphic over the coefficient field of any
projection of the adeles, and quasi-semisimplicity passes along the orbit. -/
theorem projected_neutral [CharZero K] (hG : IsConnectedReductive G)
    (g : AdelicGroupPoints F Y.B) (hx : P.IsTransporter D ε x)
    (hb : P.IsTransporter D δ (Y.acts x g)) (φ : 𝔸[F] →ₐ[F] K) :
    let a := (GroupScheme.baseChange (baseMap F K)).mapIso θ
    let h := hG.baseChange_fieldPoint (baseMap F K)
    (IsQuasiSemisimple a (projected φ ε) → IsQuasiSemisimple a (projected φ δ)) ∧
      Nonempty (OrbitalSign.neutral a (projected φ ε) h ≅
        OrbitalSign.neutral a (projected φ δ) h) := by
  let b := baseMap F K
  let T := closureTest K
  obtain ⟨j, hj, hs⟩ := embedding hG Y
  obtain ⟨v, hv⟩ := lift_projection φ
  obtain ⟨y, hy, ha⟩ := at_geometric hs g hx hb (E := AlgebraicClosure K) (T.hom ≫ b) v
  dsimp only at hy ha
  rw [hv] at hy ha
  let E := baseChangePointsEquiv b G T
  let C := baseChangePointsEquiv b Y.B T
  refine neutral_of_conj (hG.baseChange_fieldPoint b) (Y.reductive.baseChange_fieldPoint b)
    (hj.baseChange b) (projected φ g) (E.symm y) (E.injective ?_) ?_
  · have he : E ((baseChanged F K G).affinePointsTarget
        ((GroupScheme.baseChange b).mapIso θ).hom _ (E.symm y)) = y ≫ θ.hom.hom.hom := by
      change baseChangePointsEquiv b G T
        (E.symm y ≫ ((GroupScheme.baseChange b).map θ.hom).hom.hom) = _
      rw [baseChangePointsEquiv_comp]
      exact congrArg (fun z => z ≫ θ.hom.hom.hom) (E.apply_symm_apply y)
    rw [endpoint, map_mul, map_mul, map_inv]
    exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg Inv.inv (E.apply_symm_apply y))
      (projected_point φ ε)) he).trans (hy.symm.trans (projected_point φ δ).symm)
  · intro a
    have hj' (t : Geom (baseChanged F K G)) :
        C (onPoints ((GroupScheme.baseChange b).map j) t) = E t ≫ j.hom.hom := by
      change baseChangePointsEquiv b Y.B T (t ≫ ((GroupScheme.baseChange b).map j).hom.hom) = _
      rw [baseChangePointsEquiv_comp]
    have hg : C (geometricPoint (projected φ g)) = (restrictTest F K ≫ ringTestMap F φ) ≫ g :=
      projected_point φ g
    apply C.injective
    rw [map_mul, map_mul, map_inv, hj', hj', hg, map_mul, map_mul, map_inv, E.apply_symm_apply]
    exact ha (E a)

end SpecialOrbit

end Langlands.Stabilization.TwistedElliptic
