import Langlands.Stabilization.TwistedElliptic.RationalTransportSteps
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # A rational point whose translate is the point of an `L`-pair is quasi-semisimple -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer

universe u

namespace RationalQuasiSemisimple

section General

variable {S : Scheme.{u}} {G H K : GroupScheme S}

theorem constantPoint_mul (g h : Over.mk (𝟙 S) ⟶ G.X) (T : Over S) :
    G.constantPoint (g * h) T = G.constantPoint g T * G.constantPoint h T :=
  MonObj.comp_mul _ _ _

theorem constantPoint_comp (f : G ⟶ H) (g : Over.mk (𝟙 S) ⟶ G.X) (T : Over S) :
    H.constantPoint (g ≫ f.hom.hom) T = G.constantPoint g T ≫ f.hom.hom :=
  (Category.assoc _ _ _).symm

/-- A homomorphism carries an inner automorphism to the inner automorphism
of the image point. -/
@[reassoc]
theorem innerIso_hom_comp (f : G ⟶ H) (g : Over.mk (𝟙 S) ⟶ G.X) :
    (G.innerIso g).hom ≫ f = f ≫ (H.innerIso (g ≫ f.hom.hom)).hom := by
  apply hom_ext_points
  intro T x
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    comp_innerIso_hom, comp_innerIso_hom, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
    constantPoint_comp]

/-- Inner automorphisms compose as the points multiply. -/
@[reassoc]
theorem innerIso_hom_comp_innerIso_hom (g h : Over.mk (𝟙 S) ⟶ G.X) :
    (G.innerIso g).hom ≫ (G.innerIso h).hom = (G.innerIso (h * g)).hom := by
  apply hom_ext_points
  intro T x
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, comp_innerIso_hom,
    comp_innerIso_hom, constantPoint_mul]
  group

/-- Composition with a fixed homomorphism respects equality of ranges. -/
theorem range_comp_congr {H' : GroupScheme S} {f : H ⟶ G} {f' : H' ⟶ G} (h : G ⟶ K)
    (hf : SubgroupFunctor.range f = SubgroupFunctor.range f') :
    SubgroupFunctor.range (f ≫ h) = SubgroupFunctor.range (f' ≫ h) := by
  have key : ∀ {T : Over S} (m : T ⟶ G.X),
      (∃ y, y ≫ f.hom.hom = m) ↔ ∃ y, y ≫ f'.hom.hom = m := fun {T} m => by
    change m ∈ (SubgroupFunctor.range f).carrier T ↔ m ∈ (SubgroupFunctor.range f').carrier T
    rw [hf]
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun z => ?_
  change (∃ y, y ≫ (f ≫ h).hom.hom = z) ↔ ∃ y, y ≫ (f' ≫ h).hom.hom = z
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := (key (y ≫ f.hom.hom)).mp ⟨y, rfl⟩
    exact ⟨y', by rw [hy']⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := (key (y ≫ f'.hom.hom)).mpr ⟨y, rfl⟩
    exact ⟨y', by rw [hy']⟩

end General

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

/-- The pulled-back base point of a rational point corresponds to its
geometric point. -/
theorem geomEquiv_baseChangeBasePoint (p : rationalPoints G) :
    geomEquiv G (baseChangeBasePoint (toAlgebraicClosure F) G p) = geometricPoint p := by
  rw [← rationalExtend_eq_baseChangeBasePoint F (AlgebraicClosure F) G p]
  exact GaloisPointComparison.baseChangeCoeffEquiv_rationalExtend F (AlgebraicClosure F) G p

/-- The defining identity `q θ*(w) = w φ(p)` of the translate, in rational
points over the algebraic closure. -/
theorem point_identity (D : TwistedInnerForm θ L) (p : rationalPoints G) (w q : Geom L.group)
    (hq : D.translate w (geometricPoint p) = q) :
    (geomEquiv L.group).symm w *
        ((baseChangeBasePoint (toAlgebraicClosure F) G p ≫ D.groupIso.hom.hom.hom) *
          (geomEquiv L.group).symm D.origin) =
      (geomEquiv L.group).symm q *
        ((geomEquiv L.group).symm w ≫ L.twistClosure.hom.hom.hom) := by
  apply (geomEquiv L.group).injective
  have hψ : geomEquiv L.group
      (baseChangeBasePoint (toAlgebraicClosure F) G p ≫ D.groupIso.hom.hom.hom) =
      geomIso D.groupIso (geometricPoint p) := by
    rw [← geomEquiv_baseChangeBasePoint p]
    simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      rationalPoints.mapEquiv_apply, rationalPoints.map_apply]
  have hθ : geomEquiv L.group ((geomEquiv L.group).symm w ≫ L.twistClosure.hom.hom.hom) =
      geomAut L.twist w := by
    simp only [geomAut, geomIso, MulEquiv.trans_apply, rationalPoints.mapEquiv_apply,
      rationalPoints.map_apply]
  have hq' : w⁻¹⁻¹ * (geomIso D.groupIso (geometricPoint p) * D.origin) *
      geomAut L.twist w⁻¹ = q := hq
  rw [map_mul, map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, hψ, hθ, ← hq', map_inv, inv_inv]
  group

/-- Conjugation `g ↦ w ψ(g) w⁻¹` intertwines the action of `p θ` with that
of `q θ*`. -/
theorem intertwine (D : TwistedInnerForm θ L) (p : rationalPoints G) (w q : Geom L.group)
    (hq : D.translate w (geometricPoint p) = q) :
    (GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt θ p).hom ≫
        (D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm w)).hom =
      (D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm w)).hom ≫
        (L.actionAt q).hom := by
  have hc := congrArg Iso.hom D.compatible
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hc
  simp only [adjointAt, QuasiSplitChart.actionAt, Iso.trans_hom, Functor.map_comp,
    baseChange_innerIso_hom, Category.assoc]
  rw [innerIso_hom_comp_assoc D.groupIso.hom, reassoc_of% hc,
    innerIso_hom_comp_assoc L.twistClosure.hom, innerIso_hom_comp_innerIso_hom_assoc,
    innerIso_hom_comp_innerIso_hom, innerIso_hom_comp_innerIso_hom,
    point_identity D p w q hq]
  rfl

/-- A rational point whose translate is the point of an `L`-pair is
quasi-semisimple. -/
theorem rationalQuasiSemisimple : RationalQuasiSemisimpleStatement.{u} := by
  intro F _ _ G θ L D p w A hq
  obtain ⟨P⟩ := A.quasiSemisimple
  let χ := D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm w)
  have hχ : χ.symm.hom ≫
      (GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt θ p).hom =
      (L.actionAt A.point).hom ≫ χ.symm.hom := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact intertwine D p w A.point hq
  obtain ⟨hb, ht, f, hf⟩ := P.pair
  unfold IsQuasiSemisimple
  dsimp only
  refine ⟨P.borel, P.torus, P.b ≫ χ.symm.hom, P.t ≫ χ.symm.hom,
    ⟨hb.comp_iso χ.symm, ht.comp_iso χ.symm, f, by rw [← Category.assoc, hf]⟩, ?_, ?_⟩
  · rw [Category.assoc, hχ, ← Category.assoc]
    exact range_comp_congr _ P.preservesBorel
  · rw [Category.assoc, hχ, ← Category.assoc]
    exact range_comp_congr _ P.preservesTorus

end RationalQuasiSemisimple

end Langlands.Stabilization.TwistedElliptic
