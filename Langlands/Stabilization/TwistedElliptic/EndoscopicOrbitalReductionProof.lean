import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbitalParts
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.Stabilization.TwistedElliptic.OrbitalAverage
import Langlands.Stabilization.TwistedElliptic.KappaOrbitalReductionProof
import Langlands.GroupScheme.TensorGaloisPoint
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Adjoint.InnerAction
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Reduction of the endoscopic orbital comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1 Adelic Centralizer StableIndexCount

universe u

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)

/-- The right descent factors cancel in the quotient of any two origins. -/
theorem chart_bijective (y : A.APoints D) : Function.Bijective (A.chart D y) := by
  let _ := A.M.reductive.isAffineHom
  let _ : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  constructor
  · intro g h e
    have he : extend A.M.group g * y.val = extend A.M.group h * y.val :=
      congrArg Subtype.val e
    exact TensorGaloisPoint.extend_injective F (AlgebraicClosure F) 𝔸[F] A.M.group
      (mul_right_cancel he)
  · intro w
    have hfix : ∀ σ : Gal F, action A.M.group σ (w.val * y.val⁻¹) = w.val * y.val⁻¹ := by
      intro σ
      rw [map_mul, map_inv, w.property, y.property, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel_right]
    obtain ⟨g, hg⟩ := exists_extend_of_fixed _ hfix
    refine ⟨g, Subtype.ext ?_⟩
    change extend A.M.group g * y.val = w.val
    rw [hg, inv_mul_cancel_right]

/-- Conjugation by a point of the central form descends through the adjoint quotient. -/
theorem exists_adjoint (p : A.M.FPoints D) :
    ∃ φ : A.M.group ≅ A.M.group, ∀ x, onPoints φ.hom x = p.val * x * p.val⁻¹ := by
  obtain ⟨Q, q, hq⟩ := adjointQuotientExistence F A.M.group A.M.reductive
  let _ := hq.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  let _ : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have hfix : ∀ σ : Gal F, σ • onPoints q p.val = onPoints q p.val := by
    intro σ
    have hp : (A.M.z D σ)⁻¹ * (σ • p.val) = p.val := p.property σ
    have hz : onPoints q (A.M.z D σ) = 1 :=
      (hq.mem_center_iff_comp_eq_one _ _).mp (A.M.z_central D σ)
    rw [← onPoints_smul, inv_mul_eq_iff_eq_mul.mp hp, map_mul, hz, one_mul]
  obtain ⟨r, hr⟩ := exists_geometricPoint hfix
  rw [geometricPoint_eq_constantPoint] at hr
  let a := hq.innerAction
  have hn : ∀ {T T' : Over (Spec (CommRingCat.of F))} (b : T' ⟶ T) (x : T ⟶ A.M.group.X),
      a.pointAut T' (Q.constantPoint r T') (b ≫ x) =
        b ≫ a.pointAut T (Q.constantPoint r T) x := by
    intro T T' b x
    exact ((a.naturality b (Q.constantPoint r T) x).trans
      (by rw [Q.constantPoint_naturality]; rfl)).symm
  refine ⟨isoOfPoints (fun T => a.pointAut T (Q.constantPoint r T)) hn, fun x => ?_⟩
  refine (comp_isoOfPoints_hom _ _ _ x).trans ?_
  change a.act (Q.constantPoint r _) x = _
  rw [hr]
  exact hq.innerAction_act_lift p.val x

omit [NumberField F] in
/-- An automorphism acting by geometric conjugation fixes every rational character. -/
theorem adjoint_characterRestrict (hG : IsConnectedReductive G) (p : Geom G)
    (hθ : ∀ x, onPoints θ.hom x = p * x * p⁻¹) :
    characterRestrict θ.hom = AddMonoidHom.id _ := by
  let _ := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom
  have : IsSeparated (Gm (Spec (CommRingCat.of F))).X.hom := by
    have : IsSeparated Gm.overSpecZ.{u}.hom := by
      change IsSeparated (Spec.map _)
      infer_instance
    change IsSeparated (Limits.pullback.snd _ (Gm.toSpecZ _))
    infer_instance
  apply AddMonoidHom.ext
  intro χ
  have e : θ.hom.hom.hom ≫ χ.toMul.hom.hom = χ.toMul.hom.hom := by
    apply SplitExistence.ext_of_extPoints (AlgebraicClosure F)
    intro x
    rw [← Category.assoc]
    apply (Gm.pointsEquiv _ _).injective
    let y : Geom G := x
    change characterEval χ _ (onPoints θ.hom y) = characterEval χ _ y
    rw [hθ, map_mul, map_mul, map_inv, mul_comm _ (characterEval χ _ y), mul_inv_cancel_right]
  apply rationalCharacters.ext_characterEval
  intro T x
  change characterEval (characterRestrict θ.hom χ) T x = characterEval χ T x
  rw [characterEval_apply, characterRestrict_apply, Grp.comp_hom_hom, e]
  rfl

omit [NumberField F] in
/-- The moving quotient vanishes for an automorphism acting by conjugation. -/
theorem splitRegular_adjoint (hG : IsConnectedReductive G) (p : Geom G)
    (hθ : ∀ x, onPoints θ.hom x = p * x * p⁻¹) : SplitRegular θ := by
  have h : quotientDifference θ = 1 := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      have hx : splitDifference θ x = 0 := by
        rw [splitDifference, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        change AddMonoidHom.comp x (characterRestrict θ.hom) = x
        rw [adjoint_characterRestrict hG p hθ]
        rfl
      change Submodule.Quotient.mk (p := fixedSpace θ) (splitDifference θ x) =
        Submodule.Quotient.mk x
      rw [hx, Submodule.Quotient.mk_zero]
      exact ((Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hx)).symm
  rw [SplitRegular, h]
  exact isUnit_one

variable {A D} {p q : A.M.FPoints D}

namespace OrbitalData

/-- A single change of variables works for every function on the central form. -/
theorem orbital_eq_of_stable (ht : EndoscopicStableTransportStatement.{u})
    (hG : IsConnectedReductive G) (hpq : A.Stable p.val q.val)
    (m : A.OrbitalData D p) (n : A.OrbitalData D q) (f : A.FunctionSpace D) :
    m.orbital f = n.orbital f := by
  let _ := m.dx.topology
  let _ := n.dx.topology
  let _ := borel (Kappa.Space m.unitPoint)
  let _ := borel (Kappa.Space n.unitPoint)
  let _ : BorelSpace (Kappa.Space m.unitPoint) := ⟨rfl⟩
  let _ : BorelSpace (Kappa.Space n.unitPoint) := ⟨rfl⟩
  obtain ⟨e, he, hc⟩ := ht hG D A p q hpq m n
  refine Eq.trans ?_ (he.integral_comp e.measurableEmbedding
    (Kappa.integrand n.unitPoint n.R 1 (A.pull D q f)))
  unfold orbital Kappa.orbital
  apply integral_congr_ae
  filter_upwards with c
  simp only [Kappa.integrand, Kappa.weight, pull, Function.comp_apply, (hc c).1, (hc c).2]
  rfl

/-- Joint properness controls the support after integrating over the split centre. -/
theorem good_average (hk : KappaOrbitalStatement.{u}) (hm : HomogeneousMeasureStatement.{u})
    (m : A.OrbitalData D p) {f : A.FunctionSpace D} (hf : A.TestFunction D f)
    (dz : SplitMeasure A.M.group) (hz : IsSplitHaar dz) : m.Good (A.average D dz f) := by
  let _ := m.dx.topology
  have hx := ((hm A.M.reductive m.origin.φ 1 m.origin.elliptic.1).2 m.dx m.normalized).1
  let _ := hx.1
  let _ := hx.2.2.1
  let _ := hz.1
  have hg := hk A.M.reductive m.origin.φ m.origin.elliptic.1 m.origin.regular m.unitPoint
    m.dx m.normalized
  have he := hg.1.2.1
  rw [m.origin.fixed] at he
  have hav := Kappa.integral_comp_of_isProperMap he dz (g := A.pull D p f)
    (hf _).1.1 (hf _).2.1
  refine Kappa.good_of_pullback m.unitPoint m.R m.dx 1 (A.pull D p (A.average D dz f))
    hx hg.1 (hg.2 m.R 1).1 ?_ ?_
  · simpa only [Function.comp_def, pull_average] using hav.1
  · simpa only [Function.comp_def, pull_average] using hav.2

end OrbitalData

end EllipticEndoscopy

/-- The chart, origin and stable orbital comparisons from the geometric inputs. -/
theorem endoscopicOrbital_of_parts : EndoscopicOrbitalReductionStatement.{u} := by
  intro hk hm he ht F _ _ L G hG θ D A
  refine ⟨A.chart_bijective D, fun p => ⟨?_, ?_⟩⟩
  · intro U hU
    obtain ⟨φ, hφ⟩ := A.exists_adjoint D p
    exact ⟨⟨φ, hφ, he hG D A p U hU φ hφ,
      EllipticEndoscopy.splitRegular_adjoint A.M.reductive p.val hφ⟩⟩
  · intro q hpq m n f hf
    have h := EllipticEndoscopy.OrbitalData.orbital_eq_of_stable ht hG hpq m n
    exact ⟨h f, fun dz hz => ⟨m.good_average hk hm hf dz hz, h _⟩⟩

end Langlands.Stabilization.TwistedElliptic
