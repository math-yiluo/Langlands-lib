import Langlands.TraceFormula.Local.ConstantTerm.ArchChart
import Langlands.TraceFormula.Local.ConstantTerm.ArchDiscriminant
import Langlands.TraceFormula.Local.ConstantTerm.ArchFiltered
import Langlands.GroupScheme.Unipotent.ExponentialCoordinates

/-! # Modulus, commutator Jacobian and discriminants for archimedean Levi charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
namespace Langlands.TraceFormula.Local.ConstantTerm
open Langlands.Endoscopy Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean

universe u v w z

namespace LeviChart

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)

/-- The change of origin by `m⁻¹` induces conjugation by `i(m)⁻¹` on the radical. -/
private theorem exists_adU_intertwiner (p : Y) (m : M) :
    ∃ e : P.U ≃ₜ* P.U, ∀ u, P.adU (C.conj m p) (e u) = e (P.adU p u) := by
  let q := C.left m⁻¹ p
  let e := (P.adU p).symm.trans (P.adU q)
  have he (u : P.U) : e (P.adU p u) = P.adU q u := by
    change P.adU q ((P.adU p).symm (P.adU p u)) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hm (u : P.U) : P.i m * (e u).val = u.val * P.i m := by
    obtain ⟨v, rfl⟩ := (P.adU p).surjective u
    rw [he, LeviChart.adU_apply, LeviChart.adU_apply, show P.j q = B.left (P.i m⁻¹) (P.j p) from P.left _ _,
      B.ad_left, MulEquiv.trans_apply, MulAut.conj_apply, map_inv, inv_inv]
    group
  refine ⟨e, fun u => ?_⟩
  rw [he]
  apply Subtype.ext
  rw [LeviChart.adU_apply, LeviChart.adU_apply, show C.conj m p = C.right q m from rfl, P.right]
  apply (B.left_bijective (B.right (P.j q) (P.i m))).injective
  change B.left _ _ = B.left _ _
  rw [← B.right_eq_left_ad, ← B.right_mul, hm, B.right_mul, B.right_eq_left_ad (P.j q) u.val,
    B.commute]

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

private theorem jacobian_of_map (p : Y) (a : ℝ≥0) (ha : 0 < a)
    (du : Measure P.U) [du.IsHaarMeasure]
    (h : du.map (P.commutator p) = (a : ℝ≥0∞)⁻¹ • du) : P.Jacobian p a := by
  refine ⟨ha, fun m ν hν => ?_⟩
  obtain ⟨e, he⟩ := P.exists_adU_intertwiner p m
  have hc (y : Y) : Continuous (P.commutator y) := by unfold commutator; fun_prop
  apply ParabolicChart.change_haar du ν (hc _).measurable
  refine ParabolicChart.conjugate_scale du e (hc _) (hc _) (fun u => ?_) h
  unfold commutator
  rw [map_mul, ← map_inv]
  congr 1
  apply (P.adU (C.conj m p)).injective
  rw [ContinuousMulEquiv.apply_symm_apply, he, ContinuousMulEquiv.apply_symm_apply]

end LeviChart

variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}

set_option maxHeartbeats 1200000 in
private theorem arch_change [LocallyCompactSpace (rationalPoints G)] (L : ArchLevi α β)
    (P : LeviChart (rationalTwist α) (rationalTwist β)) (hP : ArchRealizes L P)
    (y : rationalPoints M) :
    P.modulus y = L.modulus y ∧
    (Function.Injective (LinearMap.id - Lie.targetMapLinear (L.action y).hom F :
      Module.End F (Additive (lieKernel L.U F))) → P.Jacobian y (L.jac y)) := by
  have : IsAffine L.U.X.left := isAffine_of_isAffineHom L.U.X.hom
  obtain ⟨d, e, E, -, hneg, ha, hW⟩ :=
    Unipotent.exists_expCoordinates (U := L.U) L.unipotent.1.isUnipotent
  obtain ⟨N, W, htop, hbot, hanti, hs, hm⟩ := hW (L.action y)
  let ρ := L.radicalEquiv (H := P.U) hP.2.2.1
  let E' := E.trans ρ.toHomeomorph
  let A := Lie.targetMapLinear (L.action y).hom F
  let B := Lie.targetMapLinear (L.action y).inv F
  let A' := e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap
  let B' := e.toLinearMap ∘ₗ B ∘ₗ e.symm.toLinearMap
  have hρ (x : rationalPoints L.U) :
      P.adU y (ρ x) = ρ (rationalPoints.map (L.action y).hom x) := by
    apply Subtype.ext
    rw [LeviChart.adU_apply, hP.2.1]
    exact L.ad_rad y x
  have hρ' (x : rationalPoints L.U) :
      (P.adU y).symm (ρ x) = ρ (rationalPoints.map (L.action y).inv x) := by
    apply (P.adU y).injective
    rw [ContinuousMulEquiv.apply_symm_apply, hρ]
    exact congrArg ρ ((rationalPoints.mapEquiv (L.action y)).apply_symm_apply x).symm
  let du : Measure P.U := Measure.haar
  have hmap := ArchFiltered.map_action_and_commutator du W N htop hbot hanti E'
    (by
      intro k a b s t h₁ h₂
      change E.symm (ρ.symm (ρ (E (a + s)) * ρ (E (b + t)))) -
        E.symm (ρ.symm (ρ (E a) * ρ (E b))) - (s + t) ∈ W (k + 1)
      simp only [← map_mul ρ, ContinuousMulEquiv.symm_apply_apply]
      exact hm k a b s t h₁ h₂)
    (fun x => by change ρ (E (-x)) = (ρ (E x))⁻¹; rw [hneg, map_inv])
    (P.adU y) A' B'
    (fun x => (hρ (E x)).trans (congrArg ρ (ha (L.action y).hom x)))
    (fun x => (hρ' (E x)).trans (congrArg ρ (ha (L.action y).inv x)))
    (fun i => congrArg SetLike.coe (hs i))
  obtain ⟨hm', hc⟩ := hmap
  constructor
  · have hdet : A'.det = A.det := LinearMap.det_conj A e
    rw [hdet] at hm'
    apply ParabolicChart.scale_unique du
    refine Eq.trans ?_ hm'
    have hp := (mulEquivHaarChar_pos (P.adU y)).ne'
    unfold LeviChart.modulus
    rw [← ENNReal.coe_inv hp, ← ENNReal.smul_def]
    exact congrArg (fun ν : Measure P.U => (mulEquivHaarChar (P.adU y))⁻¹ • ν)
      (mulEquivHaarChar_smul_map du (P.adU y)).symm |>.trans (inv_smul_smul₀ hp _)
  · intro hi
    have hfix (x) (hx : A' x = x) : x = 0 := by
      have he : A (e.symm x) = e.symm x := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        exact hx
      have hz : e.symm x = 0 := by
        apply hi
        rw [map_zero, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        exact he.symm
      apply e.symm.injective
      rwa [map_zero]
    have hdet : LinearMap.det (LinearMap.id - B') = LinearMap.det (LinearMap.id - B) := by
      rw [← LinearMap.det_conj (LinearMap.id - B) e]
      congr 1
      ext x
      simp [B']
    obtain ⟨hp, hdu⟩ := hc hfix
    rw [hdet] at hp hdu
    exact P.jacobian_of_map y (L.jac y) hp du hdu

/-- Twisted Levi charts exist and have the prescribed factors for every realization. -/
theorem archFactors : ArchFactorsStatement.{u} := by
  intro F _ G M _ _ _ _ _ _ α β hG _ _ _ L
  let : LocallyCompactSpace (rationalPoints G) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPoint_locallyCompactSpace F G
  refine ⟨L.exists_chart, fun P hP => ⟨fun y => (arch_change L P hP y).1, ?_⟩⟩
  intro p q he
  obtain ⟨hi, h⟩ := L.discriminant hG p q he
  exact ⟨(arch_change L P hP p.val).2 hi, h⟩

end Langlands.TraceFormula.Local.ConstantTerm
