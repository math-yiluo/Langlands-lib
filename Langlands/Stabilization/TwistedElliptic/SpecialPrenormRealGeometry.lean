import Langlands.Stabilization.TwistedElliptic.SpecialPrenormUnitaryChart
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.RationalQuasiSemisimple
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Absolute.GeometricBorelDescent

/-! # Geometric tests for the descended real forms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy.SimultaneousTransfer Centralizer
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℝ
local notation "S" => Spec (CommRingCat.of K)
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure ℝ)

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))}

/-- An equivariant automorphism of the geometric model descends to an
actual automorphism of the real group. -/
theorem descend_twist (hG : IsConnectedReductive G) (f : overClosure G ≅ overClosure G)
    (hf : ∀ (σ : Gal ℝ) (x : rationalPoints (overClosure G)),
      rationalConjugate ℝ K G σ (rationalPoints.mapEquiv f x) =
        rationalPoints.mapEquiv f (rationalConjugate ℝ K G σ x)) :
    ∃ θ : G ≅ G, f = (bc).mapIso θ := by
  have := hG.isAffineHom
  have h := connectedReductiveFieldExtensionStatement ℝ K G hG
  have he (σ : Gal ℝ) : descentConjugate (algebraBaseMap ℝ K) (galoisBaseMap ℝ K σ)
      (galoisBaseMap_over ℝ K σ) f.hom = f.hom := by
    have h' := PinnedTwist.inner_on_schemes (H := G) h σ f 1 (by
      intro x
      rw [one_mul, inv_one, mul_one]
      exact hf σ x)
    rwa [innerIso_one_hom, Category.comp_id] at h'
  have hc (σ : Gal ℝ) := (descentConjugate_eq_iff _ _ _ f.hom).mp (he σ)
  exact ⟨Descent.GaloisHom.iso f.hom hc,
    Iso.ext (Descent.GaloisHom.baseChange_iso_hom f.hom hc).symm⟩

/-- Invariance of geometric points of a Borel suffices for quasi-splitness. -/
theorem quasiSplit_of_points (hG : IsConnectedReductive G) {B : GroupScheme S}
    {b : B ⟶ overClosure G} (hb : IsBorelSubgroup b)
    (h : ∀ (σ : Gal ℝ) (x : rationalPoints (overClosure G)),
      x ∈ (SubgroupFunctor.range b).carrier (Over.mk (𝟙 _)) →
      rationalConjugate ℝ K G σ x ∈ (SubgroupFunctor.range b).carrier (Over.mk (𝟙 _))) :
    IsQuasiSplit G := by
  have := hG.isAffineHom
  have := hb.smooth
  have : IsReduced B.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ B.X.hom
  apply isQuasiSplit_of_borel_overlap_range_eq hG hb
  exact Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hb.isClosedSubgroup
    (Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points hb.isClosedSubgroup h)

/-- Transport a preserved Borel pair from a geometric matrix model. -/
theorem quasiSemisimple_one (θ : G ≅ G) {V B : GroupScheme S} {T : CommGroupScheme S}
    (e : overClosure G ≅ V) (φ : V ≅ V) (he : (bc).mapIso θ ≪≫ e = e ≪≫ φ)
    (b : B ⟶ V) (t : T.toGrp ⟶ V) (hp : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ φ.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ φ.hom) = SubgroupFunctor.range t) :
    IsQuasiSemisimple θ 1 := by
  have hθ : (adjointAt θ 1).hom = θ.hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  have hi : e.inv ≫ (bc).map (adjointAt θ 1).hom = φ.hom ≫ e.inv := by
    rw [hθ]
    have h : (bc).map θ.hom ≫ e.hom = e.hom ≫ φ.hom := congrArg Iso.hom he
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨hB, hT, i, hi'⟩ := hp
  refine ⟨B, T, b ≫ e.inv, t ≫ e.inv, ⟨hB.comp_iso e.symm, hT.comp_iso e.symm,
    i, by rw [← Category.assoc, hi']⟩, ?_, ?_⟩
  · rw [Category.assoc, hi, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ hb
  · rw [Category.assoc, hi, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ ht

/-- Under the orthogonal inverse-transpose action the full centralizer at
the identity is exactly the determinant-one isometry subgroup in the chart. -/
theorem full_one (hG : IsConnectedReductive G) (θ : G ≅ G)
    (ρ : Geom G →* Matrix (Fin 4) (Fin 4) K) (hinj : Function.Injective ρ)
    (hθ : ∀ t, ρ (geomAut θ t) * P * (ρ t)ᵀ = P)
    (t : Geom G) : t ∈ geomFull hG θ 1 ↔ ρ t * P * (ρ t)ᵀ = P := by
  have h1 : geometricPoint (1 : rationalPoints G) = 1 := by simp only [geometricPoint, map_one]
  rw [StableIndexCount.mem_geomFull_iff, endpoint, h1, mul_one,
    ← InnerFormTransport.geomAut_apply, inv_mul_eq_one]
  refine ⟨fun h => by simpa only [← h] using hθ t, fun h => hinj ?_⟩
  have hP : P * P = 1 := by
    rw [P, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    fin_cases j <;> simp
  have hi : (ρ t)ᵀ * (ρ t⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
  have he := congrArg (fun W : Matrix (Fin 4) (Fin 4) K => W * (ρ t⁻¹)ᵀ)
    (h.trans (hθ t).symm)
  simp only [mul_assoc, hi, mul_one] at he
  simpa only [mul_assoc, hP, mul_one] using congrArg (fun W => W * P) he

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
