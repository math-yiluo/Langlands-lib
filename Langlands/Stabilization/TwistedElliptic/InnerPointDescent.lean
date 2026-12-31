import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosedProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Smooth closed subgroup descent from invariance on geometric points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.GeometricTransport

open GroupScheme GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  {G J : GroupScheme (Spec (CommRingCat.of k))} {H : GroupScheme (Spec (CommRingCat.of E))}

local notation "b" => algebraBaseMap k E
local notation "U" => Over.mk (𝟙 (Spec (CommRingCat.of E)))

/-- Image of a group over the extension field in the ambient group of
coefficient points over the ground field. -/
def pointImage (i : H ⟶ (GroupScheme.baseChange b).obj G) : Subgroup (Lie.AffinePoints G E) :=
  ((SubgroupFunctor.range i).carrier U).comap (baseChangeCoeffEquiv k E G).symm.toMonoidHom

theorem mem_pointImage (i : H ⟶ (GroupScheme.baseChange b).obj G)
    (x : rationalPoints (baseChanged k E G)) :
    baseChangeCoeffEquiv k E G x ∈ pointImage i ↔ x ∈ (SubgroupFunctor.range i).carrier U := by
  change (baseChangeCoeffEquiv k E G).symm (baseChangeCoeffEquiv k E G x) ∈
    (SubgroupFunctor.range i).carrier U ↔ _
  rw [MulEquiv.symm_apply_apply]

theorem mem_pointImage_baseChange (j : J ⟶ G) (x : Lie.AffinePoints G E) :
    x ∈ pointImage ((GroupScheme.baseChange b).map j) ↔
      x ∈ (J.affinePointsTarget j (CommAlgCat.of k E)).range := by
  constructor
  · intro hx
    change (baseChangeCoeffEquiv k E G).symm x ∈
      (SubgroupFunctor.range ((GroupScheme.baseChange b).map j)).carrier U at hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
    refine ⟨baseChangeCoeffEquiv k E J y, ?_⟩
    rw [← baseChangeCoeffEquiv_map, rationalPoints.map_apply, hy,
      MulEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (baseChangeCoeffEquiv k E J).surjective y
    rw [← baseChangeCoeffEquiv_map, mem_pointImage]
    exact SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩

theorem mem_pointImage_of_recovery [IsAffine J.X.left] [IsAffine G.X.left]
    (i : H ⟶ (GroupScheme.baseChange b).obj G) (j : J ⟶ G) (hj : IsClosedSubgroup j)
    (e : (GroupScheme.baseChange b).obj J ≅ H) (he : (GroupScheme.baseChange b).map j = e.hom ≫ i)
    (x : Lie.AffinePoints G k) :
    x ∈ (J.affinePointsTarget j (CommAlgCat.of k k)).range ↔
      Lie.affineMap G (Algebra.ofId k E) x ∈ pointImage i := by
  have h : pointImage ((GroupScheme.baseChange b).map j) = pointImage i := by
    rw [pointImage, pointImage, he, SubgroupFunctor.range_iso_comp]
  have : IsClosedImmersion j.hom.hom.left := hj
  rw [← h, mem_pointImage_baseChange, mem_range_affinePointsTarget_iff,
    mem_range_affinePointsTarget_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  have ha : G.affinePointEvaluation (CommAlgCat.of k E)
      (Lie.affineMap G (Algebra.ofId k E) x) a =
      (Algebra.ofId k E) (G.affinePointEvaluation (CommAlgCat.of k k) x a) :=
    G.affinePointEvaluation_map (CommAlgCat.ofHom (Algebra.ofId k E)) x a
  rw [ha]
  exact (map_eq_zero_iff (Algebra.ofId k E) (Algebra.ofId k E).injective).symm

variable [IsAlgClosed E] {i : H ⟶ (GroupScheme.baseChange (algebraBaseMap k E)).obj G}

/-- Equality of the Galois translates on geometric points gives equality
of the smooth closed subgroup functors. -/
theorem range_galois_of_pointImage [Smooth H.X.hom] (hi : IsClosedSubgroup i)
    (hs : ∀ (σ : E ≃ₐ[k] E) (x : Lie.AffinePoints G E), x ∈ pointImage i →
      Lie.affineMap G σ.toAlgHom x ∈ pointImage i) (σ : E ≃ₐ[k] E) :
    SubgroupFunctor.range (radicalGaloisHom i σ) = SubgroupFunctor.range i := by
  have hc (τ : E ≃ₐ[k] E) (x : rationalPoints (baseChanged k E G))
      (hx : x ∈ (SubgroupFunctor.range i).carrier U) :
      rationalConjugate k E G τ x ∈ (SubgroupFunctor.range i).carrier U := by
    rw [← mem_pointImage, baseChangeCoeffEquiv_rationalConjugate]
    exact hs τ _ ((mem_pointImage i x).mpr hx)
  have he : (SubgroupFunctor.range (radicalGaloisHom i σ)).carrier U =
      (SubgroupFunctor.range i).carrier U := by
    rw [radicalGaloisHom, ← SubgroupFunctor.descentTransport_range]
    change (SubgroupFunctor.galoisTransport k E G σ (SubgroupFunctor.range i)).carrier U = _
    ext x
    obtain ⟨y, rfl⟩ := (rationalConjugate k E G σ).surjective x
    rw [rationalConjugate_mem_galoisTransport_iff]
    refine ⟨hc σ y, fun h => ?_⟩
    simpa only [← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one] using hc σ⁻¹ _ h
  let H' := (GroupScheme.baseChange (galoisBaseMap k E σ)).obj H
  have : Smooth H'.X.hom := inferInstanceAs (Smooth (pullback.snd H.X.hom (galoisBaseMap k E σ)))
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field E H.X.left H.X.hom
  have : IsReduced H'.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field E H'.X.left H'.X.hom
  have hi' : IsClosedSubgroup (radicalGaloisHom i σ) :=
    (hi.baseChange (galoisBaseMap k E σ)).comp_iso
      (descentBaseChangeIso b _ (galoisBaseMap_over k E σ) G)
  exact le_antisymm (SubgroupFunctor.range_le_of_algClosed_points hi he.le)
    (SubgroupFunctor.range_le_of_algClosed_points hi' he.ge)

/-- Effective descent, including the test for membership of ground-field
points by mapping them to the given geometric subgroup. -/
theorem exists_descent_of_pointImage [IsGalois k E] [IsAffineHom G.X.hom] [Smooth H.X.hom]
    (hi : IsClosedSubgroup i)
    (hs : ∀ (σ : E ≃ₐ[k] E) (x : Lie.AffinePoints G E), x ∈ pointImage i →
      Lie.affineMap G σ.toAlgHom x ∈ pointImage i) :
    ∃ (J : GroupScheme (Spec (CommRingCat.of k))) (j : J ⟶ G)
      (e : (GroupScheme.baseChange b).obj J ≅ H), IsAffine J.X.left ∧ Smooth J.X.hom ∧
      IsClosedSubgroup j ∧ (GroupScheme.baseChange b).map j = e.hom ≫ i ∧
      ∀ x : Lie.AffinePoints G k, x ∈ (J.affinePointsTarget j (CommAlgCat.of k k)).range ↔
        Lie.affineMap G (Algebra.ofId k E) x ∈ pointImage i := by
  obtain ⟨J, j, e, ha, hj, he⟩ := Descent.GaloisInvariantClosedSubgroup.exists_descent hi
    (range_galois_of_pointImage hi hs)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine J.X.left := ha
  refine ⟨J, j, e, ha, ?_, hj, he, mem_pointImage_of_recovery i j hj e he⟩
  let : IsIso e.hom.hom.hom.left :=
    (inferInstance : IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).hom)
  have h : Smooth ((GroupScheme.baseChange b).obj J).X.hom := by
    rw [← Over.w e.hom.hom.hom]
    infer_instance
  obtain ⟨h₁, h₂, h₃⟩ := fieldExtension_fpqc k E
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := J.X.hom) (g := b) ⟨⟨h₁, h₂⟩, h₃⟩ h

end Langlands.Stabilization.TwistedElliptic.GeometricTransport
