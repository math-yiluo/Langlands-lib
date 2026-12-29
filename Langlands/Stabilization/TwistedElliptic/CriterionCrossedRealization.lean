import Langlands.Stabilization.TwistedElliptic.CriterionFiniteRealization
import Langlands.GaloisCohomology.Local.FiniteLevelCoboundary

/-! # Rational realization of locally constant crossed cocycles -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme Global
open Elliptic (levelMap)

set_option backward.isDefEq.respectTransparency false

section Factor

variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    {G : GroupScheme (Spec (CommRingCat.of k))}

private abbrev levelRange (G : GroupScheme (Spec (CommRingCat.of k))) (L : IntermediateField k K)
    (A : Type u) [CommRing A] [Algebra k A] : Subgroup (Lie.AffinePoints G (K ⊗[k] A)) :=
  (Lie.affineMap (A := L ⊗[k] A) (B := K ⊗[k] A) G (levelMap L)).range

private theorem level_range_mono {L E : IntermediateField k K} (h : L ≤ E) :
    levelRange G L A ≤ levelRange G E A := by
  rintro _ ⟨x, rfl⟩
  let r := Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id k A)
  have he : (levelMap E).comp r = levelMap L := by
    ext <;> simp [r, levelMap]
  exact ⟨Lie.affineMap (B := E ⊗[k] A) G r x, by rw [← Lie.affineMap_comp, he]⟩

variable [IsGalois k K] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private theorem common_level (s : Set (Lie.AffinePoints G (K ⊗[k] A))) (hs : s.Finite) :
    ∃ D : FiniteGaloisIntermediateField k K, ∀ x ∈ s,
      x ∈ levelRange G D.1 A := by
  classical
  have hx (x : s) : ∃ D : FiniteGaloisIntermediateField k K,
      x.val ∈ levelRange G D.1 A := by
    obtain ⟨E, _, _, y, hy⟩ := Elliptic.exists_levelMap_eq G x.val
    exact ⟨⟨E⟩, y, hy⟩
  choose D hD using hx
  let : Finite s := hs
  obtain ⟨E, hE⟩ := (Set.finite_range D).bddAbove
  refine ⟨E, fun x hx => ?_⟩
  have h : (D ⟨x, hx⟩).1 ≤ E.1 := hE (Set.mem_range_self _)
  exact level_range_mono h (hD ⟨x, hx⟩)

/-- A single finite Galois field suffices for both the argument and the
coefficients of a locally constant tensor-valued cochain. -/
theorem factor_cochain (m : (K ≃ₐ[k] K) → Lie.AffinePoints G (K ⊗[k] A))
    (hm : IsLocallyConstant m) :
    ∃ (E : FiniteGaloisIntermediateField k K)
      (n : (E ≃ₐ[k] E) → Lie.AffinePoints G (E ⊗[k] A)),
      ∀ σ : K ≃ₐ[k] K, Lie.affineMap G (levelMap E.1) (n (σ.restrictNormal E)) = m σ := by
  obtain ⟨D, hD⟩ := common_level (Set.range m) hm.range_finite
  obtain ⟨L, hL⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant k K hm
  let E := D ⊔ L
  have hDE : D.1 ≤ E.1 := (FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_left
  have hLE : L.1 ≤ E.1 := (FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_right
  have hn (s : E ≃ₐ[k] E) :
      ∃ y : Lie.AffinePoints G (E ⊗[k] A), Lie.affineMap G (levelMap E.1) y = m (s.liftNormal K) :=
    level_range_mono hDE (hD _ (Set.mem_range_self _))
  choose n hn using hn
  refine ⟨E, n, fun σ => ?_⟩
  rw [hn]
  have h := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup k K (E := E.1)
    (σ := σ) (σ' := (σ.restrictNormal E).liftNormal K)
    ((σ.restrictNormal E).restrict_liftNormal K).symm
  simpa using hL σ _ (IntermediateField.fixingSubgroup_le hLE h)

omit [LocallyOfFiniteType G.X.hom] in
theorem crossed_of_inflation (m : (K ≃ₐ[k] K) → Lie.AffinePoints G (K ⊗[k] A))
    (hm : ∀ σ τ, m (σ * τ) = m σ * TensorGaloisPoint.conjugate k K A G σ (m τ))
    (E : IntermediateField k K) [Normal k E]
    (n : (E ≃ₐ[k] E) → Lie.AffinePoints G (E ⊗[k] A))
    (hn : ∀ σ : K ≃ₐ[k] K, Lie.affineMap G (levelMap E) (n (σ.restrictNormal E)) = m σ) :
    ∀ σ τ, n (σ * τ) = n σ * TensorGaloisPoint.conjugate k E A G σ (n τ) := by
  intro s t
  obtain ⟨σ, rfl⟩ : ∃ σ : K ≃ₐ[k] K, σ.restrictNormal E = s :=
    ⟨s.liftNormal K, s.restrict_liftNormal K⟩
  obtain ⟨τ, rfl⟩ : ∃ τ : K ≃ₐ[k] K, τ.restrictNormal E = t :=
    ⟨t.liftNormal K, t.restrict_liftNormal K⟩
  have he : (σ * τ).restrictNormal E = σ.restrictNormal E * τ.restrictNormal E :=
    map_mul (AlgEquiv.restrictNormalHom E) σ τ
  apply CocharacterDatum.affineMap_injective (levelMap (A := A) E) (Elliptic.levelMap_injective E)
  rw [← he, map_mul, Elliptic.affineMap_levelMap_conjugate, hn, hn, hn, hm]

end Factor

/-- Degree-one realization over the geometric adeles for simply connected
semisimple groups over number fields. -/
def CrossedRealizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsSimplyConnected G → ∀ m : Gal F → WidePoints G, IsLocallyConstant m →
    (∀ σ τ, m (σ * τ) = m σ * action G σ (m τ)) →
    ∃ v : WidePoints G, ∀ σ, v * m σ * (action G σ v)⁻¹ ∈ (diagonal G).range

theorem crossedRealization : CrossedRealizationStatement.{u} := by
  intro F _ _ G hG m hm hc
  have h := hG.isSemisimple.isConnectedReductive
  have : Smooth G.X.hom := h.smooth
  have : IsAffineHom G.X.hom := h.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, n, hn⟩ := factor_cochain (G := G) (A := Adeles F) m hm
  obtain ⟨v, hv⟩ := finite_diagonal hG E.1 n
    (crossed_of_inflation (G := G) (A := Adeles F) m hc E.1 n hn)
  exact ⟨v, fun σ => by rw [← hn σ]; exact hv σ⟩

end Langlands.Stabilization.TwistedElliptic.Adelic
