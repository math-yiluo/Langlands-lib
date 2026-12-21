import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.LeviSplitCharacterStatement
import Langlands.GroupScheme.Rational.RelativeReflectionProperties
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Ambient characters on the positive split component of a Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.RestrictionSplitCentre
  Langlands.Global.PositiveRealTorus Langlands.Global.AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The positive subgroup is divisible by every positive integer. -/
private theorem exists_positive_root (hT : IsSplitTorus T.toGrp) (x : intrinsicSubgroup F T)
    (n : ℕ) (hn : n ≠ 0) : ∃ y : intrinsicSubgroup F T, y ^ n = x := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let := Fintype.ofFinite I
  let E := positiveLogEquiv F T I e
  refine ⟨E.symm (Multiplicative.ofAdd ((n : ℝ)⁻¹ • (E x).toAdd)), E.injective ?_⟩
  rw [map_pow, E.apply_symm_apply, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  rfl

variable (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] [Fintype (relativeWeylGroup i)]

/-- Each Weyl translate gives the same character value by ambient conjugation. -/
private theorem character_norm (χ : AdelicGroupPoints F G →* Circle)
    (x : AdelicGroupPoints F T.toGrp) :
    χ (map F T.toGrp G (CommGroupScheme.groupHom (relativeWeylTorusNorm i) ≫ i) x) =
      χ (map F T.toGrp G i x) ^ Fintype.card (relativeWeylGroup i) := by
  let ρ := χ.comp (map F T.toGrp G i).toMonoidHom
  have h (w : relativeWeylGroup i) :
      ρ (x ≫ (CommGroupScheme.groupHom (relativeWeylTorusAction i w).asIso.hom).hom.hom) =
        ρ x := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    rw [relativeWeylTorusAction_mk]
    change χ ((x ≫ (CommGroupScheme.groupHom (normalizingAut i n).hom).hom.hom) ≫ i.hom.hom) =
      χ (x ≫ i.hom.hom)
    rw [comp_normalizingAut_hom]
    simp
  rw [map_comp_apply_of_hom]
  change ρ (x ≫ (CommGroupScheme.groupHom (relativeWeylTorusNorm i)).hom.hom) = ρ x ^ _
  rw [relativeWeylTorusNorm, comp_groupHom_sum, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ]

variable [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The norm of a positive point maps into the positive split centre of `G`. -/
private theorem norm_mem_canonical (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hT : IsSplitTorus T.toGrp) (x : intrinsicSubgroup F T) :
    map F T.toGrp G (CommGroupScheme.groupHom (relativeWeylTorusNorm i) ≫ i) x.val ∈
      canonicalSubgroup F G := by
  let := hG.smooth
  let := hG.connectedSpace
  have hroot := relativeRootSystem F G hG T i hi
  have hc := relativeWeylTorusNorm_isCentral i hT fun _ hα =>
    hroot.exists_isRelativeReflection hα
  obtain ⟨f, hf⟩ := (isSplitComponent_canonicalComponent F G).exists_factor hT hc
  rw [canonicalSubgroup_eq_imageSubgroup, ← hf, map_comp_apply_of_hom]
  exact ⟨map F T.toGrp (canonicalTorus F G).toGrp f x.val,
    map_intrinsicSubgroup_le F T (canonicalTorus F G) (Additive.ofMul f) ⟨x.val, x.property, rfl⟩,
    rfl⟩

/-- Agreement on the split centre propagates to the positive points of the maximal split torus. -/
private theorem agree_on_torus (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hT : IsSplitTorus T.toGrp) (χ ψ : AdelicGroupPoints F G →* Circle)
    (h : ∀ z ∈ canonicalSubgroup F G, χ z = ψ z) (x : intrinsicSubgroup F T) :
    χ (positivePointMap F G T i x) = ψ (positivePointMap F G T i x) := by
  obtain ⟨y, hy⟩ := exists_positive_root hT x (Fintype.card (relativeWeylGroup i))
    Fintype.card_ne_zero
  have he := h _ (norm_mem_canonical i hG hi hT y)
  rw [character_norm, character_norm] at he
  rw [← hy, map_pow, map_pow, map_pow]
  exact he

/-- Two characters of the ambient adelic group agreeing on its positive split centre agree
on the positive split component of every presented rational Levi. -/
theorem leviSplitCharacter : LeviSplitCharacterStatement := by
  intro F _ _ G P M _ _ _ _ _ A p l a r _ _ hG _ hT χ ψ h b hb
  rw [← imageSubgroup_eq_canonicalSubgroup r.isCompatible.splitComponent] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  let t : intrinsicSubgroup F r.data.T :=
    ⟨map F A.toGrp r.data.T.toGrp (CommGroupScheme.groupHom r.data.f) x,
      map_intrinsicSubgroup_le F A r.data.T r.data.f ⟨x, hx, rfl⟩⟩
  have ht : positivePointMap F G r.data.T r.data.i t =
      map F M G (l ≫ p) (map F A.toGrp M a x) := by
    change map F r.data.T.toGrp G r.data.i
      (map F A.toGrp r.data.T.toGrp (CommGroupScheme.groupHom r.data.f) x) = _
    rw [← map_comp_apply_of_hom, r.isCompatible.factor_comp, map_comp_apply_of_hom]
  have he := agree_on_torus r.data.i hG r.isCompatible.maximalSplit hT χ ψ h t
  rw [ht] at he
  exact he

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
