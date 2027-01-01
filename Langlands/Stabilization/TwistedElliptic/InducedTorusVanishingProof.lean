import Langlands.Stabilization.TwistedElliptic.InducedTorusVanishing
import Langlands.Stabilization.TwistedElliptic.AmbientClassFiniteProof
import Langlands.Stabilization.TwistedElliptic.ShaOneHasseEmbeddingProof
import Langlands.GroupScheme.Rational.SimplyConnectedBorelTorusCocycles
import Langlands.Geometry.Building.Kottwitz.CentralTorusInertiaInjectivityProof

/-! # Primitives of continuous one-cocycles for induced tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Adelic.ClassBounds Endoscopy.LocalDuality

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

namespace InducedVanishing

variable {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsInducedTorus T)

include hT

open GroupScheme.GaloisCocycle in
private theorem geometric (c : Gal F → Geom T.toGrp) (hc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) : ∃ x, ∀ σ, c σ = x * (σ • x)⁻¹ := by
  have := SplittingAssembly.isAffine_of_isTorus _ hT.isTorus
  obtain ⟨L, hL⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F _ hc
  have h1 : c 1 = 1 := by simpa using (hm 1 1).symm
  have he : ∀ σ ∈ L.1.fixingSubgroup, c σ = 1 := fun σ hσ => by
    simpa only [one_mul, h1] using hL 1 σ hσ
  let b := GaloisCocycleFiniteRecovery.value T.toGrp c hm L.1 he
  let ξ := ofValues b (GaloisCocycleFiniteRecovery.value_mul T.toGrp c hm L.1 he)
  let η := ξ.refine (coverMap F L.1 (AlgebraicClosure F))
  have : Surjective (cover F (AlgebraicClosure F)).hom := (fieldExtension_fpqc F _).1
  have : Flat (cover F (AlgebraicClosure F)).hom := (fieldExtension_fpqc F _).2.1
  obtain ⟨x, hx⟩ := η.isTrivial_of_isInducedTorus hT
  refine ⟨x, fun σ => ?_⟩
  have hσ : value η σ = c σ := by
    unfold η ξ
    rw [value_refine, value_ofValues]
    exact GaloisCocycleFiniteRecovery.extend_value T.toGrp c hm L.1 he σ
  rw [← hσ]
  exact (hx (𝟙 _) (arrow F (AlgebraicClosure F) σ)).trans (value_coboundary x σ)

private theorem torsion_subsingleton : Subsingleton (TorsionCoinvariants (latticeAction T)) := by
  obtain ⟨I, b, hb⟩ := Geometry.Building.Kottwitz.IsInducedTorus.exists_permuted_cocharacter_basis_of_isSepClosure
    F (AlgebraicClosure F) T hT
  have hz (x : TorsionCoinvariants (latticeAction T)) : x.val = 0 := by
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp x.property
    change (n.val : ℤ) • x.val = 0 at hn
    apply CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted (latticeAction T) b hb
      (Int.natAbs_ne_zero.mpr (nonZeroDivisors.ne_zero n.property))
    rw [← natCast_zsmul, Int.natCast_natAbs]
    rcases le_total 0 n.val with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_smul, hn, neg_zero]
  exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩

private theorem classes (c : Gal F → Classes T) (hc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ * τ) = c σ * classAction T σ (c τ)) :
    ∃ x, ∀ σ, c σ = x * (classAction T σ x)⁻¹ := by
  classical
  have := SplittingAssembly.isAffine_of_isTorus _ hT.isTorus
  have := locallyOfFiniteType_of_isTorus hT.isTorus
  obtain ⟨A, hA⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F _ hc
  obtain ⟨E, hE, hr⟩ := exists_levelClass_finset T A hc.range_finite.toFinset
  obtain ⟨L, ⟨M, ⟨hfin, hcard⟩, _⟩, hL⟩ := ((models T hT.isTorus).and (eventually_ge_atTop E)).exists
  rw [Nat.card_eq_one_iff_unique.mpr ⟨torsion_subsingleton T hT, ⟨0⟩⟩] at hcard
  have : Subsingleton (groupCohomology.H1 M.V) :=
    (Nat.card_eq_one_iff_unique.mp (le_antisymm hcard Nat.card_pos)).1
  choose s hs using res_surjective L
  have hv (g : L ≃ₐ[F] L) : Additive.ofMul (c (s g)) ∈ M.Φ.range := by
    obtain ⟨p, hp⟩ := hr _ (hc.range_finite.mem_toFinset.mpr ⟨s g, rfl⟩)
    rw [← hp, ← levelClass_inclusion T (E := E.1) (E' := L.1) hL p]
    exact M.cover _
  choose w hw using hv
  have hw' (σ : Gal F) : M.Φ (w (res L σ)) = Additive.ofMul (c σ) := by
    refine (hw _).trans (congrArg Additive.ofMul ?_)
    exact eq_of_restrictNormalHom_eq A.1 L.1 (le_trans hE hL) hA (hs _)
  have hwc : w ∈ groupCohomology.cocycles₁ M.V := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro g h
    obtain ⟨σ, rfl⟩ := res_surjective L g
    obtain ⟨τ, rfl⟩ := res_surjective L h
    apply M.inj
    rw [← map_mul, hw', map_add, M.act, hw', hw', toMul_ofMul, ← ofMul_mul, hm, mul_comm]
  obtain ⟨v, hv'⟩ := (groupCohomology.H1π_eq_iff 0 ⟨w, hwc⟩).mp (Subsingleton.elim _ _)
  refine ⟨(M.Φ v).toMul, fun σ => ?_⟩
  have h : M.V.ρ (res L σ) v - v = 0 - w (res L σ) := congrFun hv' (res L σ)
  have h' := congrArg M.Φ h
  rw [map_sub, M.act, map_sub, map_zero, hw', zero_sub] at h'
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_toMul, ofMul_inv, ← sub_eq_add_neg, ← neg_sub, h', neg_neg]

end InducedVanishing

theorem inducedTorusVanishing : InducedTorusVanishingStatement.{u} := by
  intro F _ _ T hT
  exact ⟨InducedVanishing.geometric T hT, InducedVanishing.classes T hT⟩

end Langlands.Stabilization.TwistedElliptic
