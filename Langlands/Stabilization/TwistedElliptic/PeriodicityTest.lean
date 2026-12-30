import Langlands.Stabilization.TwistedElliptic.RationalExpansion
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.Global.AdelicPositiveImageClosed

/-! # Finite-place invariance of tests under enlarged twisted conjugacy -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer AdelicGroupPoints

universe u

namespace Periodicity

/-- For an embedded group, twisted conjugation in the larger group close to the
identity gives a uniformly small left displacement on a compact set. -/
theorem uniform_displacement {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup B]
    (j : A →ₜ* B) (hj : IsInducing j) (φ : B →ₜ* B) {K W : Set A}
    (hK : IsCompact K) (hW : IsOpen W) (h1 : 1 ∈ W) :
    ∀ᶠ g in 𝓝 (1 : B), ∀ x ∈ K, ∀ y : A, j y = g⁻¹ * j x * φ g → y * x⁻¹ ∈ W := by
  obtain ⟨V, hV, hpre⟩ := hj.isOpen_iff.mp hW
  have hV1 : (1 : B) ∈ V := by
    rw [← hpre] at h1
    change j 1 ∈ V at h1
    rwa [map_one] at h1
  let Δ : B × A → B := fun p => p.1⁻¹ * j p.2 * φ p.1 * (j p.2)⁻¹
  have hΔ : Continuous Δ :=
    ((continuous_fst.inv.mul (j.continuous.comp continuous_snd)).mul
      (φ.continuous.comp continuous_fst)).mul (j.continuous.comp continuous_snd).inv
  have hsub : ({1} : Set B) ×ˢ K ⊆ Δ ⁻¹' V := by
    rintro ⟨g, x⟩ ⟨hg, _⟩
    change g = 1 at hg
    simp [Δ, hg, hV1]
  obtain ⟨U, S, hU, -, hU1, hKS, hUS⟩ := generalized_tube_lemma isCompact_singleton
    hK (hV.preimage hΔ) hsub
  filter_upwards [hU.mem_nhds (hU1 (Set.mem_singleton 1))] with g hg
  intro x hx y hy
  rw [← hpre, Set.mem_preimage, map_mul, map_inv, hy]
  exact hUS (show (g, x) ∈ U ×ˢ S from ⟨hg, hKS hx⟩)

variable {F : Type u} [Field F] [NumberField F]
  {G B : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine B.X.left]
  {θ : G ≅ G}

/-- Positive central points have trivial finite projection. -/
theorem finite_centre (z : positiveTwistedCentre θ) : finite F G z.val = 1 := by
  have h : positiveCentre G ≤ (finite F G).ker := by
    refine iSup_le fun T => iSup_le fun i => iSup_le fun hi => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact RepresentationGrowth.finite_positivePointMap F T i hi.1.1 ⟨x, hx⟩
  exact h z.property.1

theorem commute_disjoint {x y : AdelicGroupPoints F B}
    (hx : finite F B x = 1) (hy : infinite F B y = 1) : Commute x y := by
  apply (split F B).injective
  simp only [split_apply, map_mul, hx, hy, Prod.mk_mul_mk, mul_one, one_mul]

/-- An equality of twisted conjugates by a finite point gives equal infinite parts. -/
theorem infinite_eq (j : G ⟶ B) (hj : IsClosedSubgroup j) (φ : B ≅ B)
    {g : AdelicGroupPoints F B} (hg : infinite F B g = 1)
    {x y : AdelicGroupPoints F G}
    (he : map F G B j y = g⁻¹ * map F G B j x * map F B B φ.hom g) :
    infinite F G y = infinite F G x := by
  have : Mono j.hom.hom := hj.mono_overHom
  have hi := congrArg (infinite F B) he
  rw [map_mul, map_mul, map_inv, infinite_map', infinite_map', infinite_map', hg,
    map_one, inv_one, one_mul, mul_one] at hi
  exact (cancel_mono j.hom.hom).mp hi

/-- Only the finite component of the translating element moves. A compact support
and a left level suffice to control the test on all twisted conjugate pairs. -/
theorem test_invariance (j : G ⟶ B) (hj : IsClosedSubgroup j) (φ : B ≅ B)
    {hG : IsConnectedReductive G} {f : Test G} (hf : IsTest hG f) :
    ∀ᶠ g in 𝓝 (1 : AdelicGroupPoints F B), infinite F B g = 1 →
      ∀ x y : AdelicGroupPoints F G,
        map F G B j y = g⁻¹ * map F G B j x * map F B B φ.hom g → f y = f x := by
  have : IsClosedImmersion j.hom.hom.left := hj
  obtain ⟨-, hc, L, ho, hl⟩ := hf
  have hsmall := uniform_displacement (map F G B j) (isClosedEmbedding_map F G B j).isInducing
    (map F B B φ.hom) (show IsCompact (tsupport f) from hc)
    (ho.preimage (finite F G).continuous) (by simp)
  have hsup : ∀ᶠ g in 𝓝 (1 : AdelicGroupPoints F B), infinite F B g = 1 →
      ∀ x y : AdelicGroupPoints F G,
        map F G B j y = g⁻¹ * map F G B j x * map F B B φ.hom g → f x ≠ 0 → f y = f x := by
    filter_upwards [hsmall] with g hg
    intro hinf x y he hx
    have hmem : finite F G (y * x⁻¹) ∈ L := hg x (subset_tsupport f hx) y he
    have hpart : ofFinite F G (finite F G (y * x⁻¹)) = y * x⁻¹ := by
      apply (split F G).injective
      rw [split_apply, split_apply, infinite_ofFinite, finite_ofFinite,
        map_mul (infinite F G), map_inv (infinite F G),
        infinite_eq j hj φ hinf he, mul_inv_cancel]
    simpa only [hpart, inv_mul_cancel_right] using hl _ hmem x
  have hinv : Filter.Tendsto (fun g : AdelicGroupPoints F B => g⁻¹) (𝓝 1) (𝓝 1) :=
    continuous_inv.tendsto' _ _ inv_one
  filter_upwards [hsup, hinv.eventually hsup] with g hg hg'
  intro hinf x y he
  by_cases hx : f x = 0
  · by_cases hy : f y = 0
    · exact hy.trans hx.symm
    exact (hg' (by rw [map_inv, hinf, inv_one]) y x (by rw [he, map_inv]; group) hy).symm
  exact hg hinf x y he hx

/-- The same finite neighbourhood preserves every average along the positive
fixed centre, including when the integral defining the average is zero by convention. -/
theorem fixedAverage_invariance (j : G ⟶ B) (φ : B ≅ B) {f : Test G}
    {g : AdelicGroupPoints F B} (hg : infinite F B g = 1)
    (hf : ∀ x y : AdelicGroupPoints F G,
      map F G B j y = g⁻¹ * map F G B j x * map F B B φ.hom g → f y = f x)
    (dz : Measure (positiveTwistedCentre θ)) {x y : AdelicGroupPoints F G}
    (he : map F G B j y = g⁻¹ * map F G B j x * map F B B φ.hom g) :
    fixedAverage dz f y = fixedAverage dz f x := by
  unfold fixedAverage
  apply integral_congr_ae
  filter_upwards with z
  have hz : finite F B (map F G B j z.val) = 1 := by
    rw [finite_map, finite_centre, map_one]
  have hc := commute_disjoint hz hg
  apply hf
  rw [map_mul, he, map_mul, ← mul_assoc, ← mul_assoc, hc.inv_right.eq]
  simp only [mul_assoc]

end Periodicity

end Langlands.Stabilization.TwistedElliptic
