import Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof
import Langlands.Stabilization.TwistedElliptic.SpecialObstruction
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Character separation modulo the adelic image

The separation property `TorusResolution.Separation` of V.3.1 reduces to
finiteness of the defect group: every subgroup containing the adelic image is
open in the coinduced group topology, so characters of the defect group are
continuous characters in `K₀`, and characters of any abelian group separate
points.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- In the finest group topology making `f` continuous, every subgroup that
contains the image of `f` is open. -/
theorem isOpen_subgroup_of_range_le {α β : Type*} [TopologicalSpace α] [Group α] [CommGroup β]
    (f : α →* β) {H : Subgroup β} (hH : f.range ≤ H) :
    IsOpen[(GroupTopology.coinduced f).toTopologicalSpace] (H : Set β) := by
  let tq : TopologicalSpace (β ⧸ H) := ⊥
  have : DiscreteTopology (β ⧸ H) := ⟨rfl⟩
  let τ : GroupTopology β :=
    { toTopologicalSpace := TopologicalSpace.induced (QuotientGroup.mk' H) tq
      toIsTopologicalGroup := isTopologicalGroup_induced (QuotientGroup.mk' H) }
  have hc : Continuous[_, τ.toTopologicalSpace] f := by
    refine continuous_induced_rng.mpr ?_
    have hf : (QuotientGroup.mk' H ∘ f) = fun _ => 1 := by
      funext x
      exact (QuotientGroup.eq_one_iff _).mpr (hH ⟨x, rfl⟩)
    rw [hf]
    exact continuous_const
  have hle : GroupTopology.coinduced f ≤ τ :=
    sInf_le (continuous_iff_coinduced_le.mp hc)
  have hopen : IsOpen[τ.toTopologicalSpace] (H : Set β) :=
    ⟨{1}, isOpen_discrete _, by ext x; simp [QuotientGroup.eq_one_iff]⟩
  exact TopologicalSpace.le_def.mp hle _ hopen

/-- A homomorphism that is trivial on an open subgroup is continuous. -/
theorem continuous_of_isOpen_le_ker {β γ : Type*} [Group β] [TopologicalSpace β]
    [IsTopologicalGroup β] [Monoid γ] [TopologicalSpace γ] [ContinuousMul γ]
    {H : Subgroup β} (hH : IsOpen (H : Set β)) (χ : β →* γ) (hχ : H ≤ χ.ker) :
    Continuous χ := by
  refine continuous_of_continuousAt_one χ ?_
  have h1 : ∀ᶠ y in nhds (1 : β), χ y = χ 1 := by
    filter_upwards [hH.mem_nhds H.one_mem] with y hy
    rw [map_one]
    exact hχ hy
  exact tendsto_nhds_of_eventually_eq h1

open private PadicAdditiveCharacter.ratCircleToRealCircle
  PadicAdditiveCharacter.ratCircleToRealCircle_injective
  from Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof

/-- The rational circle embeds in the real circle. -/
def ratCircleToRealCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  PadicAdditiveCharacter.ratCircleToRealCircle

theorem ratCircleToRealCircle_injective : Function.Injective ratCircleToRealCircle :=
  PadicAdditiveCharacter.ratCircleToRealCircle_injective

/-- Characters with values in the circle separate the points of an abelian group. -/
theorem exists_hom_circle_ne_one {Q : Type*} [CommGroup Q] {x : Q} (hx : x ≠ 1) :
    ∃ χ : Q →* Circle, χ x ≠ 1 := by
  have hx' : Additive.ofMul x ≠ 0 := hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx'
  refine ⟨{ toFun := fun y => AddCircle.toCircle (ratCircleToRealCircle (c (Additive.ofMul y)))
            map_one' := by simp
            map_mul' := fun y z => by
              rw [ofMul_mul, map_add, map_add, AddCircle.toCircle_add] }, ?_⟩
  intro h
  apply hc
  apply ratCircleToRealCircle_injective
  apply AddCircle.injective_toCircle one_ne_zero
  rw [map_zero, AddCircle.toCircle_zero]
  exact h

/-- The circle elements of order dividing `n`, for `n > 0`, form a finite set. -/
theorem finite_circle_pow_eq_one {n : ℕ} (hn : 0 < n) :
    {z : Circle | z ^ n = 1}.Finite := by
  refine ((Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.preimage
    (Circle.coe_injective.injOn)).subset ?_
  intro z hz
  simp only [Set.mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset hn]
  have h := congrArg (fun w : Circle => (w : ℂ)) (hz : z ^ n = 1)
  exact (Circle.coe_pow z n).symm.trans h

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q}

namespace TorusResolution

variable (R : TorusResolution M.i)

/-- The full adelic image is open in relative class cohomology. -/
theorem isOpen_projection_range :
    IsOpen (R.tori.projection.onH0.range : Set R.ClassH0) :=
  isOpen_subgroup_of_range_le R.tori.classEdge (by
    rintro _ ⟨x, rfl⟩
    exact ⟨R.tori.adelicEdge x, rfl⟩)

/-- A character of the defect group, as an element of `K₀`. -/
def ofDefect (χ : R.DefectGroup →* Circle) : R.K₀ :=
  ⟨{ toMonoidHom := χ.comp (QuotientGroup.mk' _)
     continuous_toFun := continuous_of_isOpen_le_ker R.isOpen_projection_range _ (by
        intro z hz
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff z).mpr hz, map_one]) },
    fun z => by
      change χ (QuotientGroup.mk' _ _) = 1
      rw [QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff _).mpr (MonoidHom.mem_range.mpr ⟨z, rfl⟩), map_one]⟩

theorem ofDefect_apply (χ : R.DefectGroup →* Circle) (z : R.ClassH0) :
    (R.ofDefect χ).val z = χ (QuotientGroup.mk' _ z) := rfl

/-- The characters in `K₀` detect the adelic image. -/
theorem mem_range_of_forall_K₀ (z : R.ClassH0) (h : ∀ χ : R.K₀, χ.val z = 1) :
    z ∈ R.tori.projection.onH0.range := by
  by_contra hz
  have hq : (QuotientGroup.mk' R.tori.projection.onH0.range z : R.DefectGroup) ≠ 1 := by
    rwa [Ne, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  obtain ⟨χ, hχ⟩ := exists_hom_circle_ne_one hq
  exact hχ (h (R.ofDefect χ))

/-- An element of `K₀` as a homomorphism on the defect group. -/
def toDefect (χ : R.K₀) : R.DefectGroup →* Circle :=
  QuotientGroup.lift _ χ.val.toMonoidHom (by
    rintro _ ⟨z, rfl⟩
    exact χ.property z)

theorem toDefect_mk (χ : R.K₀) (z : R.ClassH0) :
    R.toDefect χ (QuotientGroup.mk' _ z) = χ.val z := rfl

theorem toDefect_injective : Function.Injective R.toDefect := by
  intro χ ψ h
  apply Subtype.ext
  refine ContinuousMonoidHom.ext fun z => ?_
  have h1 := R.toDefect_mk χ z
  have h2 := R.toDefect_mk ψ z
  rw [h] at h1
  exact h1.symm.trans h2

/-- Finiteness of the defect group gives finiteness of `K₀`. -/
theorem finite_K₀ [Finite R.DefectGroup] : Finite R.K₀ := by
  set n := Nat.card R.DefectGroup
  have hn : 0 < n := Nat.card_pos
  have : Finite {z : Circle | z ^ n = 1} := (finite_circle_pow_eq_one hn).to_subtype
  let Φ : R.K₀ → R.DefectGroup → {z : Circle | z ^ n = 1} := fun χ x =>
    ⟨R.toDefect χ x, by
      change R.toDefect χ x ^ n = 1
      rw [← map_pow, pow_card_eq_one', map_one]⟩
  refine Finite.of_injective Φ ?_
  intro χ ψ h
  apply R.toDefect_injective
  refine MonoidHom.ext fun x => ?_
  exact congrArg Subtype.val (congrFun h x)

/-- The separation property of V.3.1 is equivalent to finiteness of the
defect group. -/
theorem separation_iff_finite : R.Separation ↔ Finite R.DefectGroup :=
  ⟨fun h => h.1, fun _ => ⟨inferInstance, R.finite_K₀, R.mem_range_of_forall_K₀⟩⟩

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
