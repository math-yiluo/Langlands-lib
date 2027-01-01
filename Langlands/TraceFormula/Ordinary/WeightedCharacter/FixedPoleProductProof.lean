import Langlands.TraceFormula.Ordinary.WeightedCharacter.FixedPoleProduct

/-! # Detecting each pole coordinate by a unitary twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open scoped NNReal CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

namespace FixedPoleProduct

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (H G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

attribute [local instance] fixedPoleTopology

local notation "X" => unramifiedCharacters (fun a => Additive.toMul (rationalNormCharacters H a))
local notation "Y" => unitaryUnramifiedCharacters (fun a => Additive.toMul (rationalNormCharacters H a))
local notation "Z" => unramifiedCharacters (fun a => Additive.toMul (rationalNormCharacters G a))
local notation "U" => unitaryUnramifiedCharacters (fun a => Additive.toMul (rationalNormCharacters G a))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem prescribe (v : rationalDiscreteValuationImage G) (hv : v ≠ 1) (a : Circle) :
    ∃ ξ : rationalUnitaryImageCharacters G, ξ v = a := by
  obtain ⟨c,hc⟩ : ∃ c, v.val.toAdd c ≠ 0 := by
    by_contra! h
    apply hv
    exact Subtype.ext (Multiplicative.toAdd.injective (AddMonoidHom.ext h))
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  let l : Additive (rationalDiscreteValuationImage G) →+ ℝ :=
    { toFun := fun z => (z.toMul.val.toAdd c : ℝ) * (t / (v.val.toAdd c : ℝ))
      map_zero' := by
        change ((0 : ℤ) : ℝ) * _ = 0
        simp
      map_add' := by
        intro z w
        change ((z.toMul.val.toAdd c + w.toMul.val.toAdd c : ℤ) : ℝ) * _ = _
        rw [Int.cast_add, add_mul] }
  let ξ : rationalUnitaryImageCharacters G :=
    ⟨(Circle.expHom.comp l).toMultiplicative, continuous_of_discreteTopology⟩
  refine ⟨ξ, ?_⟩
  change Circle.exp ((v.val.toAdd c : ℝ) * (t / (v.val.toAdd c : ℝ))) = Circle.exp t
  rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hc)]

omit [LocallyOfFiniteType H.X.hom] in
private theorem restrict_coordinate (f : H ⟶ G) (x : Z) (r : RationalUnitaryBasisPole H) :
    unramifiedBasisCoordinates H r.basis (rationalUnramifiedCharacterRestrict f x) 0 =
      rationalImageUnramifiedDescend G x (rationalValuationImageMap f (r.basis 0).toMul) := by
  obtain ⟨g,hg⟩ := rationalValuationImageProjection_surjective H (r.basis 0).toMul
  rw [unramifiedBasisCoordinates, ← hg, rationalValuationImageMap_projection,
    rationalImageUnramifiedDescend_projection, rationalImageUnramifiedDescend_projection]
  rfl

private theorem orbit_zero (f : H ⟶ G) (r : RationalUnitaryBasisPole H) (y : Y)
    (hr : r.multiplicity ≠ 0) (hn : rationalValuationImageMap f (r.basis 0).toMul ≠ 1) :
    ∃ x : U, (r.factor H).val (unitaryToUnramified H
      (rationalUnitaryUnramifiedCharacterRestrict f x * y)) = 0 := by
  let b : Circle := ⟨_, mem_sphere_zero_iff_norm.mpr
    (norm_unramifiedBasisCoordinates_unitary H r.basis y 0)⟩
  obtain ⟨ξ,hξ⟩ := prescribe G _ hn (r.value / b)
  let x := rationalCanonicalUnitaryImageUnramifiedContinuousEquiv G ξ
  have he : (((rationalImageUnramifiedDescend G (unitaryToUnramified G x)
      (rationalValuationImageMap f (r.basis 0).toMul)) : ℂˣ) : ℂ) = ((r.value / b : Circle) : ℂ) := by
    obtain ⟨g,hg⟩ := rationalValuationImageProjection_surjective G
      (rationalValuationImageMap f (r.basis 0).toMul)
    rw [← hξ, ← hg, rationalImageUnramifiedDescend_projection]
    exact rationalCanonicalUnitaryImageUnramifiedContinuousEquiv_apply G ξ g
  refine ⟨x, ?_⟩
  change (r.factor H).val (rationalUnramifiedCharacterRestrict f (unitaryToUnramified G x) *
    unitaryToUnramified H y) = 0
  rw [RationalUnitaryBasisPole.factor, Subalgebra.coe_pow, Pi.pow_apply,
    rationalUnramifiedBasisCoordinateRoot_val, unramifiedBasisCoordinates_mul,
    restrict_coordinate H G, Units.val_mul, he]
  change (((r.value / b : Circle) : ℂ) * (b : ℂ) - (r.value : ℂ)) ^ r.multiplicity = 0
  rw [← Circle.coe_mul, div_mul_cancel, sub_self, zero_pow hr]

private theorem invariant (f : H ⟶ G) (qs : List (RationalUnitaryBasisPole H))
    (h : ∀ r ∈ qs, r.multiplicity ≠ 0 → rationalValuationImageMap f (r.basis 0).toMul = 1)
    (x : Z) (z : X) :
    (rationalUnitaryPoleProduct H qs).val (rationalUnramifiedCharacterRestrict f x * z) =
      (rationalUnitaryPoleProduct H qs).val z := by
  induction qs with
  | nil => rfl
  | cons r rs ih =>
    have he : (r.factor H).val (rationalUnramifiedCharacterRestrict f x * z) =
        (r.factor H).val z := by
      by_cases hr : r.multiplicity = 0
      · simp only [RationalUnitaryBasisPole.factor, hr, pow_zero]
        rfl
      simp only [RationalUnitaryBasisPole.factor, Subalgebra.coe_pow, Pi.pow_apply,
        rationalUnramifiedBasisCoordinateRoot_val, unramifiedBasisCoordinates_mul,
        restrict_coordinate H G, h r List.mem_cons_self hr, map_one, one_mul]
    have ht := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    change (r.factor H).val _ * (rationalUnitaryPoleProduct H rs).val _ =
      (r.factor H).val _ * (rationalUnitaryPoleProduct H rs).val _
    rw [he, ht]

private theorem avoids (qs : List (RationalUnitaryBasisPole H)) (z : X)
    (h : (rationalUnitaryPoleProduct H qs).val z ≠ 0) (r : RationalUnitaryBasisPole H)
    (hr : r ∈ qs) : (r.factor H).val z ≠ 0 := by
  induction qs with
  | nil => simp at hr
  | cons a as ih =>
    change (a.factor H).val z * (rationalUnitaryPoleProduct H as).val z ≠ 0 at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact left_ne_zero_of_mul h
    · exact ih (right_ne_zero_of_mul h) hr

end FixedPoleProduct

theorem fixedPoleProduct : FixedPoleProductStatement.{u} := by
  intro F _ _ _ _ H G _ _ _ _ f qs y
  dsimp only
  intro h
  have hv : ∀ r ∈ qs, r.multiplicity ≠ 0 → rationalValuationImageMap f (r.basis 0).toMul = 1 := by
    intro r hr hm
    by_contra hn
    obtain ⟨x,hx⟩ := FixedPoleProduct.orbit_zero H G f r y hm hn
    exact FixedPoleProduct.avoids H qs _ (h x) r hr hx
  exact ⟨hv, FixedPoleProduct.invariant H G f qs hv⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter
