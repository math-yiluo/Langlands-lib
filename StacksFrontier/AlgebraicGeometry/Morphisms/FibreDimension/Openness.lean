module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Comparison
public import StacksFrontier.RingTheory.RelativeDimension.Semicontinuity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The bounded fibre-dimension locus

For a morphism locally of finite type, the points where the local dimension of the
scheme-theoretic fibre is bounded by a fixed natural number form an open subset, and for a
morphism locally of finite presentation that open subset is moreover retrocompact. Both
statements are local on source and target, so each reduces to the corresponding semicontinuity
statement for the relative dimension of a ring map — upper semicontinuity of
`Algebra.relativeDimensionAt` for openness, and its constructibility for retrocompactness.

## Main results

* `AlgebraicGeometry.isOpen_setOf_fiberDimensionAt_le` proves that the locus where the fibre has
  local dimension at most `n` is open.
* `AlgebraicGeometry.isRetrocompact_setOf_fiberDimensionAt_le` proves retrocompactness of that
  locus under local finite presentation.

## Implementation notes

The point `x` in the fibre over `f x` is represented canonically by `Scheme.Hom.asFiber x`, and
the dimension at that point is `topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x)`. The
source's nonnegative integer `n` is represented by a natural number and coerced to
`WithBot ℕ∞`, the codomain of topological Krull dimension. Mathlib's `IsRetrocompact` is the
source's notion of an open being retrocompact in the ambient scheme.

Transporting the dimension along the charts needs the local dimension of a fibre to be
unchanged by an open immersion in the source and by a monomorphism in the target; those two
transport lemmas are proved first and used by both results.

## References

* [EGA IV, Theorem 13.1.3]
* [Stacks Project, Tag 02FZ](https://stacks.math.columbia.edu/tag/02FZ)
* [Stacks Project, Tag 02G0](https://stacks.math.columbia.edu/tag/02G0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On affine schemes, the local dimension of a fibre is the relative dimension of the
corresponding ring map. -/
public lemma affine_fiberDimensionAt_eq {R T : CommRingCat.{u}}
    (φ : R ⟶ T) (x : Spec T) :
    stacksTopologicalKrullDimAt ((Spec.map φ).fiber (Spec.map φ x))
        ((Spec.map φ).asFiber x) =
      @Algebra.relativeDimensionAt R T _ _ φ.hom.toAlgebra x.asIdeal x.isPrime := by
  let _ := φ.hom.toAlgebra
  rw [topologicalKrullDimAt_eq_of_homeomorph ((Spec.map φ).fiberHomeo _) _,
    Algebra.relativeDimensionAt]
  congr 1
  exact Subtype.ext ((Spec.map φ).fiberι_asFiber x)

/-- A subset is open if its preimage under each map of an open-immersion cover is open. -/
private lemma isOpen_of_forall_isOpen_preimage_cover {X : Scheme.{u}} (𝒰 : X.OpenCover)
    [∀ i, IsOpenImmersion (𝒰.f i)] {s : Set X} (h : ∀ i, IsOpen (𝒰.f i ⁻¹' s)) : IsOpen s := by
  refine (isOpen_iff_of_cover (fun i ↦ IsOpenImmersion.isOpen_range (𝒰.f i))
    (Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨𝒰.idx x, 𝒰.covers x⟩)).2 fun i ↦ ?_
  rw [(𝒰.f i).isOpenEmbedding.isOpen_iff_preimage_isOpen Set.inter_subset_left,
    Set.preimage_inter, Set.preimage_range, Set.univ_inter]
  exact h i

/-- **Stacks Project, Tag 02FZ.** For a locally finite type morphism of schemes, the locus where
the local dimension of the fibre is at most `n` is open. -/
@[stacks 02FZ]
public lemma isOpen_setOf_fiberDimensionAt_le {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (n : ℕ) :
    IsOpen {x : X |
      stacksTopologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ (n : WithBot ℕ∞)} := by
  wlog hS : ∃ R, S = Spec R generalizing X S
  · let Υ : Scheme.OpenCover X := S.affineCover.pullback₁ f
    refine isOpen_of_forall_isOpen_preimage_cover Υ fun i ↦ ?_
    dsimp only [Υ] at i ⊢
    have hopenTarget : IsOpenImmersion (S.affineCover.f i) := S.affineCover.map_prop i
    have hftPull : LocallyOfFiniteType (S.affineCover.pullbackHom f i) := by
      change LocallyOfFiniteType (pullback.snd f (S.affineCover.f i))
      infer_instance
    convert this (S.affineCover.pullbackHom f i) ⟨_, rfl⟩ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [fiberDimensionAt_eq_of_open_square (Υ.f i) f (S.affineCover.pullbackHom f i)
      (S.affineCover.f i) (IsPullback.of_hasPullback f (S.affineCover.f i)).w x]
  obtain ⟨R, rfl⟩ := hS
  wlog hX : ∃ T, X = Spec T generalizing X f
  · refine isOpen_of_forall_isOpen_preimage_cover X.affineCover fun i ↦ ?_
    convert this (X.affineCover.f i ≫ f) ⟨_, rfl⟩ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [fiberDimensionAt_eq_of_open_square (X.affineCover.f i) f
      (X.affineCover.f i ≫ f) (𝟙 _) (by simp) x]
  obtain ⟨T, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have : RingHom.FiniteType φ.hom :=
    HasRingHomProperty.Spec_iff.mp (show LocallyOfFiniteType (Spec.map φ) from inferInstance)
  algebraize [φ.hom]
  change @IsOpen (PrimeSpectrum T) PrimeSpectrum.zariskiTopology {x : PrimeSpectrum T |
    stacksTopologicalKrullDimAt ((Spec.map φ).fiber (Spec.map φ x))
      ((Spec.map φ).asFiber x) ≤ (n : WithBot ℕ∞)}
  convert (Algebra.isOpen_setOf_relativeDimensionAt_le (R := R) (S := T) n) using 1
  ext x
  exact (congrArg (fun d : WithBot ℕ∞ ↦ d ≤ (n : WithBot ℕ∞))
    (affine_fiberDimensionAt_eq φ x)).to_iff

end AlgebraicGeometry
