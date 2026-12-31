import Langlands.Stabilization.TwistedElliptic.CentralNormDuality
import Langlands.Stabilization.TwistedElliptic.TorusClassTwoDuality
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleRestriction

/-! # Evaluation of invariant cocharacters at a splitting field -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.ClassTwo

open GroupScheme ClassFieldTheory.Local CentralNorm

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (E : Type u) [Field E] [Algebra F E]

abbrev scalarExt := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T
abbrev Y := cocharacterLattice (scalarExt T E)
abbrev action := cocharacterLattice.galoisRepresentation F E T
abbrev DualChars := rationalCharacters T.toGrp →+ RationalModIntegers

/-- Restrict the split pairing to characters defined over the ground field. -/
def form : rationalCharacters T.toGrp →+ forms (action T E) where
  toFun χ := ⟨latticePairing (scalarExt T E) (characterLattice.baseChange (algebraBaseMap F E) T χ),
    fun g x => by
      unfold action scalarExt
      rw [latticePairing_galoisRepresentation_right,
        characterLattice.galoisRepresentation_baseChange]⟩
  map_zero' := Subtype.ext (by
    change latticePairing (scalarExt T E) (characterLattice.baseChange (algebraBaseMap F E) T 0) = 0
    rw [map_zero, map_zero])
  map_add' χ ψ := Subtype.ext (by
    change latticePairing _ (characterLattice.baseChange _ _ (χ + ψ)) = _ + _
    rw [map_add, map_add])

theorem form_bijective [IsGalois F E] (hT : IsTorus T.toGrp)
    (hs : IsSplitTorus (scalarExt T E).toGrp) : Function.Bijective (form T E) := by
  have : IsAffineHom T.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hp := hs.isPerfPair_latticePairing.bijective_left
  constructor
  · intro χ ψ h
    exact (characterLattice.algebraBaseChange_injective F E T)
      (hp.injective (congrArg Subtype.val h))
  · intro a
    obtain ⟨χ, hχ⟩ := hp.surjective a.val
    have hi : ∀ g, characterLattice.galoisRepresentation F E T g χ = χ := by
      intro g
      apply hp.injective
      apply LinearMap.ext
      intro x
      have e := latticePairing_galoisRepresentation_right F E T g⁻¹ χ x
      rw [inv_inv] at e
      rw [← e, hχ]
      exact a.property g⁻¹ x
    obtain ⟨ψ, hψ⟩ := (galoisInvariantLattices F E T).1.surjective ⟨χ, hi⟩
    exact ⟨ψ, Subtype.ext ((congrArg (latticePairing (scalarExt T E))
      (congrArg Subtype.val hψ)).trans hχ)⟩

/-- Evaluate on rational characters and divide by `d` before passing to `ℚ/ℤ`. -/
def value (d : ℕ) : Y T E →+ DualChars T where
  toFun y := (fraction (action T E) d y).comp (form T E)
  map_zero' := AddMonoidHom.ext fun χ => by
    change rationalClass ((((form T E χ).val 0 : ℤ) : ℚ) / d) = 0
    rw [map_zero, Int.cast_zero, zero_div, map_zero]
  map_add' x y := AddMonoidHom.ext fun χ => by
    change rationalClass ((((form T E χ).val (x + y) : ℤ) : ℚ) / d) = _ + _
    rw [map_add, Int.cast_add, add_div, map_add]
    rfl

theorem value_apply (d : ℕ) (x : Y T E) (χ : rationalCharacters T.toGrp) :
    value T E d x χ = rationalClass
      ((latticePairing (scalarExt T E) (characterLattice.baseChange (algebraBaseMap F E) T χ) x : ℚ) / d) :=
  rfl

theorem value_tower (M : Type u) [Field M] [Algebra F M] [Algebra E M] [IsScalarTower F E M]
    (d m : ℕ) (hm : 0 < m) (x : Y T E) :
    value T M (m * d) (m • cocharacterLattice.towerExtension F E M T x) = value T E d x := by
  apply AddMonoidHom.ext
  intro χ
  have hp := cocharacterLattice.pairing_towerExtension F E M T
    (characterLattice.baseChange (algebraBaseMap F E) T χ) x
  rw [StarActionFiniteStage.towerCharacterOf_baseChange] at hp
  have hn : (m : ℚ) ≠ 0 := by positivity
  rw [value_apply, value_apply, map_nsmul, hp, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul, mul_div_mul_left _ _ hn]

variable [IsGalois F E] [Fintype (E ≃ₐ[F] E)]

theorem value_zero_iff (hT : IsTorus T.toGrp) (hs : IsSplitTorus (scalarExt T E).toGrp)
    {y : Y T E} (hy : ∀ g, action T E g y = y) :
    value T E (Fintype.card (E ≃ₐ[F] E)) y = 0 ↔ ∃ x, (action T E).norm x = y := by
  obtain ⟨hf, hn⟩ := hs.free_finite_cocharacterLattice
  rw [← fraction_eq_zero_iff (action T E) hy]
  constructor
  · intro h
    apply AddMonoidHom.ext
    intro a
    obtain ⟨χ, rfl⟩ := (form_bijective T E hT hs).surjective a
    exact DFunLike.congr_fun h χ
  · exact fun h => AddMonoidHom.ext fun χ => DFunLike.congr_fun h (form T E χ)

theorem exists_value (hT : IsTorus T.toGrp) (hs : IsSplitTorus (scalarExt T E).toGrp)
    (f : DualChars T) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : Y T E, (∀ g, action T E g y = y) ∧ value T E d y = f := by
  obtain ⟨hf, hn⟩ := hs.free_finite_cocharacterLattice
  let e := AddEquiv.ofBijective (form T E) (form_bijective T E hT hs)
  obtain ⟨d, hd, y, hy, he⟩ :=
    fraction_surjective (action T E) (f.comp e.symm.toAddMonoidHom)
  refine ⟨d, hd, y, hy, AddMonoidHom.ext fun χ => ?_⟩
  exact (DFunLike.congr_fun he (e χ)).trans (congrArg f (e.symm_apply_apply χ))

end Langlands.Stabilization.TwistedElliptic.ClassTwo
