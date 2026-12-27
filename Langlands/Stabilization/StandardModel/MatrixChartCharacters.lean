import Langlands.Stabilization.StandardModel.WeylCoordinates
import Langlands.Stabilization.StandardModel.TorusLattice
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity
import Langlands.GroupScheme.Rational.CharacterPolynomialGrowth
import Langlands.GroupScheme.Derived.TorusIntersectionTorsion
import Langlands.GroupScheme.AlgClosedPointHomExt
import Langlands.GroupScheme.Torus.Split
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Chart exponents and scheme characters -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.StandardModel.MatrixChart
open Endoscopy.Parameter Coefficient WeylCoordinates
local notation "RC" => CommRingCat.of ℂ
variable {n : ℕ} {S : CommGroupScheme (Spec RC)} {T : Subgroup (ComplexGL n)}

set_option backward.isDefEq.respectTransparency false

theorem regular (ρ : MatrixRepresentation S.toGrp (Fin n)) (hρ : IsClosedSubgroup ρ)
    (c : TorusChart T) (e : (Fin c.rank → ℂˣ) ≃* rationalPoints S.toGrp)
    (he : ∀ z, ρ.rationalMatrix (e z) = (c.coord z).val)
    (χ : rationalCharacters S.toGrp) :
    ∃ a, ∀ z, torusCharacter a z = (rationalCharacterEval χ (e z) : ℂ) := by
  let f := (Units.coeHom ℂ).comp ((rationalCharacterEval χ).comp e.toMonoidHom)
  apply monomial f
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  let : IsAffine (Grp.toMon (GeneralLinear.groupScheme (Fin n) RC)).X.left :=
    GeneralLinear.isAffine_groupScheme _ _
  have : IsAffine S.toGrp.X.left := isAffine_of_isAffineHom ρ.hom.hom.left
  let π : MvPolynomial (GeneralLinear.Coordinate (Fin n)) ℂ →ₐ[ℂ]
      AffineCoordinateRing ℂ S.toGrp.X :=
    (affineCoordinatePullback ℂ ρ.hom.hom).comp
      ((spectrumCoordinateAlgEquiv ℂ (GeneralLinear.CoordinateRing (Fin n) ℂ)).symm.toAlgHom.comp
        (GeneralLinear.quotient (Fin n) ℂ))
  have hπ : Function.Surjective π :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine ρ.hom.hom.left).2.comp
      ((spectrumCoordinateAlgEquiv ℂ (GeneralLinear.CoordinateRing (Fin n) ℂ)).symm.surjective.comp
        Ideal.Quotient.mk_surjective)
  obtain ⟨p,hp⟩ := hπ (rationalCharacterSection χ)
  let v (z : Fin c.rank → ℂˣ) : GeneralLinear.Coordinate (Fin n) → ℂ
    | .entry i j => (c.coord z).val.val i j
    | .inverseEntry i j => (c.coord z).val⁻¹.val i j
  have hv (z) : (rationalPointAlgebraHom ℂ S.toGrp.X (e z)).comp π =
      MvPolynomial.aeval (v z) := by
    ext u
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    cases u with
    | entry i j =>
      simp only [v, ← he, rationalPointAlgebraHom_apply_appTop]
      erw [ρ.rationalMatrix_apply_apply (e z) i j]
      rw [Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    | inverseEntry i j =>
      simp only [v, ← he, rationalPointAlgebraHom_apply_appTop]
      erw [ρ.rationalMatrix_inv_apply_apply (e z) i j]
      rw [Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
  have hf : (fun z => f z) = fun z => MvPolynomial.eval (v z) p := by
    funext z
    change (rationalCharacterEval χ (e z) : ℂ) = _
    rw [← rationalPointAlgebraHom_rationalCharacterSection, ← hp, ← AlgHom.comp_apply, hv]
    exact congrFun (MvPolynomial.aeval_eq_eval _) _
  rw [hf]
  apply eval_mem
  rintro (⟨i,j⟩ | ⟨i,j⟩)
  · exact entries c (true,i,j)
  · exact entries c (false,i,j)

theorem onto {d : ℕ} {V : Type} [AddCommGroup V] (p : V →+ (Fin d → ℤ))
    (h : ∀ z, (∀ χ, torusCharacter (p χ) z = 1) → z = 1) : Function.Surjective p := by
  intro a
  by_contra hn
  let q := QuotientAddGroup.mk' p.range
  have ha : q a ≠ 0 := by
    change QuotientAddGroup.mk a ≠ (0 : (Fin d → ℤ) ⧸ p.range)
    exact fun he => hn (QuotientAddGroup.eq_zero_iff _ |>.mp he)
  obtain ⟨g,hg⟩ := Elliptic.DualRealization.exists_char_ne_one ha
  let b : (Fin d → ℤ) →+ Additive ℂˣ :=
    { toFun x := Additive.ofMul (g (Multiplicative.ofAdd (q x)))
      map_zero' := by simp
      map_add' x y := by simp }
  obtain ⟨z,hz⟩ := TorusLattice.evaluate_surjective b
  have hz1 : z = 1 := by
    apply h
    intro χ
    rw [← TorusLattice.evaluate_val, hz]
    have he : q (p χ) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨χ,rfl⟩
    simp [b,he]
  apply hg
  change (b a).toMul = 1
  rw [← hz, hz1]
  simp [TorusLattice.evaluate]

theorem lattice (ρ : MatrixRepresentation S.toGrp (Fin n)) (hρ : IsClosedSubgroup ρ)
    (hS : IsSplitTorus S.toGrp) (c : TorusChart T)
    (e : (Fin c.rank → ℂˣ) ≃* rationalPoints S.toGrp)
    (he : ∀ z, ρ.rationalMatrix (e z) = (c.coord z).val) :
    ∃ X : (Fin c.rank → ℤ) ≃ₗ[ℤ] characterLattice S,
      ∀ α z, (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
        (X α)) (e z) : ℂ) = torusCharacter α z := by
  choose v hv using regular ρ hρ c e he
  let p : rationalCharacters S.toGrp →+ (Fin c.rank → ℤ) :=
    AddMonoidHom.mk' v fun x y => character_inj fun z => by
      rw [hv, character_add, hv, hv, rationalCharacterEval_add, Units.val_mul]
  have hp (χ z) : torusCharacter (p χ) z = (rationalCharacterEval χ (e z) : ℂ) := hv χ z
  have hi : Function.Injective p := by
    intro x y h
    have := hS.smooth
    have : IsReduced S.toGrp.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ S.toGrp.X.hom
    have : Smooth (Gm (Spec RC)).toGrp.X.hom := smooth_gm _
    have : IsAffineHom (Gm (Spec RC)).toGrp.X.hom := isSplitTorus_gm.isAffineHom
    apply Additive.toMul.injective
    apply hom_ext_of_basePoints
    intro s
    obtain ⟨z,rfl⟩ := e.surjective s
    apply (Gm.affinePointsEquiv (𝟙 _)).injective
    apply Units.ext
    change (rationalCharacterEval x (e z) : ℂ) = (rationalCharacterEval y (e z) : ℂ)
    rw [← hp, ← hp, h]
  have hs : Function.Surjective p := by
    apply onto
    intro z hz
    apply e.injective
    rw [map_one]
    apply hS.eq_one_of_characterEval_eq_one
    intro χ
    apply Units.ext
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso RC).hom).1
    rw [Units.val_one, map_one]
    exact (hp χ z).symm.trans (hz χ)
  let E := AddEquiv.ofBijective p ⟨hi,hs⟩
  refine ⟨(E.symm.trans (rationalCharacters.equivCharacterLattice S)).toIntLinearEquiv, ?_⟩
  intro α z
  change (rationalCharacterEval (E.symm α) (e z) : ℂ) = _
  rw [← hp]
  exact congrArg (fun a => torusCharacter a z) (E.apply_symm_apply α)

end Langlands.Stabilization.StandardModel.MatrixChart
