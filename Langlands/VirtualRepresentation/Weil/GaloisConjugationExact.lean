import Langlands.VirtualRepresentation.ExactRestriction
import Langlands.Weil.Local.GaloisCorrectionProof
import Langlands.Weil.Local.IntermediateWeil

/-!
# Absolute Galois conjugation on continuous local Weil classes

For a p-adic field `F` and an element `κ` of its absolute Galois group, conjugation by `κ`
restricts to the topological automorphism `galoisConjugationWeil F κ` of the local Weil
group. Tate (1979), (1.5.1), observes that this automorphism is in general not inner but
is essentially inner, and (2.1) that essentially inner automorphisms fix every isomorphism
class of continuous finite-dimensional complex representations. This module proves both
consequences for `galoisConjugationWeil`:

* `Weil.Local.restrict_galoisConjugationWeil_isIsomorphic`: the restriction of a continuous
  representation along `galoisConjugationWeil F κ` is isomorphic to the representation;
* `VirtualRepresentation.ExactGrothendieckGroup.continuousRestrict_galoisConjugationWeil`:
  restriction along `galoisConjugationWeil F κ` is the identity of the continuous exact
  Grothendieck group.

The proof does not pass through relative Weil groups. By `localWeilUnramifiedCorrectionFor`
a continuous representation `A` satisfies `σ g = A g * τ g` with `τ` unramified and `σ` the
pullback of a continuous representation `γ` of the absolute Galois group. The kernel of `γ`
is open and the Weil group is dense, so some Weil element `a` has `γ a = γ κ`. Conjugation
preserves the degree, hence `τ`, and `A` composed with conjugation by `κ` equals `A`
composed with conjugation by `a`; the operator `A a⁻¹` is then an isomorphism.
-/

noncomputable section

set_option autoImplicit false

universe u uW

namespace Langlands.Weil.Local

open FiniteRepresentation

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- A continuous representation of the absolute Galois group has open kernel, and the
Weil group is dense in the absolute Galois group, so every value of the representation is
already taken on the image of the Weil group. -/
private theorem exists_weil_of_equal_galoisAction
    (A : LocalWeilRepresentation.{u, uW} F)
    (γ : Representation ℂ (Field.absoluteGaloisGroup F.Carrier) A)
    (hγ : (FiniteRepresentation.of γ).IsContinuous)
    (κ : Field.absoluteGaloisGroup F.Carrier) :
    ∃ a : localWeilGroup F, γ (localProjection F a) = γ κ := by
  let := LocalClassField.absoluteGaloisNonarchimedean F.Carrier
  let := A.carrierNormedAddCommGroup
  let := A.carrierNormedSpace
  have hker := open_kernel_of_continuous_nonarchimedean_representation γ
    ((isContinuous_of_iff γ).mp hγ)
  have hopen : IsOpen ((fun g => g * κ⁻¹) ⁻¹' (γ.ker : Set _)) :=
    hker.preimage (continuous_id.mul continuous_const)
  obtain ⟨a, ha⟩ := (localProjection_denseRange F).exists_mem_open hopen
    ⟨κ, by simp⟩
  change γ (localProjection F a * κ⁻¹) = 1 at ha
  refine ⟨a, ?_⟩
  have h := congrArg (fun f : Module.End ℂ A => f * γ κ) ha
  rw [← map_mul, inv_mul_cancel_right, one_mul] at h
  exact h

/-- Restriction of a continuous local Weil representation along conjugation by an
absolute Galois element is isomorphic to the representation. If the Weil element `a` acts
in the Galois-type factor of `localWeilUnramifiedCorrectionFor` as `κ` does, the operator
of `a⁻¹` is an isomorphism from the restriction to the representation. -/
theorem restrict_galoisConjugationWeil_isIsomorphic
    (A : LocalWeilRepresentation.{u, uW} F) (hA : A.IsContinuous)
    (κ : Field.absoluteGaloisGroup F.Carrier) :
    IsIsomorphic (FiniteRepresentation.restrict (galoisConjugationWeil F κ).toMonoidHom A) A := by
  obtain ⟨τ, σ, -, hτ, -, hσ, -, -, γ, hγ, hcomp⟩ :=
    localWeilUnramifiedCorrectionFor F A hA
  obtain ⟨a, ha⟩ := exists_weil_of_equal_galoisAction F A γ hγ κ
  have hγw (w : localWeilGroup F) : γ (localProjection F w) = σ w :=
    DFunLike.congr_fun hcomp w
  have hτc (d : Field.absoluteGaloisGroup F.Carrier) (w : localWeilGroup F) :
      τ (galoisConjugationWeil F d w) = τ w := by
    have hi : galoisConjugationWeil F d w * w⁻¹ ∈ localInertia F := by
      change (localDegree F).toMonoidHom (galoisConjugationWeil F d w * w⁻¹) = 1
      rw [map_mul, map_inv]
      change localDegree F (galoisConjugationWeil F d w) * (localDegree F w)⁻¹ = 1
      rw [localDegree_galoisConjugationWeil, mul_inv_cancel]
    have hi' : τ (galoisConjugationWeil F d w * w⁻¹) = 1 := hτ ⟨_, hi⟩
    have h := congrArg (fun f : Module.End ℂ A => f * τ w) hi'
    rw [← map_mul, inv_mul_cancel_right, one_mul] at h
    exact h
  have hAc (w : localWeilGroup F) :
      A.representation (galoisConjugationWeil F κ w) =
        A.representation (a * w * a⁻¹) := by
    let d := localProjection F a
    have hd : galoisConjugationWeil F d w = a * w * a⁻¹ := by
      apply localProjection_injective F
      rw [localProjection_galoisConjugationWeil, map_mul, map_mul, map_inv]
    have he : σ (galoisConjugationWeil F κ w) = σ (galoisConjugationWeil F d w) := by
      rw [← hγw, ← hγw, localProjection_galoisConjugationWeil,
        localProjection_galoisConjugationWeil]
      change γ (κ * localProjection F w * κ⁻¹) = γ (d * localProjection F w * d⁻¹)
      have heq : γ.asGroupHom d = γ.asGroupHom κ := Units.ext ha
      change (γ.asGroupHom (κ * localProjection F w * κ⁻¹) : Module.End ℂ A) =
        (γ.asGroupHom (d * localProjection F w * d⁻¹) : Module.End ℂ A)
      simp only [map_mul, map_inv, heq]
    rw [hσ, hσ, hτc, hτc] at he
    rw [← hd]
    have h := congrArg (fun f : Module.End ℂ A => f * τ w⁻¹) he
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using h
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (A.representation.asGroupHom a⁻¹)
  refine ⟨Representation.Equiv.mk e fun w => ?_⟩
  change A.representation a⁻¹ * A.representation (galoisConjugationWeil F κ w) =
    A.representation w * A.representation a⁻¹
  rw [hAc, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]

end Langlands.Weil.Local

namespace Langlands.VirtualRepresentation.ExactGrothendieckGroup

open Weil.Local FiniteRepresentation

/-- Restriction along absolute Galois conjugation acts as the identity on the
continuous exact Grothendieck group of the local Weil group. -/
theorem continuousRestrict_galoisConjugationWeil {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (κ : Field.absoluteGaloisGroup F.Carrier) :
    continuousRestrict.{u, u, uW}
      (galoisConjugationWeil F κ : localWeilGroup F →ₜ* localWeilGroup F) = LinearMap.id := by
  apply hom_ext _
  intro c
  induction c using Quotient.inductionOn with
  | h A =>
    let f : localWeilGroup F →ₜ* localWeilGroup F := galoisConjugationWeil F κ
    change restrict f.toMonoidHom _ _ _
      (ofRepresentation _ A) = ofRepresentation _ A
    rw [restrict_ofRepresentation]
    exact ofRepresentation_eq_of_equiv _
      (restrict_galoisConjugationWeil_isIsomorphic F A.val A.property κ).some

end Langlands.VirtualRepresentation.ExactGrothendieckGroup
