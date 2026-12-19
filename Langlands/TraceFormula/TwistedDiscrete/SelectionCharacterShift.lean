import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization
import Langlands.Geometry.Manifold.SmoothGroupHomLie

/-! # The shift of the infinitesimal character under a twist by a character

For a smooth unitary character `χ` the enveloping algebra of `ρ ⊗ χ` acts on smooth vectors as
the enveloping algebra of `ρ` composed with the automorphism `X ↦ X + dχ(X)`. Hence `ρ ⊗ χ` has
infinitesimal character `ν ∘ (X ↦ X + dχ(X))` where `ρ` has `ν`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Analysis Langlands.Archimedean
open scoped Manifold ContDiff TensorProduct

namespace Langlands.TraceFormula.TwistedDiscrete

universe uG uH uA uM uL

section Shift

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] {I : ModelWithCorners ℝ A HM}
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L]
  [LieGroup I (minSmoothness ℝ 3) L]

local notation "𝔤" => GroupLieAlgebra I L
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)

/-- The complex-linear extension `c ⊗ X ↦ c ℓ(X)` of a real functional `ℓ` on the Lie
algebra. -/
def complexFunctional (ℓ : 𝔤 →L[ℝ] ℂ) : ℂ ⊗[ℝ] 𝔤 →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ (ℓ : 𝔤 →ₗ[ℝ] ℂ)

omit [CompleteSpace A] [LieGroup I (minSmoothness ℝ 3) L] in
theorem complexFunctional_tmul (ℓ : 𝔤 →L[ℝ] ℂ) (c : ℂ) (X : 𝔤) :
    complexFunctional ℓ (c ⊗ₜ[ℝ] X) = c * ℓ X := by
  rw [complexFunctional, LinearMap.liftBaseChange_tmul, smul_eq_mul, ContinuousLinearMap.coe_coe]

/-- A functional vanishing on brackets extends to one vanishing on the brackets of the
complexification. -/
theorem complexFunctional_lie (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0)
    (z w : ℂ ⊗[ℝ] 𝔤) : complexFunctional ℓ ⁅z, w⁆ = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul c X =>
    induction w using TensorProduct.inductionOn with
    | tmul d Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, complexFunctional_tmul, hℓ, mul_zero]
    | add w w' hw hw' =>
      calc complexFunctional ℓ ⁅c ⊗ₜ[ℝ] X, w + w'⁆ =
          complexFunctional ℓ ⁅c ⊗ₜ[ℝ] X, w⁆ + complexFunctional ℓ ⁅c ⊗ₜ[ℝ] X, w'⁆ := by
            rw [← map_add]; exact congrArg _ (lie_add (c ⊗ₜ[ℝ] X) w w')
        _ = 0 := by rw [hw, hw', add_zero]
  | add z z' hz hz' => rw [add_lie, map_add, hz, hz', add_zero]

theorem lie_algebraMap_right (u : 𝔘) (t : ℂ) : ⁅u, algebraMap ℂ 𝔘 t⁆ = 0 := by
  rw [Ring.lie_def, Algebra.commutes, sub_self]

theorem lie_algebraMap_left (u : 𝔘) (t : ℂ) : ⁅algebraMap ℂ 𝔘 t, u⁆ = 0 := by
  rw [Ring.lie_def, Algebra.commutes, sub_self]

/-- The Lie map `Z ↦ Z + ℓ(Z)` into the enveloping algebra, for `ℓ` vanishing on brackets. -/
def shiftLieHom (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ 𝔘 :=
  { (UniversalEnvelopingAlgebra.ι ℂ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ 𝔘).toLinearMap +
      (Algebra.linearMap ℂ 𝔘).comp (complexFunctional ℓ) with
    map_lie' := by
      intro z w
      simp only [LinearMap.toFun_eq_coe, LinearMap.add_apply, LinearMap.comp_apply,
        Algebra.linearMap_apply, LieHom.coe_toLinearMap, complexFunctional_lie ℓ hℓ z w,
        map_zero, add_zero, LieHom.map_lie, add_lie, lie_add, lie_algebraMap_right,
        lie_algebraMap_left] }

theorem shiftLieHom_apply (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) (z : ℂ ⊗[ℝ] 𝔤) :
    shiftLieHom ℓ hℓ z =
      UniversalEnvelopingAlgebra.ι ℂ z + algebraMap ℂ 𝔘 (complexFunctional ℓ z) :=
  rfl

/-- **The shift automorphism** `X ↦ X + ℓ(X)` of the enveloping algebra. -/
def characterShift (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) : 𝔘 →ₐ[ℂ] 𝔘 :=
  UniversalEnvelopingAlgebra.lift ℂ (shiftLieHom ℓ hℓ)

theorem characterShift_ι (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) (z : ℂ ⊗[ℝ] 𝔤) :
    characterShift ℓ hℓ (UniversalEnvelopingAlgebra.ι ℂ z) =
      UniversalEnvelopingAlgebra.ι ℂ z + algebraMap ℂ 𝔘 (complexFunctional ℓ z) := by
  rw [characterShift, UniversalEnvelopingAlgebra.lift_ι_apply, shiftLieHom_apply]

theorem characterShift_ι_tmul (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) (c : ℂ)
    (X : 𝔤) :
    characterShift ℓ hℓ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X) + algebraMap ℂ 𝔘 (c * ℓ X) := by
  rw [characterShift_ι, complexFunctional_tmul]

omit [CompleteSpace A] [LieGroup I (minSmoothness ℝ 3) L] in
theorem neg_lie_eq_zero {ℓ : 𝔤 →L[ℝ] ℂ} (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) :
    ∀ X Y : 𝔤, (-ℓ) ⁅X, Y⁆ = 0 := fun X Y => by
  rw [neg_apply, hℓ, neg_zero]

/-- The shift by `ℓ` undoes the shift by `-ℓ`. -/
theorem characterShift_neg (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) (u : 𝔘) :
    characterShift ℓ hℓ (characterShift (-ℓ) (neg_lie_eq_zero hℓ) u) = u := by
  induction u using Langlands.Archimedean.InfinitesimalCharacter.envInduction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
  | «ι» z =>
    rw [characterShift_ι, map_add, characterShift_ι, AlgHom.commutes, add_assoc, ← map_add]
    have h : complexFunctional ℓ z + complexFunctional (-ℓ) z = 0 := by
      have : complexFunctional (-ℓ) = -complexFunctional ℓ := by
        apply TensorProduct.AlgebraTensorModule.curry_injective
        ext X
        simp [complexFunctional]
      rw [this, LinearMap.neg_apply, add_neg_cancel]
    rw [h, map_zero, add_zero]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The shift maps the centre into the centre. -/
theorem characterShift_mem_center (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) {z : 𝔘}
    (hz : z ∈ Subalgebra.center ℂ 𝔘) : characterShift ℓ hℓ z ∈ Subalgebra.center ℂ 𝔘 := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro b
  induction b using Langlands.Archimedean.InfinitesimalCharacter.envInduction with
  | algebraMap c => rw [Algebra.commutes]
  | «ι» w =>
    have h := congrArg (characterShift ℓ hℓ) (hz (UniversalEnvelopingAlgebra.ι ℂ w))
    rw [map_mul, map_mul, characterShift_ι, add_mul, mul_add,
      Algebra.commutes (complexFunctional ℓ w) (characterShift ℓ hℓ z)] at h
    exact add_right_cancel h
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

/-- The shift restricted to the centre. -/
def centerShift (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0) :
    Subalgebra.center ℂ 𝔘 →ₐ[ℂ] Subalgebra.center ℂ 𝔘 :=
  ((characterShift ℓ hℓ).comp (Subalgebra.center ℂ 𝔘).val).codRestrict _
    fun z => characterShift_mem_center ℓ hℓ z.2

theorem coe_centerShift (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0)
    (z : Subalgebra.center ℂ 𝔘) : (centerShift ℓ hℓ z : 𝔘) = characterShift ℓ hℓ z :=
  rfl

/-- The shift of the centre by `ℓ` undoes the shift by `-ℓ`. -/
theorem centerShift_neg (ℓ : 𝔤 →L[ℝ] ℂ) (hℓ : ∀ X Y : 𝔤, ℓ ⁅X, Y⁆ = 0)
    (z : Subalgebra.center ℂ 𝔘) :
    centerShift ℓ hℓ (centerShift (-ℓ) (neg_lie_eq_zero hℓ) z) = z :=
  Subtype.ext (characterShift_neg ℓ hℓ z)

end Shift

section Twist

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] (I : ModelWithCorners ℝ A HM) [I.Boundaryless]
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The differential `dχ` at the identity of the character `y ↦ χ(ι y)` of `L`. -/
def twistDifferential (χ : G →* Circle) (ι : L →* G) : GroupLieAlgebra I L →L[ℝ] ℂ :=
  mvfderiv I (fun y => (χ (ι y) : ℂ)) 1

omit [LieGroup I (minSmoothness ℝ 3) L] in
/-- The differential of a smooth character vanishes on brackets. -/
theorem twistDifferential_lie {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ))) (X Y : GroupLieAlgebra I L) :
    twistDifferential I χ ι ⁅X, Y⁆ = 0 :=
  Langlands.Geometry.Manifold.mvfderiv_character_lie I
    (fun x y => by rw [map_mul, map_mul, Circle.coe_mul]) hχ X Y

omit [CompleteSpace A] [I.Boundaryless] [Group L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L] in
/-- A smooth complex function times a smooth vector-valued function is smooth. -/
theorem contMDiff_complex_smul {a : L → ℂ} {f : L → H} (ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a)
    (hf : ContMDiff I 𝓘(ℝ, H) ∞ f) : ContMDiff I 𝓘(ℝ, H) ∞ (fun y => a y • f y) :=
  (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := H)).contDiff.comp_contMDiff
    (ha.prodMk_space hf)

omit [TopologicalSpace L] in
/-- The orbit maps of `ρ ⊗ χ` are those of `ρ` multiplied by `y ↦ χ(ι y)`. -/
theorem orbitMap_characterTwist (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (χ : G →* Circle) (ι : L →* G) (v : H) :
    Archimedean.orbitMap (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) v =
      fun y => (χ (ι y) : ℂ) • Archimedean.orbitMap (archimedeanAction ρ hρ ι) v y := by
  funext y
  simp only [Archimedean.orbitMap, archimedeanAction_apply, characterTwist_apply]

omit [CompleteSpace A] [I.Boundaryless] [LieGroup I (minSmoothness ℝ 3) L] in
/-- For `y ↦ χ(ι y)` smooth, `ρ ⊗ χ` and `ρ` have the same smooth vectors. -/
theorem isSmoothVector_characterTwist_iff {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ))) (v : H) :
    Archimedean.IsSmoothVector I
        (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) v ↔
      Archimedean.IsSmoothVector I (archimedeanAction ρ hρ ι) v := by
  unfold Archimedean.IsSmoothVector
  rw [orbitMap_characterTwist ρ hρ χ ι v]
  constructor
  · intro h
    have hinv : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y : L => (χ (ι y⁻¹) : ℂ)) :=
      hχ.comp (contMDiff_inv I ∞)
    convert contMDiff_complex_smul I hinv h using 1
    funext y
    rw [smul_smul, ← Circle.coe_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      Circle.coe_one, one_smul]
  · intro h
    exact contMDiff_complex_smul I hχ h

omit [CompleteSpace A] [I.Boundaryless] [LieGroup I (minSmoothness ℝ 3) L] in
/-- For `y ↦ χ(ι y)` smooth, `ρ ⊗ χ` and `ρ` have the same space of smooth vectors. -/
theorem smoothVectors_characterTwist {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ))) :
    Archimedean.smoothVectors I
        (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) =
      Archimedean.smoothVectors I (archimedeanAction ρ hρ ι) := by
  ext v
  exact isSmoothVector_characterTwist_iff I hρ hχ v

omit [CompleteSpace A] [I.Boundaryless] [LieGroup I ∞ L] [LieGroup I (minSmoothness ℝ 3) L] in
/-- **Derivatives of a twist.** On smooth vectors, `d(ρ ⊗ χ)(X) v = dρ(X) v + dχ(X) v`. -/
theorem lieDerivative_characterTwist {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ))) {v : H}
    (hv : Archimedean.IsSmoothVector I (archimedeanAction ρ hρ ι) v) (X : GroupLieAlgebra I L) :
    Archimedean.lieDerivative I
        (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) X v =
      Archimedean.lieDerivative I (archimedeanAction ρ hρ ι) X v + twistDifferential I χ ι X • v := by
  let P : L → ℂ × H := fun y =>
    ((χ (ι y) : ℂ), Archimedean.orbitMap (archimedeanAction ρ hρ ι) v y)
  let B : ℂ × H → H := fun p => p.1 • p.2
  have hB : IsBoundedBilinearMap ℝ B := isBoundedBilinearMap_smul
  have hP : MDifferentiableAt I 𝓘(ℝ, ℂ × H) P 1 :=
    (hχ.mdifferentiableAt (by simp)).prodMk_space (hv.mdifferentiableAt (by simp))
  have hBd : MDifferentiableAt 𝓘(ℝ, ℂ × H) 𝓘(ℝ, H) B (P 1) :=
    (hB.differentiableAt (P 1)).mdifferentiableAt
  have hfst : MDifferentiableAt 𝓘(ℝ, ℂ × H) 𝓘(ℝ, ℂ) (ContinuousLinearMap.fst ℝ ℂ H) (P 1) :=
    (ContinuousLinearMap.fst ℝ ℂ H).differentiableAt.mdifferentiableAt
  have hsnd : MDifferentiableAt 𝓘(ℝ, ℂ × H) 𝓘(ℝ, H) (ContinuousLinearMap.snd ℝ ℂ H) (P 1) :=
    (ContinuousLinearMap.snd ℝ ℂ H).differentiableAt.mdifferentiableAt
  have h1 : twistDifferential I χ ι X = (mfderiv I 𝓘(ℝ, ℂ × H) P 1 X).1 := by
    have h := mfderiv_comp (1 : L) hfst hP
    rw [ContinuousLinearMap.mfderiv_eq] at h
    exact congrArg (fun T => T X) h
  have h2 : Archimedean.lieDerivative I (archimedeanAction ρ hρ ι) X v =
      (mfderiv I 𝓘(ℝ, ℂ × H) P 1 X).2 := by
    have h := mfderiv_comp (1 : L) hsnd hP
    rw [ContinuousLinearMap.mfderiv_eq] at h
    exact congrArg (fun T => T X) h
  have h3 : Archimedean.lieDerivative I
      (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) X v =
        B ((P 1).1, (mfderiv I 𝓘(ℝ, ℂ × H) P 1 X).2) +
          B ((mfderiv I 𝓘(ℝ, ℂ × H) P 1 X).1, (P 1).2) := by
    have h := mfderiv_comp (1 : L) hBd hP
    rw [mfderiv_eq_fderiv, hB.fderiv] at h
    unfold Archimedean.lieDerivative
    rw [orbitMap_characterTwist ρ hρ χ ι v]
    exact congrArg (fun T => T X) h
  rw [h3, ← h1, ← h2]
  simp only [B, P, map_one, Circle.coe_one, one_smul, Archimedean.orbitMap,
    one_apply_eq_self]

/-- **The enveloping algebra of a twist.** On a smooth vector, an element `u` of the enveloping
algebra acts through `ρ ⊗ χ` as its shift under `X ↦ X + dχ(X)` acts through `ρ`. -/
theorem envelopingAction_characterTwist {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) (v : H)
    (hv : v ∈ Archimedean.smoothVectors I (archimedeanAction ρ hρ ι))
    (hv' : v ∈ Archimedean.smoothVectors I
      (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι)) :
    (SmoothVectorManifold.envelopingAction I
        (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) u ⟨v, hv'⟩ : H) =
      (SmoothVectorManifold.envelopingAction I (archimedeanAction ρ hρ ι)
        (characterShift (twistDifferential I χ ι) (twistDifferential_lie I hχ) u) ⟨v, hv⟩ : H) := by
  induction u using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing v with
  | algebraMap c =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, SetLike.val_smul]
  | «ι» z =>
    induction z using TensorProduct.inductionOn generalizing v with
    | tmul c X =>
      rw [characterShift_ι_tmul, map_add, LinearMap.add_apply, Submodule.coe_add,
        SmoothVectorManifold.envelopingAction_ι_tmul, SmoothVectorManifold.envelopingAction_ι_tmul,
        AlgHom.commutes, Module.algebraMap_end_apply, SetLike.val_smul]
      change c • Archimedean.lieDerivative I _ X v =
        c • Archimedean.lieDerivative I _ X v + (c * twistDifferential I χ ι X) • v
      rw [lieDerivative_characterTwist I hρ hχ hv, smul_add, smul_smul]
    | add z w hz hw =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hz v hv hv', hw v hv hv']
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply]
    have hw1 : ((SmoothVectorManifold.envelopingAction I
        (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) b ⟨v, hv'⟩ : H)) ∈
          Archimedean.smoothVectors I (archimedeanAction ρ hρ ι) := by
      rw [← smoothVectors_characterTwist I hρ hχ]
      exact Subtype.property _
    have hwv : (⟨_, hw1⟩ : Archimedean.smoothVectors I (archimedeanAction ρ hρ ι)) =
        SmoothVectorManifold.envelopingAction I (archimedeanAction ρ hρ ι)
          (characterShift (twistDifferential I χ ι) (twistDifferential_lie I hχ) b) ⟨v, hv⟩ :=
      Subtype.ext (hb v hv hv')
    rw [← hwv]
    exact ha _ hw1 (Subtype.property _)
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ha v hv hv', hb v hv hv']

/-- **The infinitesimal character of a twist** (Mœglin–Waldspurger X.5.1, p. 1205). For
`y ↦ χ(ι y)` smooth, `ρ ⊗ χ` has infinitesimal character `ν ∘ (X ↦ X + dχ(X))` on `V` exactly when
`ρ` has infinitesimal character `ν` on `V`. -/
theorem hasInfinitesimalCharacter_characterTwist_iff {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (V : Submodule ℂ H) :
    HasInfinitesimalCharacter I (characterTwist ρ χ) (norm_characterTwist hρ χ) ι
        (ν.comp (centerShift (twistDifferential I χ ι) (twistDifferential_lie I hχ))) V ↔
      HasInfinitesimalCharacter I ρ hρ ι ν V := by
  have hsv := smoothVectors_characterTwist I hρ hχ
  constructor
  · intro h z v hvV
    have hv' : (v : H) ∈ Archimedean.smoothVectors I
        (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) := by
      rw [hsv]
      exact v.2
    have key := h (centerShift (-twistDifferential I χ ι)
      (neg_lie_eq_zero (twistDifferential_lie I hχ)) z) ⟨v, hv'⟩ hvV
    rw [envelopingAction_characterTwist I hρ hχ _ v v.2 hv', coe_centerShift, characterShift_neg,
      AlgHom.comp_apply, centerShift_neg] at key
    exact key
  · intro h z v hvV
    have hv : (v : H) ∈ Archimedean.smoothVectors I (archimedeanAction ρ hρ ι) := by
      rw [← hsv]
      exact v.2
    rw [envelopingAction_characterTwist I hρ hχ _ v hv v.2, AlgHom.comp_apply]
    exact h (centerShift (twistDifferential I χ ι) (twistDifferential_lie I hχ) z) ⟨v, hv⟩ hvV

/-- **Selection after a twist by a smooth character** (Mœglin–Waldspurger X.5.1, p. 1205). For
`χ` trivial on `K` with `y ↦ χ(ι y)` smooth, an irreducible `V` is selected for `ρ ⊗ χ` with
infinitesimal character `ν ∘ (X ↦ X + dχ(X))` and Hecke character `c ⊗ χ` exactly when it is
selected for `ρ` with `ν` and `c`. -/
theorem isSelectedIrreducible_characterTwist_iff_of_contMDiff {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    {K : Subgroup G} (GV : Subgroup G) (c : G → ℂ) (hχK : ∀ k ∈ K, χ k = 1)
    (V : Submodule ℂ H) :
    IsSelectedIrreducible I (characterTwist ρ χ) (norm_characterTwist hρ χ) ι
        (ν.comp (centerShift (twistDifferential I χ ι) (twistDifferential_lie I hχ))) K GV
        (fun g => (χ g : ℂ) * c g) V ↔
      IsSelectedIrreducible I ρ hρ ι ν K GV c V := by
  unfold IsSelectedIrreducible
  rw [hasInfinitesimalCharacter_characterTwist_iff I hρ hχ ν V,
    isIrreducibleSubrepresentation_characterTwist_iff,
    hasSphericalCharacter_characterTwist_iff ρ hχK GV c V]
  simp only [characterTwist_fixed_iff ρ hχK, isSmoothVector_characterTwist_iff I hρ hχ]

/-- The selected subspace of `ρ ⊗ χ` for the shifted `ν` and for `c ⊗ χ` equals the selected
subspace of `ρ` for `ν` and `c`, when `χ` is trivial on `K` and `y ↦ χ(ι y)` is smooth. -/
theorem selectedSubspace_characterTwist_of_contMDiff [CompleteSpace H] {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    {K : Subgroup G} (GV : Subgroup G) (c : G → ℂ) (hχK : ∀ k ∈ K, χ k = 1) :
    selectedSubspace I (characterTwist ρ χ) (norm_characterTwist hρ χ) ι
        (ν.comp (centerShift (twistDifferential I χ ι) (twistDifferential_lie I hχ))) K GV
        (fun g => (χ g : ℂ) * c g) =
      selectedSubspace I ρ hρ ι ν K GV c := by
  rw [selectedSubspace_eq, selectedSubspace_eq]
  congr 2
  ext V
  exact isSelectedIrreducible_characterTwist_iff_of_contMDiff I hρ hχ ν GV c hχK V

end Twist

end Langlands.TraceFormula.TwistedDiscrete
