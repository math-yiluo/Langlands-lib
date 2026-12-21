import Langlands.Endoscopy.Tempered.MokComponents
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Cast.Order

/-! # Weyl coefficients of the critical components -/

noncomputable section
open scoped Classical
open Langlands.Endoscopy.Tempered.MokComponents

namespace Langlands.Stabilization.StandardModel

/-- The sign of the Weyl action on the positive roots in character coordinates. -/
def rootSign {ι : Type*} [Fintype ι] (positive : Finset (ι → ℤ)) (w : Matrix ι ι ℤ) : ℚ :=
  (-1 : ℚ) ^ (positive.filter fun α => -(w.mulVec α) ∈ positive).card

/-- Signed regular Weyl average on one component. `W` indexes the full Weyl
coset of that component, including its singular elements. -/
def weylWeight {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (positive : Finset (ι → ℤ)) (action : W → Matrix ι ι ℤ) : ℚ :=
  (Fintype.card W : ℚ)⁻¹ *
    ∑ w : W with (action w - 1).det ≠ 0,
      rootSign positive (action w) * ((action w - 1).det.natAbs : ℚ)⁻¹

/-- Rank one, with a positive root of coordinate `a` and Weyl group acting
by the two signs. This includes the simply connected and adjoint lattices. -/
def rankOneWeight (a : ℤ) : ℚ :=
  weylWeight (ι := Fin 1) {fun _ => a} fun w : Bool => if w then -1 else 1

/-- A toral neutral component, with the specified signs on its circle factors. -/
def torusWeight {q : ℕ} (x : Fin q → ℤˣ) : ℚ :=
  weylWeight ∅ fun _ : Unit => Matrix.diagonal fun i => (x i : ℤ)

/-- Restriction to the doubled orthogonal blocks in Mok (6.2.1).
The scalar sign has determinant one on these blocks. -/
def doubleSigns {q r : ℕ} (h : q ≤ r) : Case1 q r →* (Fin q → ℤˣ) :=
  QuotientGroup.lift (Subgroup.zpowers (centralSign (odd1 q r)))
    { toFun := fun x i => x (Fin.castLE h i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    (by
      apply Subgroup.zpowers_le.mpr
      apply MonoidHom.mem_ker.mpr
      funext i
      exact centralSign_odd1_apply_of_lt (i := Fin.castLE h i) i.isLt)

/-- The component coefficient for the unitary group in Mok (6.2.6)–(6.2.7),
before the coefficient of the twisted endoscopic datum is applied. -/
def unitaryWeight {q r : ℕ} (h : q ≤ r) (x : Case1 q r) : ℚ :=
  (Nat.card (Case1 q r) : ℚ)⁻¹ * torusWeight (doubleSigns h x)

/-- Arthur (4.5.11)–(4.5.13), (5.2.4) and Mok (5.7.15), (6.2.1)–(6.2.8).
The torus formula includes the vanishing off the elliptic range. -/
def WeylWeightsStatement : Prop :=
  (∀ a : ℤ, 0 < a → rankOneWeight a = -1 / 4) ∧
  (∀ (q : ℕ) (x : Fin q → ℤˣ),
    torusWeight x = if ∀ i, x i = -1 then 1 / 2 ^ q else 0) ∧
  ∀ (q r : ℕ) (h : q ≤ r) (x : Case1 q r),
    ((∀ i, doubleSigns h x i = -1) ↔ x ∈ ell1 q r) ∧
    unitaryWeight h x = if x ∈ ell1 q r then 1 / 2 ^ (q + r - tIndex q r) else 0

end Langlands.Stabilization.StandardModel
