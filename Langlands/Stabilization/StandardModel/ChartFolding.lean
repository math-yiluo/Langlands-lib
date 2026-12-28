import Langlands.Stabilization.StandardModel.ChartTwist

/-! # Regular counts in a chart -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ChartWeyl

open Endoscopy.Parameter Coefficient WeylCoordinates RootOrientations
open Langlands.LinearAlgebra DominantTriangular WeylCharacter

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {Q : BasedTorus G} {s : ComplexGL n}

def FixedRegular (θ w : Aut Q) : Prop := ∀ x, θ x = x → w x = x → x = 0

namespace Data
variable (D : Data Q)

abbrev W := reflectionGroup D.Φ
abbrev fixed (θ : Aut Q) := D.W ⊓ Subgroup.centralizer {θ}

instance finite_fixed (θ : Aut Q) : Finite (D.fixed θ) :=
  Finite.of_injective (Subgroup.inclusion (show D.fixed θ ≤ D.W from inf_le_left))
    (Subgroup.inclusion_injective _)

theorem central_fixed {x : Lattice Q} (hx : ∀ i ∈ D.base.support, D.Φ.coroot' i x = 0)
    {w : Aut Q} (hw : w ∈ D.W) : w x = x := by
  obtain ⟨L,rfl⟩ := exists_word_eq D.base hw
  clear hw
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [word_cons,LinearEquiv.mul_apply,ih,RootPairing.reflection_apply,hx i i.property,
      zero_smul,sub_zero]

theorem folded (hf : FoldingEllipticStatement.{0,0,0}) (hs : s ∈ G)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (F : Change Q.chart Q.chart s)
    (hp : ∀ a, F.lattice a ∈ Q.positive ↔ a ∈ Q.positive) :
    Nat.card {w : D.W // Regular (Q := Q) (w.val * F.lattice)} * Nat.card (D.fixed F.lattice) =
    Nat.card {w : D.fixed F.lattice // FixedRegular (Q := Q) F.lattice w.val} * Nat.card D.W := by
  let θ : Aut Q := F.lattice
  let Z := {x : Lattice Q | θ x = x ∧ ∀ i ∈ D.base.support, D.Φ.coroot' i x = 0}
  by_cases hz : ∀ x ∈ Z, x = 0
  · obtain ⟨σ,hσ,hc,hb⟩ := D.based hs hn F hp
    have h := hf D.J _ _ D.Φ D.base θ σ hσ hc hb
    let A := {w : Aut Q | w ∈ D.W ∧ {x | w (θ x) = x} = Z}
    let B := {w : Aut Q | w ∈ D.fixed θ ∧ {x | θ x = x ∧ w x = x} = Z}
    have ha (w : Aut Q) : Regular (Q := Q) (w * θ) ↔ {x | w (θ x) = x} = Z := by
      constructor
      · intro hr
        ext x
        constructor
        · intro hx
          rw [hr x hx]
          exact ⟨map_zero _,fun i _ => map_zero _⟩
        · intro hx
          rw [hz x hx]
          simp
      · intro he x hx
        exact hz x (he ▸ (show x ∈ {x | w (θ x) = x} from hx))
    have hbb (w : Aut Q) : FixedRegular (Q := Q) θ w ↔ {x | θ x = x ∧ w x = x} = Z := by
      constructor
      · intro hr
        ext x
        constructor
        · intro hx
          rw [hr x hx.1 hx.2]
          exact ⟨map_zero _,fun i _ => map_zero _⟩
        · intro hx
          rw [hz x hx]
          simp
      · intro he x hx hy
        exact hz x (he ▸ (show x ∈ {x | θ x = x ∧ w x = x} from ⟨hx,hy⟩))
    let e : {w : D.W // Regular (Q := Q) (w.val * F.lattice)} ≃ A :=
      ⟨fun w => ⟨_,w.val.property,(ha _).mp w.property⟩,
       fun w => ⟨⟨_,w.property.1⟩,(ha _).mpr w.property.2⟩,fun _ => rfl,fun _ => rfl⟩
    let e' : {w : D.fixed F.lattice // FixedRegular (Q := Q) F.lattice w.val} ≃ B :=
      ⟨fun w => ⟨_,w.val.property,(hbb _).mp w.property⟩,
       fun w => ⟨⟨_,w.property.1⟩,(hbb _).mpr w.property.2⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e,Nat.card_congr e']
    exact h
  · push Not at hz
    obtain ⟨x,hx,hne⟩ := hz
    have : IsEmpty {w : D.W // Regular (Q := Q) (w.val * F.lattice)} := by
      constructor
      intro w
      apply hne
      apply w.property
      change w.val.val (θ x) = x
      rw [hx.1,D.central_fixed hx.2 w.val.property]
    have : IsEmpty {w : D.fixed F.lattice // FixedRegular (Q := Q) F.lattice w.val} :=
      ⟨fun w => hne (w.property x hx.1 (D.central_fixed hx.2 w.val.property.1))⟩
    simp

end Data
end Langlands.Stabilization.StandardModel.ChartWeyl
