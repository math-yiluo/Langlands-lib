import Langlands.WeilDeligne.SpecialBlocks
import Langlands.WeilDeligne.DirectSum
import Langlands.Weil.Representation.Restriction

/-! # Restriction of Weil–Deligne pairs along character-preserving endomorphisms -/

noncomputable section

universe uK uG uV uW

namespace Langlands.WeilDeligneRepresentation

variable {K : Type uK} [Field K] {G : Type uG} [Group G] {ν : G →* Kˣ}

/-- Restriction of a Weil–Deligne pair along an endomorphism `α` of the group under which
the covariance character is invariant: the action becomes `g ↦ A(α g)`, the monodromy is
unchanged, and the character stays `ν`. -/
def restrictInvariant (α : G →* G) (hα : ∀ g, ν (α g) = ν g)
    (A : WeilDeligneRepresentation.{uK, uG, uV} K G ν) :
    WeilDeligneRepresentation.{uK, uG, uV} K G ν where
  toFiniteRepresentation := FiniteRepresentation.restrict α A.toFiniteRepresentation
  monodromy := A.monodromy
  nilpotent := A.nilpotent
  covariance g := by
    have h := A.covariance (α g)
    rw [show (α g)⁻¹ = α g⁻¹ from (map_inv α g).symm, hα] at h
    exact h

/-- Restriction carries equivalences of pairs to equivalences of pairs. -/
def restrictInvariantEquiv (α : G →* G) (hα : ∀ g, ν (α g) = ν g)
    {A : WeilDeligneRepresentation.{uK, uG, uV} K G ν}
    {B : WeilDeligneRepresentation.{uK, uG, uW} K G ν} (e : Equiv A B) :
    Equiv (restrictInvariant α hα A) (restrictInvariant α hα B) where
  representationEquiv := Representation.Equiv.mk e.representationEquiv.toLinearEquiv
    (fun g => e.representationEquiv.toIntertwiningMap.isIntertwining' (α g))
  comm_monodromy := e.comm_monodromy

/-- The coordinate representation `Sp(m)` depends on `g` only through `ν g`. -/
theorem Special.action_eq_of_eq (m : ℕ) {g h : G} (hgh : ν g = ν h) :
    Special.action ν m g = Special.action ν m h := by
  ext v j
  simp [Special.action_apply, hgh]

/-- A special block on the restricted Weil factor is the restriction of the special
block. -/
def blockRestrictInvariantEquiv (α : G →* G) (hα : ∀ g, ν (α g) = ν g)
    (B : FiniteRepresentation.{uK, uG, uV} K G) (m : ℕ) :
    Equiv (block ν (FiniteRepresentation.restrict α B) m)
      (restrictInvariant α hα (block ν B m)) where
  representationEquiv := Representation.Equiv.mk (LinearEquiv.refl K _) (fun g => by
    refine LinearMap.ext fun x => ?_
    exact LinearMap.congr_fun (congrArg (TensorProduct.map (B.representation (α g)))
      (Special.action_eq_of_eq m (hα g).symm)) x)
  comm_monodromy := rfl

/-- The direct sum of restrictions is the restriction of the direct sum. -/
def directSumRestrictInvariantEquiv (α : G →* G) (hα : ∀ g, ν (α g) = ν g) {ι : Type*}
    [Fintype ι] (X : ι → WeilDeligneRepresentation.{uK, uG, uV} K G ν) :
    Equiv (directSum fun i => restrictInvariant α hα (X i))
      (restrictInvariant α hα (directSum X)) where
  representationEquiv := Representation.Equiv.mk (LinearEquiv.refl K _) (fun _ => rfl)
  comm_monodromy := rfl

/-- The sum of special blocks on restricted Weil factors is the restriction of the sum of
the special blocks. -/
def directSumBlockRestrictInvariantEquiv (α : G →* G) (hα : ∀ g, ν (α g) = ν g) {r : ℕ}
    (B : Fin r → FiniteRepresentation.{uK, uG, uV} K G) (m : Fin r → ℕ) :
    Equiv (directSum fun i => block ν (FiniteRepresentation.restrict α (B i)) (m i))
      (restrictInvariant α hα (directSum fun i => block ν (B i) (m i))) :=
  (directSumEquiv fun i => blockRestrictInvariantEquiv α hα (B i) (m i)).trans
    (directSumRestrictInvariantEquiv α hα _)

end Langlands.WeilDeligneRepresentation
