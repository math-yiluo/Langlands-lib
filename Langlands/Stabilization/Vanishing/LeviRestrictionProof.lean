import Langlands.Stabilization.Vanishing.LeviRestriction

/-! # Local support and linearity of the constant term -/

noncomputable section
open Langlands.Global Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {L : LeviRows S V} {A B : Ambient S ζ}

namespace Restriction

variable (X : Restriction L A) (J : SourceTests S ζ V)

theorem support (q : L.Row) (p : LeviRows.Points S V) :
    X.factor q p ≠ 0 ↔ L.Matches q p := by
  rw [factor, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, mul_ne_zero_iff]
  refine forall_congr' fun i => ?_
  rw [and_iff_right (X.correction q i).ne_zero]
  exact ((A.data.factors i.val).support ((X i).row (q i)) (p i)).trans ((X i).image (q i) (p i))

theorem factor_eq (q : L.Row) (p : LeviRows.Points S V) (h : L.Matches q p) :
    X.factor q p = (modified A.data (X.pairs q p h) (X.correction q)).val := by
  exact (map_prod (Units.coeHom ℂ)
    (fun i : V => X.correction q i * A.data.value i.val (X.pairs q p h i)) Finset.univ).symm

theorem corresponds (hd : ∀ i, (L.atPlace i).Descent) (f : J.Test)
    (hf : X.transfer J f ≠ 0) : L.Corresponds := by
  have hex : ∃ q p, X.factor q p ≠ 0 := by
    by_contra! h
    apply hf
    funext q
    simp [transfer, h]
  obtain ⟨q, p, hp⟩ := hex
  intro i
  obtain ⟨y, _, hreg, hm⟩ := (X.support q p).mp hp i
  exact hd i y hreg (p i) hm

theorem transfer_eq (Y : Restriction L B) (c : ℂ)
    (h : ∀ q p, Y.factor q p = c * X.factor q p) :
    Y.transfer J = c • X.transfer J := by
  apply LinearMap.ext
  intro f
  funext q
  simp only [transfer, LinearMap.pi_apply, LinearMap.smul_apply, Pi.smul_apply,
    LinearMap.sum_apply, h, Finset.smul_sum, mul_smul]

end Restriction

theorem leviRestriction (J : SourceTests S ζ V) (L : LeviRows S V)
    (hd : ∀ i, (L.atPlace i).Descent) {A : Ambient S ζ} (X : Restriction L A) :
    LeviRestrictionStatement J L hd X := by
  refine ⟨X.support, X.factor_eq, X.corresponds J hd, fun _ Y c h => ?_⟩
  have e := X.transfer_eq J Y c h
  refine ⟨e, fun W d f hx hy => ?_⟩
  have hw : (⟨Y.transfer J f, hy⟩ : W) = c • (⟨X.transfer J f, hx⟩ : W) := by
    apply Subtype.ext
    exact DFunLike.congr_fun e f
  rw [hw, map_smul, smul_eq_mul]

end Langlands.Stabilization.Vanishing
