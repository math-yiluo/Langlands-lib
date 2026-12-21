import Langlands.Stabilization.TwistedElliptic.AdelicAbelianization
import Langlands.GroupScheme.KottwitzSignProductFormulaStatement
import Langlands.Global.AdelicGroupLocalPoints

/-! # Kottwitz signs at the endpoints of stable adelic transporters -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison

universe u

namespace OrbitalSign

section Local

variable {K : Type u} [Field K] [CharZero K] {H : GroupScheme (Spec (CommRingCat.of K))}
  (a : H ≅ H) (y : rationalPoints H)

/-- Neutral component of the full twisted centralizer over the local field. -/
abbrev neutral (hH : IsConnectedReductive H) :=
  identityComponent (full hH a y).group

/-- Nonarchimedean sign by the split rank difference. -/
def HasFiniteSign (e : ℤˣ) : Prop :=
  ∃ hH : IsConnectedReductive H, IsQuasiSemisimple a y ∧
    IsConnectedReductive (neutral a y hH) ∧
    ∃ q : QuasiSplitInnerForm (neutral a y hH), e = kottwitzRankSign q

/-- Real sign by half the difference of the positive Killing indices. -/
def HasRealSign (φ : K ≃+* ℝ) (e : ℤˣ) : Prop :=
  ∃ hH : IsConnectedReductive H, IsQuasiSemisimple a y ∧
    ∃ (h : IsConnectedReductive (neutral a y hH)) (q : QuasiSplitInnerForm (neutral a y hH))
      (hq : IsAffineHom q.model.X.hom),
      letI := h.isAffineHom
      letI := hq
      e = (-1) ^ (((killingPositiveIndex q.model K φ.toRingHom : ℤ) -
        (killingPositiveIndex (neutral a y hH) K φ.toRingHom : ℤ)) / 2)

end Local

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (θ : G ≅ G) (δ : AdelicGroupPoints F G)

def finite (v : Global.FinitePlace F) (e : ℤˣ) : Prop :=
  letI : CharZero (FiniteCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
  HasFiniteSign ((GroupScheme.baseChange (baseMap F (FiniteCompletion F v))).mapIso θ)
    ((baseChangeCoeffEquiv F (FiniteCompletion F v) G).symm
      (AdelicGroupPoints.atFinitePlace F G v δ)) e

def real (w : {w : NumberField.InfinitePlace F // w.IsReal}) (e : ℤˣ) : Prop :=
  letI : CharZero w.val.Completion :=
    charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
  HasRealSign ((GroupScheme.baseChange (baseMap F w.val.Completion)).mapIso θ)
    ((baseChangeCoeffEquiv F w.val.Completion G).symm
      (AdelicGroupPoints.atInfinitePlace F G w.val δ))
    (InfinitePlace.Completion.ringEquivRealOfIsReal w.property) e

open Classical in
/-- Product of local signs, with complex places contributing one. -/
def HasSign (e : ℤˣ) : Prop :=
  ∃ (a : Global.FinitePlace F → ℤˣ) (b : {w : NumberField.InfinitePlace F // w.IsReal} → ℤˣ),
    (∀ v, finite θ δ v (a v)) ∧ (∀ w, real θ δ w (b w)) ∧
    {v | a v ≠ 1}.Finite ∧ e = (∏ᶠ v, a v) * ∏ w, b w

open Classical in
def value : ℤˣ := if h : ∃ e, HasSign θ δ e then h.choose else 1

theorem value_spec (h : ∃ e, HasSign θ δ e) : HasSign θ δ (value θ δ) := by
  rw [value, dite_eq_left h]
  exact h.choose_spec

theorem value_eq {e : ℤˣ} (h : ∃! t, HasSign θ δ t) (he : HasSign θ δ e) : value θ δ = e :=
  h.unique (value_spec θ δ h.exists) he

end OrbitalSign

open OrbitalSign

/-- Existence, invariance and rational reciprocity for the signs in V.2. -/
def OrbitalSignStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    (∃! e, HasSign θ (adelicPoint p) e) ∧ HasSign θ (adelicPoint p) 1 ∧
    ∀ (c : AdelicCoset (stableι hG θ p)) (δ : AdelicGroupPoints F G), c.HasEndpoint θ p δ →
      (∃! e, HasSign θ δ e) ∧
      ∀ (g : AdelicGroupPoints F G) (c' : AdelicCoset (stableι hG θ p))
        (δ' : AdelicGroupPoints F G), c.IsTranslate g c' → c'.HasEndpoint θ p δ' →
          value θ δ = value θ δ'

end Langlands.Stabilization.TwistedElliptic
