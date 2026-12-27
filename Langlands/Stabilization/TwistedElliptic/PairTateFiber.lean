import Langlands.Stabilization.TwistedElliptic.PairTateChange

/-! # Fiber sums of two-cocycles under a finite quotient -/

noncomputable section

open CategoryTheory groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass.Tower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

variable {R G H : Type u} [CommRing R] [Group G] [Group H]
  (p : G →* H) (hp : Function.Surjective p) (A : Rep.{u} R G)

include hp in
/-- Trivialize a one-cocycle for the action on the quotient, using
vanishing on the stabilizer of the identity. -/
theorem correction_exists
    (hv : Subsingleton (groupCohomology (Rep.res p.ker.subtype A) 1))
    (D : G → H → A) (hD : ∀ g k h, D (g * k) h = A.ρ g (D k h) + D g (p k * h)) :
    ∃ r : H → A, ∀ g h, D g h + r (p g * h) = A.ρ g (r h) := by
  let z : cocycles₁ (Rep.res p.ker.subtype A) :=
    ⟨fun k => D k 1, (mem_cocycles₁_iff _).mpr fun k l => by
      change D (k.val * l.val) 1 = A.ρ k.val (D l.val 1) + D k.val 1
      rw [hD, show p l.val = 1 from l.property, one_mul]⟩
  obtain ⟨v, hv'⟩ := (H1π_eq_zero_iff z).mp (hv.elim _ _)
  have hz (k : p.ker) : A.ρ k.val v - v = D k.val 1 := congrFun hv' k
  choose j hj using hp
  let r (h : H) := A.ρ (j h) v - D (j h) 1
  have hr (g : G) : r (p g) = A.ρ g v - D g 1 := by
    let k : p.ker := ⟨(j (p g))⁻¹ * g, by rw [MonoidHom.mem_ker, map_mul, map_inv, hj, inv_mul_cancel]⟩
    have hk : j (p g) * k.val = g := mul_inv_cancel_left _ _
    have h := hD (j (p g)) k.val 1
    rw [hk, show p k.val = 1 from k.property, one_mul, ← hz, map_sub,
      ← LinearMap.comp_apply, ← Rep.ρ_mul, hk] at h
    unfold r
    rw [h]
    abel
  refine ⟨r, fun g h => ?_⟩
  obtain ⟨k, rfl⟩ := show ∃ k, p k = h from ⟨j h, hj h⟩
  rw [← map_mul, hr, hr, Rep.ρ_mul, LinearMap.comp_apply, hD, mul_one, map_sub]
  abel

variable [Fintype G] [DecidableEq H]

/-- Sum the upper cocycle over a fiber in its second argument. -/
def fiberSum (a : cocycles₂ A) (g : G) (h : H) : A :=
  ∑ t : {t : G // p t = h}, a (g,t.val)

/-- Left multiplication transports one restriction fiber onto another. -/
def translate (k : G) (h : H) : {t : G // p t = h} ≃ {t : G // p t = p k * h} where
  toFun t := ⟨k * t.val, by rw [map_mul, t.property]⟩
  invFun t := ⟨k⁻¹ * t.val, by rw [map_mul, map_inv, t.property, inv_mul_cancel_left]⟩
  left_inv t := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv t := Subtype.ext (mul_inv_cancel_left _ _)

include hp in
theorem fiberSum_cocycle (a : cocycles₂ A) (g k : G) (h : H) :
    A.ρ g (fiberSum p A a k h) - fiberSum p A a (g * k) h + fiberSum p A a g (p k * h) =
      Nat.card p.ker • a (g,k) := by
  have he : Fintype.card {t : G // p t = h} = Nat.card p.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hp h)
  unfold fiberSum
  rw [map_sum, ← Equiv.sum_comp (translate p k h) (fun t => a (g,t.val)),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← he, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact sub_eq_zero.mp ((mem_cocycles₂_def (A := A) a).mp a.property g k t.val)

variable (a : cocycles₂ A) (e : H × H → A) (b : G → A)
  (he : ∀ g k h, A.ρ g (e (p k,h)) - e (p (g * k),h) + e (p g,p k * h) = e (p g,p k))
  (hb : ∀ g k, Nat.card p.ker • a (g,k) + b (g * k) = b g + A.ρ g (b k) + e (p g,p k))

include hp he hb in
/-- A cochain comparing the sums over fibers with the lower cocycle. -/
theorem fiberSum_change (hv : Subsingleton (groupCohomology (Rep.res p.ker.subtype A) 1)) :
    ∃ r : H → A, ∀ g h, fiberSum p A a g h + r (p g * h) =
      b g + A.ρ g (r h) + e (p g,h) := by
  let D (g : G) (h : H) := fiberSum p A a g h - b g - e (p g,h)
  have hD (g k : G) (h : H) : D (g * k) h = A.ρ g (D k h) + D g (p k * h) := by
    have h₁ := fiberSum_cocycle p hp A a g k h
    have h₂ := he g k h
    have h₃ := hb g k
    rw [← h₁] at h₃
    rw [← h₂] at h₃
    unfold D
    rw [map_sub, map_sub, eq_sub_of_add_eq' h₃]
    abel
  obtain ⟨r, hr⟩ := correction_exists p hp A hv D hD
  refine ⟨r, fun g h => ?_⟩
  rw [← hr]
  unfold D
  abel

variable [Fintype H] (D : Rep.{u} R G) (x : D) (X : H → D)
  (hX : ∀ g, D.ρ g x = X (p g))

include hp hX in
omit [DecidableEq H] [Fintype G] [Fintype H] in
theorem orbit_action (g : G) (h : H) : D.ρ g (X h) = X (p g * h) := by
  obtain ⟨k, rfl⟩ := hp h
  rw [← hX, ← map_mul, ← hX, Rep.ρ_mul, LinearMap.comp_apply]

include hp hX in
omit [DecidableEq H] in
theorem orbit_norm : (∑ t : G, D.ρ t x) = Nat.card p.ker • ∑ h : H, X h := by
  classical
  rw [← Fintype.sum_fiberwise p (fun t => D.ρ t x), Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hh : Fintype.card {t : G // p t = h} = Nat.card p.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hp h)
  rw [← hh, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hX, t.property]

include hX in
theorem cochain_fiberSum (g : G) :
    Tate.normZeroCochain A D a x g =
      ∑ h : H, fiberSum p A a g h ⊗ₜ[R] X (p g * h) := by
  unfold Tate.normZeroCochain
  rw [← Fintype.sum_fiberwise p (fun t => a (g,t) ⊗ₜ[R] D.ρ (g * t) x)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [fiberSum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hX, map_mul, t.property]

include hp he hb hX in
omit [DecidableEq H] in
/-- In the tensor product the whole change of the Tate one-cochain
is accounted for by the lower norm and a coboundary. -/
theorem cochain_change (hv : Subsingleton (groupCohomology (Rep.res p.ker.subtype A) 1)) :
    ∃ w : A ⊗[R] D, ∀ g : G, Tate.normZeroCochain A D a x g + w =
      b g ⊗ₜ[R] (∑ h : H, X h) + (A ⊗ D).ρ g w +
        ∑ h : H, e (p g,h) ⊗ₜ[R] X (p g * h) := by
  classical
  obtain ⟨r, hr⟩ := fiberSum_change p hp A a e b he hb hv
  refine ⟨∑ h : H, r h ⊗ₜ[R] X h, fun g => ?_⟩
  have shift (f : H → A ⊗[R] D) : (∑ h : H, f (p g * h)) = ∑ h : H, f h :=
    Equiv.sum_comp (Equiv.mulLeft (p g)) f
  have shift' : (∑ h : H, X (p g * h)) = ∑ h : H, X h :=
    Equiv.sum_comp (Equiv.mulLeft (p g)) X
  rw [cochain_fiberSum p A a D x X hX, map_sum, ← shift (fun h => r h ⊗ₜ[R] X h),
    ← shift', TensorProduct.tmul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  have ht : (A ⊗ D).ρ g (r h ⊗ₜ[R] X h) = A.ρ g (r h) ⊗ₜ[R] X (p g * h) := by
    rw [← orbit_action p hp D x X hX]
    exact TensorProduct.map_tmul (A.ρ g) (D.ρ g) _ _
  rw [ht, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, hr]

end Langlands.Stabilization.TwistedElliptic.TorusClass.Tower
