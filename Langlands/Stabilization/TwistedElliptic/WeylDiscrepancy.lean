import Langlands.Stabilization.TwistedElliptic.EndoscopicWeyl

/-! # A twist-fixed normalizer class acts on the coinvariant torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

universe u

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {S : EndoscopicTorus L}

private theorem induced_equiv {A B : Type*} [CommGroup A] [CommGroup B]
    (p : A →* B) (hp : Function.Surjective p) (f : A ≃* A)
    (hf : ∀ t, p (f t) = 1 ↔ p t = 1) :
    ∃ r : B ≃* B, ∀ a, r (p a) = p (f a) := by
  let h := QuotientGroup.quotientKerEquivOfSurjective p hp
  let g := QuotientGroup.lift p.ker (p.comp f.toMonoidHom) (fun a ha => (hf a).mpr ha)
  let m := g.comp h.symm.toMonoidHom
  have hm (a : A) : m (p a) = p (f a) := by
    change g (h.symm (h (QuotientGroup.mk a))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hb : Function.Bijective m := by
    constructor
    · apply (injective_iff_map_eq_one m).2
      intro b hb
      obtain ⟨a, rfl⟩ := hp b
      rw [hm] at hb
      exact (hf a).mp hb
    · intro b
      obtain ⟨a, rfl⟩ := hp b
      exact ⟨p (f.symm a), by rw [hm, MulEquiv.apply_symm_apply]⟩
  exact ⟨MulEquiv.ofBijective m hb, hm⟩

private theorem conorm_kernel {f : S.Points ≃* S.Points} (hS : S.Geometric)
    (hf : ∀ a, f (S.twist a) = S.twist (f a)) (t : S.Points) :
    S.conorm t = 1 → S.conorm (f t) = 1 := by
  intro ht
  obtain ⟨a, ha⟩ := (S.conorm_one_iff hS _).mp ht
  rw [ha, map_mul, map_inv, hf, map_mul, map_inv, S.conorm_twist hS, mul_inv_cancel]

theorem carries_of_normalizer_class (hS : S.Geometric) {n : Geom L.group}
    (hn : ∀ z, n * z * n⁻¹ ∈ S.incl.range ↔ z ∈ S.incl.range)
    (hfix : n⁻¹ * geomAut L.twist n ∈ S.incl.range) :
    ∃ r : MulAut S.Target, S.Carries S n r := by
  have h (t : S.Points) : ∃ b, S.incl b = n * S.incl t * n⁻¹ :=
    (hn _).mpr ⟨t, rfl⟩
  choose f hf using h
  have hb : Function.Bijective f := by
    constructor
    · intro a b e
      have he := congrArg S.incl e
      rw [hf, hf] at he
      exact hS.1 (mul_left_cancel (mul_right_cancel he))
    · intro a
      have ha : n⁻¹ * S.incl a * n ∈ S.incl.range := (hn _).mp
        ⟨a, by group⟩
      obtain ⟨b, he⟩ := ha
      exact ⟨b, hS.1 (by rw [hf, he]; group)⟩
  let e : S.Points ≃* S.Points :=
    { Equiv.ofBijective f hb with
      map_mul' := by
        intro a b
        change f (a * b) = f a * f b
        apply hS.1
        rw [hf, map_mul, map_mul, hf, hf]
        group }
  have he (a) : S.incl (e a) = n * S.incl a * n⁻¹ := hf a
  have hθ (a) : e (S.twist a) = S.twist (e a) := by
    obtain ⟨b, hb'⟩ := hfix
    have hne : geomAut L.twist n = n * S.incl b := by rw [hb', mul_inv_cancel_left]
    apply hS.1
    rw [he, hS.2.2.1, hS.2.2.1, he, map_mul, map_mul, map_inv, hne, ← hS.2.2.1]
    have hc := congrArg S.incl (mul_comm b (S.twist a))
    rw [map_mul, map_mul] at hc
    rw [mul_assoc n (S.incl b), hc]
    group
  have hθ' (a) : e.symm (S.twist a) = S.twist (e.symm a) := by
    apply e.injective
    rw [MulEquiv.apply_symm_apply, hθ, MulEquiv.apply_symm_apply]
  obtain ⟨r, hr⟩ := induced_equiv S.conorm hS.2.2.2.2.1 e (fun t =>
    ⟨fun h => by simpa only [MulEquiv.symm_apply_apply] using
      conorm_kernel hS hθ' (e t) h, conorm_kernel hS hθ t⟩)
  refine ⟨r, fun a => ⟨e a, (he _).symm, ?_, hr a⟩, fun a => ⟨e.symm a, ?_, ?_, ?_⟩⟩
  · rw [← hθ, he]
  · rw [← MulEquiv.apply_symm_apply e a, he, MulEquiv.symm_apply_apply]
    group
  · rw [← hθ', ← MulEquiv.apply_symm_apply e (S.twist a), he, MulEquiv.symm_apply_apply]
    group
  · apply r.injective
    rw [MulEquiv.apply_symm_apply, hr, MulEquiv.apply_symm_apply]

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
