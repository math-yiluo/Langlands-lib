import Langlands.Stabilization.Spectral.SharpQuotient
import Langlands.Stabilization.Spectral.SharpGlobalProof

/-! # Descent of sharp character ratios and their averages -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme

universe w

namespace Sharp.GlobalAction

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} (A : GlobalAction.{w} D) {V : Finset (Place F)}

theorem coordinates_surjective (V : Finset (Place F)) : Function.Surjective (A.coordinates V) := by
  intro q
  choose a ha using fun u : V => (A.action u).onto (q u)
  exact ⟨a, funext ha⟩

theorem coordinates_one (x : Displayed D V) : A.coordinates V x = 1 ↔
    ∀ u : V, x u ∈ (rational (D.localTwist u)).range := by
  rw [funext_iff]
  apply forall_congr'
  intro u
  rw [← (A.action u).kernel, MonoidHom.mem_ker]
  rfl

theorem class_surjective (V : Finset (Place F)) : Function.Surjective (A.classOf V) := by
  apply Function.Surjective.comp (QuotientGroup.mk'_surjective _)
  exact A.coordinates_surjective V

theorem class_one (x : Displayed D V) : A.classOf V x = 1 ↔ ∃ d : A.integralPoints V,
    ∀ u : V, x u * (A.diagAt V d u)⁻¹ ∈ (rational (D.localTwist u)).range := by
  change QuotientGroup.mk (A.coordinates V x) = (1 : A.HV V) ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (∃ d, A.coordinates V (A.diagAt V d) = A.coordinates V x) ↔ _
  apply exists_congr
  intro d
  rw [funext_iff]
  apply forall_congr'
  intro u
  rw [← (A.action u).kernel, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact eq_comm

theorem eval_restrict (χ : A.C V) (x : A.H) (hx : ∀ u ∉ V, x u ∈ A.K u) :
    χ.val x = A.evalAt χ (fun u => x u) := by
  refine A.integral_induction (U := V) (fun y => χ.val y = A.evalAt χ (fun u => y u))
    ?_ ?_ x hx
  · intro k hk
    rw [χ.property.2.2.2 k hk, show (fun u : V => k u) = (1 : Displayed D V) from
      funext fun u => hk.1 u u.property, map_one]
  · intro u hu a k hk
    change χ.val (A.single u a * k) =
      A.evalAt χ ((fun v : V => A.single u a v) * (fun v : V => k v) : Displayed D V)
    rw [map_mul, map_mul, hk]
    congr 1
    change χ.val (A.single u a) = ∏ v : V, A.component χ v (A.single u a v)
    rw [Finset.prod_eq_single_of_mem (⟨u, hu⟩ : V) (Finset.mem_univ _) ?_]
    · change χ.val (A.single u a) = A.component χ u (A.single u a u)
      rw [A.single_same]
      rfl
    · intro v _ hv
      rw [A.single_ne _ (fun h => hv (Subtype.ext h)), map_one]

theorem eval_diag (χ : A.C V) (d : A.integralPoints V) : A.evalAt χ (A.diagAt V d) = 1 :=
  (A.eval_restrict χ (A.diagonal d.val) d.property).symm.trans (χ.property.2.2.1 d.val)

theorem eval_image (χ : A.C V) (x : Displayed D V)
    (hx : ∀ u : V, x u ∈ (rational (D.localTwist u)).range) (ξ : A.C V) :
    A.evalAt χ x = A.evalAt ξ x := by
  apply Finset.prod_congr rfl
  intro u _
  obtain ⟨g, hg⟩ := hx u
  rw [← hg]
  exact DFunLike.congr_fun ((A.extends_omega χ u).trans (A.extends_omega ξ u).symm) g

theorem ratio_class (ξ χ : A.C V) (x y : Displayed D V) (he : A.classOf V x = A.classOf V y) :
    (A.evalAt ξ / A.evalAt χ) x = (A.evalAt ξ / A.evalAt χ) y := by
  have hone : A.classOf V (x * y⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
  obtain ⟨d, hd⟩ := (A.class_one _).mp hone
  have h := A.eval_image ξ ((x * y⁻¹) * (A.diagAt V d)⁻¹) hd χ
  rw [map_mul, map_inv, A.eval_diag, inv_one, mul_one,
    map_mul (A.evalAt χ), map_inv, A.eval_diag, inv_one, mul_one] at h
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, MonoidHom.div_apply, h, div_self']

theorem eval_injective (hv : A.Large V) : Function.Injective (A.evalAt (V := V)) := by
  intro χ ξ he
  apply A.unique_of_large Finset.Subset.rfl hv
  funext u
  apply MonoidHom.ext
  intro a
  have hi : ∀ v ∉ V, A.single u a v ∈ A.K v := by
    intro v h
    have hne : v ≠ (u : Place F) := by intro e; rw [e] at h; exact h u.property
    rw [A.single_ne _ hne]
    exact (A.K v).one_mem
  change χ.val (A.single u a) = ξ.val (A.single u a)
  rw [A.eval_restrict χ _ hi, A.eval_restrict ξ _ hi, he]

theorem mean_ratio (hv : A.Large V) (ξ χ : A.C V) (s : A.Lifts V) :
    A.mean V (fun h => ((A.evalAt ξ / A.evalAt χ) (s.val h) : ℂ)) =
      if χ = ξ then 1 else 0 := by
  let _ := Fintype.ofFinite (A.HV V)
  unfold mean
  by_cases h : χ = ξ
  · subst χ
    simp [inv_mul_cancel₀]
  rw [ite_eq_right h]
  let ρ := A.evalAt ξ / A.evalAt χ
  obtain ⟨a, ha⟩ : ∃ a, (ρ a : ℂ) ≠ 1 := by
    by_contra! h'
    apply h
    apply A.eval_injective hv
    apply MonoidHom.ext
    intro a
    have hρ : ρ a = 1 := Units.ext (h' a)
    exact (div_eq_one.mp hρ).symm
  let S := ∑ q, (ρ (s.val q) : ℂ)
  have hS : (ρ a : ℂ) * S = S := by
    unfold S
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (A.classOf V a)) _ _ ?_
    intro q
    rw [← Units.val_mul, ← map_mul]
    apply congrArg Units.val
    apply A.ratio_class ξ χ
    rw [map_mul, s.property q, s.property]
    rfl
  have hz : S = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ha)
    rw [sub_mul, hS, one_mul, sub_self]
  exact mul_eq_zero_of_right _ hz

theorem mean_comparison (f : Displayed D V → ℂ)
    (hf : ∀ x y, A.classOf V x = A.classOf V y → f x = f y)
    (s : A.PrintedLifts V) (t : A.Lifts V) :
    A.printedMean V (fun q => f (s.val q)) = A.mean V (fun h => f (t.val h)) := by
  let _ := Fintype.ofFinite (A.HV V)
  have left (q : A.LocalQuotient V) :
      ∑ h, f (s.val q * t.val h) = ∑ h, f (t.val h) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (A.classOf V (s.val q))) _ _ ?_
    intro h
    apply hf
    rw [map_mul, t.property h, t.property]
    rfl
  have right (h : A.HV V) :
      ∑ q, f (s.val q * t.val h) = ∑ q, f (s.val q) := by
    refine Fintype.sum_equiv (Equiv.mulRight (A.coordinates V (t.val h))) _ _ ?_
    intro q
    apply hf
    have he : A.coordinates V (s.val q * t.val h) =
        A.coordinates V (s.val (q * A.coordinates V (t.val h))) := by
      rw [map_mul, s.property q, s.property]
    exact congrArg (QuotientGroup.mk' ((A.coordinates V).comp (A.diagAt V)).range) he
  have eq := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun q h => f (s.val q * t.val h))
  simp only [left, right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at eq
  unfold printedMean mean
  have hq : (Fintype.card (A.LocalQuotient V) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (Fintype.card (A.HV V) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hq hh, mul_comm, eq.symm, mul_comm]

end Sharp.GlobalAction

theorem sharpQuotient : SharpQuotientStatement.{w} := by
  intro F _ _ G _ _ D A V
  exact ⟨inferInstance, A.class_surjective V, A.class_one, A.eval_diag, A.ratio_class,
    A.mean_ratio, A.coordinates_surjective V, A.coordinates_one, A.mean_comparison⟩

end Langlands.Stabilization.Spectral
