import Langlands.Stabilization.Spectral.SharpProjection
import Langlands.Stabilization.Spectral.SharpPointsProof
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Sharp projection by the character of the transfer factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer

universe u w

namespace Sharp

private theorem regular_ext {B C : Tests.{u,u}} {m : Matching B C} (hm : m.Determines)
    {x y : C.Q} (h : ∀ j : m.regular, C.eval j.val x = C.eval j.val y) : x = y := by
  obtain ⟨f, rfl⟩ := C.kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := C.kernel.mkQ_surjective y
  change C.classOf f = C.classOf g
  rw [← LinearMap.sub_mem_ker_iff, C.ker_classOf]
  apply hm
  intro j
  rw [map_sub, sub_eq_zero]
  exact h j

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {D : Diagram.{u,u,w}} {ω : rationalPoints G →* ℂˣ}
  {A : LocalAction θ D}

namespace LocalTransfer

variable (P : LocalTransfer A ω)

private theorem eval_row (e : D.E) (j : (P.m e).regular) (f : D.source.Q) :
    (D.stable (D.top e)).eval j.val (P.T f e) =
      ∑ i : ↥((P.m e).coeff j).support, (P.m e).coeff j i.val * D.source.eval i.val f := by
  obtain ⟨g, rfl⟩ := D.source.kernel.mkQ_surjective f
  refine (P.transfers e g j).trans ?_
  rw [Matching.row, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact (Finset.sum_attach ((P.m e).coeff j).support
    (fun i => (P.m e).coeff j i * D.source.orbital i g)).symm

theorem transfer_act (a : Points θ) (f : D.source.Q) (e : D.E) :
    P.T (A.act a f) e = ((P.omegaSharp e).val a : ℂ)⁻¹ • P.T f e := by
  symm
  apply (inv_smul_eq_iff₀ (Units.ne_zero _)).mpr
  symm
  apply regular_ext (P.determines e)
  intro j
  rw [map_smul, smul_eq_mul, P.eval_row, P.eval_row, Finset.mul_sum]
  obtain ⟨b, hb⟩ := P.transport e j a
  refine Fintype.sum_equiv b _ _ ?_
  intro i
  obtain ⟨q, g, hq, hg, he⟩ := hb i
  have hω : (P.omegaSharp e).val (rational θ g) = ω g :=
    DFunLike.congr_fun (P.omegaSharp e).property g
  rw [he, P.coeff e j i.val i.property, P.coeff e j (b i).val (b i).property,
    P.factor e j (rational θ g) q _ hg, P.factor e j a _ q hq, hω]
  ring

end LocalTransfer

namespace LocalAction

private theorem orthogonal (s : A.Representatives) (ξ χ : Extension θ ω) :
    (∑ q, (ξ.val (s.val q) : ℂ) * (χ.val (s.val q) : ℂ)⁻¹) =
      if χ = ξ then (Fintype.card A.Q : ℂ) else 0 := by
  by_cases h : χ = ξ
  · subst χ
    simp [mul_inv_cancel₀]
  rw [ite_eq_right h]
  let ρ := ξ.val / χ.val
  have hc (a b : Points θ) (hab : A.quotientMap a = A.quotientMap b) : ρ a = ρ b := by
    have hk : a * b⁻¹ ∈ A.quotientMap.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    rw [A.kernel] at hk
    obtain ⟨g, hg⟩ := hk
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← hg]
    change ξ.val.comp (rational θ) g / χ.val.comp (rational θ) g = 1
    rw [ξ.property, χ.property, div_self']
  obtain ⟨a, ha⟩ : ∃ a, (ρ a : ℂ) ≠ 1 := by
    by_contra! h'
    apply h
    apply Subtype.ext
    ext a
    have hρ : ρ a = 1 := Units.ext (h' a)
    exact congrArg Units.val (div_eq_one.mp hρ).symm
  let S := ∑ q, (ρ (s.val q) : ℂ)
  have hS : (ρ a : ℂ) * S = S := by
    unfold S
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (A.quotientMap a)) _ _ ?_
    intro q
    rw [← Units.val_mul, ← map_mul]
    apply congrArg Units.val
    apply hc
    rw [map_mul, s.property q, s.property]
    rfl
  have hz : S = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ha)
    rw [sub_mul, hS, one_mul, sub_self]
  simpa [S, ρ, div_eq_mul_inv] using hz

theorem fixed_unit [CharZero F] [IsAffine G.X.left]
    {K : Subgroup (rationalPoints G)} {Ksharp : Subgroup (Points θ)}
    {f : D.source.Q} (hf : A.IsUnit K f) (hK : Preserves K Ksharp)
    {a : Points θ} (ha : a ∈ Ksharp) : A.act a f = f := by
  obtain ⟨g, rfl, hg⟩ := hf
  obtain ⟨g', h', he⟩ := A.pullback a g
  rw [← he]
  apply congrArg D.source.classOf
  apply A.faithful
  funext p
  obtain ⟨q, hq, _⟩ := (sharpPoints θ).1 a p
  rw [h' _ _ hq, hg]
  simp only [Set.indicator, SetLike.mem_coe, hK a ha p q hq]

end LocalAction

namespace LocalTransfer

variable (P : LocalTransfer A ω) (s : A.Representatives) (f : D.source.Q)

theorem transfer_project (ξ : Extension θ ω) (e : D.E) :
    P.T (A.project s ξ f) e = if P.omegaSharp e = ξ then P.T f e else 0 := by
  have hn : (Fintype.card A.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [LocalAction.project, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
    P.transfer_act, smul_smul]
  rw [← Finset.sum_smul, LocalAction.orthogonal]
  split
  · exact inv_smul_smul₀ hn _
  · rw [zero_smul, smul_zero]

theorem sum_project : (∑ ξ ∈ P.characters, A.project s ξ f) = f := by
  apply P.separates
  funext e
  have he : P.omegaSharp e ∈ P.characters := by
    let _ := Fintype.ofFinite D.E
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  simp only [map_sum, Finset.sum_apply, P.transfer_project]
  simp [he]

include P in
theorem project_independent (ξ : Extension θ ω) (t : A.Representatives) :
    A.project s ξ f = A.project t ξ f := by
  apply P.separates
  funext e
  rw [P.transfer_project, P.transfer_project]

include P in
theorem act_project (ξ : Extension θ ω) (a : Points θ) :
    A.act a (A.project s ξ f) = (ξ.val a : ℂ)⁻¹ • A.project s ξ f := by
  apply P.separates
  funext e
  rw [P.transfer_act, map_smul, Pi.smul_apply, P.transfer_project]
  split
  · next h => rw [h]
  · simp

theorem project_ne_zero (ξ : Extension θ ω) (h : A.project s ξ f ≠ 0) :
    ∃ e, P.omegaSharp e = ξ ∧ P.T f e ≠ 0 := by
  by_contra! h'
  apply h
  apply P.separates
  funext e
  rw [P.transfer_project, map_zero]
  split
  · next he => exact h' e he
  · rfl

theorem unit_support [CharZero F] [IsAffine G.X.left]
    (ξ : Extension θ ω) (K : Subgroup (rationalPoints G)) (Ksharp : Subgroup (Points θ))
    (I : Subgroup P.W) (hf : A.IsUnit K f)
    (hK : LocalAction.Preserves K Ksharp ∨ P.UnitTransfer I Ksharp f)
    (h : A.project s ξ f ≠ 0) : Ksharp ≤ ξ.val.ker := by
  obtain ⟨e, rfl, he⟩ := P.project_ne_zero s f ξ h
  rcases hK with hK | ⟨hs, hu⟩
  · intro a ha
    have hc := P.transfer_act a f e
    rw [LocalAction.fixed_unit hf hK ha] at hc
    have hχ : ((P.omegaSharp e).val a : ℂ)⁻¹ = 1 :=
      smul_left_injective ℂ he (hc.symm.trans (one_smul ℂ _).symm)
    exact Units.ext (inv_eq_one.mp hχ)
  · exact hu e (Classical.byContradiction fun hn => he (hs e hn))

end LocalTransfer

end Sharp

open Sharp

theorem sharpProjection : SharpProjectionStatement.{u,w} := by
  intro F _ _ G _ θ D ω A P s f
  refine ⟨fun a => P.transfer_act a f, P.sum_project s f, ?_⟩
  intro ξ
  exact ⟨P.transfer_project s f ξ, P.project_independent s f ξ, P.act_project s f ξ,
    P.project_ne_zero s f ξ, fun K Ksharp I _ => P.unit_support s f ξ K Ksharp I⟩

end Langlands.Stabilization.Spectral
