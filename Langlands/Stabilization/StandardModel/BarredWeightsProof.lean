import Langlands.Stabilization.StandardModel.BarredWeights

/-! # Critical coefficients from actual component data -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Coefficient Endoscopy Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization MokComponents ParameterImage

universe u v i

variable {W : Type u} [Group W] {P : Type v} [Group P]

private theorem single_plane {L : MatrixLGroup W} {ψ : ParameterImage L P}
    {B : Barred ψ.centralizer (fixedG L.untwisted)} {I : Type i} [Fintype I] {S : Signs I}
    (M : PlaneBlocks S ψ) {d : Determinants S ψ} {ρ : S.raw →+ Additive ψ.Components}
    (hρ : ReadsDeterminants d ρ)
    (hell : ∀ a, (ρ a).toMul ∈ ψ.ellipticSet B ↔ ∀ k, S.mult k = 2 → a.val k = 1)
    (j : I) (hj : ∀ k, k = j) (hm : S.mult j = 2)
    (he : S.special = true → Even (S.dim j)) :
    Nat.card ψ.Components = 2 ∧ (∃! x, x ∈ ψ.ellipticSet B) ∧ Nat.card {k // S.mult k = 2} = 1 := by
  have active : S.Active j := ⟨(M.shape j).1, by rw [hm]; decide⟩
  have htwo : (2 : Bit) = 0 := by decide
  have hz : S.z j = 0 := by simp [Signs.z, active, hm, htwo]
  have make (b : Bit) : (fun _ : I => b) ∈ S.raw := by
    constructor
    · intro k hk; exact (hk ((hj k).symm ▸ active)).elim
    · intro h
      obtain ⟨m, hm'⟩ := he h
      change ∑ k, b * (S.dim k : Bit) = 0
      apply Finset.sum_eq_zero
      intro k _
      rw [hj k, hm', ← two_mul, Nat.cast_mul, Nat.cast_ofNat, htwo, zero_mul, mul_zero]
  let r (b : Bit) : S.raw := ⟨fun _ => b, make b⟩
  have rb : Function.Bijective r := by
    constructor
    · intro b c h; exact congrFun (congrArg Subtype.val h) j
    · intro a
      refine ⟨a.val j, Subtype.ext (funext fun k => ?_)⟩
      change a.val j = a.val k
      rw [hj k]
  have inj : Function.Injective ρ := by
    intro a b h
    obtain ⟨c, hc⟩ := (hρ.2.1 (a-b)).mp (by rw [map_sub, h, sub_self])
    apply sub_eq_zero.mp
    apply Subtype.ext
    funext k
    rw [hj k, hc j, hz, mul_zero]; rfl
  refine ⟨?_, ?_, ?_⟩
  · change Nat.card (Additive ψ.Components) = 2
    rw [← Nat.card_congr (Equiv.ofBijective ρ ⟨inj,hρ.1⟩),
        ← Nat.card_congr (Equiv.ofBijective r rb)]
    simp [Bit, Nat.card_eq_fintype_card]
  · refine ⟨(ρ (r 1)).toMul, (hell _).mpr (fun _ _ => rfl), ?_⟩
    intro x hx
    obtain ⟨a,ha⟩ := hρ.1 (Additive.ofMul x)
    have hx' : (ρ a).toMul = x := congrArg Additive.toMul ha
    rw [← hx', hell] at hx
    have har : a = r 1 := Subtype.ext (funext fun k => by rw [hj k]; exact hx j hm)
    rw [← hx', har]
  · have : Unique {k // S.mult k = 2} := ⟨⟨⟨j,hm⟩⟩, fun x => Subtype.ext (hj x.val)⟩
    exact Nat.card_unique

private theorem connected_subsingleton {L : MatrixLGroup W} (ψ : ParameterImage L P)
    (hc : neutral ψ.centralizer = ψ.centralizer) : Subsingleton ψ.Components := by
  have h (x : ψ.Components) : x = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective ψ.componentKernel x
    apply (QuotientGroup.eq_one_iff g).mpr
    apply (show Subgroup.connectedComponentOfOne ψ.centralizer ≤ ψ.componentKernel from le_sup_left)
    have hg : g.val ∈ neutral ψ.centralizer := hc.symm ▸ g.property
    obtain ⟨y,hy,he⟩ := hg
    exact (show y = g from Subtype.ext he) ▸ hy
  exact ⟨fun x y => (h x).trans (h y).symm⟩

private theorem inner_stabilizer [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (ψ : ParameterImage (datumLGroup D) P)
    (h : InnerLifts ψ) : outerStabilizer D ψ = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨g, rfl⟩
  apply Subgroup.mem_bot.mpr
  rcases h with ho|h
  · exact ho.elim _ _
  obtain ⟨y, hy, hcomm⟩ := h _ g.property
  let z : D.aut := ⟨g.val, g.property.1⟩
  apply (QuotientGroup.eq_one_iff z).mpr
  refine ⟨g.property.1, y, hy, ?_⟩
  intro x hx
  have he := Subgroup.mem_centralizer_iff.mp hcomm x hx
  calc
    g.val * x * g.val⁻¹ = y * ((y⁻¹ * g.val) * x) * g.val⁻¹ := by group
    _ = y * (x * (y⁻¹ * g.val)) * g.val⁻¹ := by rw [he]
    _ = y * x * y⁻¹ := by group

theorem barredWeights : BarredWeightsStatement.{u,v,i} := by
  intro coeff ker kappa h W _ _ F _ _ P _ L a D A hs ψ B
  have arithmetic := coeff ker kappa A hs
  have cancel : arthurCoefficient A * classicalConstant (outerStabilizer D ψ) ψ.Components =
      1 / (2 * Nat.card (outerStabilizer D ψ) * Nat.card ψ.Components) := by
    simpa [classicalConstant, Nat.card_congr (Equiv.ulift.{v} (α := ψ.Components))] using
      arithmetic.2.1 (outerStabilizer D ψ) (ULift.{v} ψ.Components)
  refine ⟨inner_stabilizer ψ, ?_, ?_⟩
  · intro plane critical signs torus blocks I _ S M
    obtain ⟨hf,d,rot,_⟩ := blocks ψ M
    obtain ⟨ρ,hρ,he⟩ := plane critical signs torus h ψ d
    obtain ⟨hell,hpsi,hlab⟩ := he B hf rot
    have ho := hs.outer
    have : Finite (Additive ψ.Components) := Finite.of_surjective ρ hρ.1
    have hfin : Finite ψ.Components := this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have h₁ := Nat.card_pos (α := outerStabilizer D ψ)
      have h₂ := Nat.card_pos (α := ψ.Components)
      positivity
    · intro x
      rw [cancel, (hpsi x).1]
      split <;> simp
    · intro mok weyl hout q r hq tag labels hd
      obtain ⟨loc,_,hset,hw⟩ := hlab mok weyl q r hq tag labels hd
      have ha := (arithmetic.2.2.2.2.2 hout).2 q r hq
      have hc : classicalConstant (outerStabilizer D ψ) ψ.Components = (Nat.card ψ.Components : ℚ)⁻¹ := by
        rw [classicalConstant, inner_stabilizer ψ (Or.inl hout)]
        simp [Nat.card_unique]
      intro x
      obtain ⟨z,rfl⟩ := loc.surjective x
      have hm : loc z ∈ ψ.ellipticSet B ↔ z ∈ ell1 q r := by
        rw [hset, Finset.mem_coe, Finset.mem_map]
        exact ⟨fun ⟨w,hw',hwz⟩ => loc.injective hwz ▸ hw', fun hz => ⟨z,hz,rfl⟩⟩
      rw [hc, mul_assoc, (hw z).2, ha, if_congr hm rfl rfl]
    · intro lifts j hj hm he
      obtain ⟨hcard,hunique,hq⟩ := single_plane M hρ hell j hj hm he
      refine ⟨hcard,hunique,?_⟩
      intro x
      rw [cancel, inner_stabilizer ψ lifts, hcard, (hpsi x).1, hq]
      split <;> norm_num [Nat.card_unique]
  · intro rank block lifts hc
    have hsub := connected_subsingleton ψ hc
    obtain ⟨hell,hv⟩ := rank.2 h ψ B block
    refine ⟨hsub,hell,?_⟩
    intro x
    rw [cancel, inner_stabilizer ψ lifts, (hv _).1, hell, ite_eq_left (Set.mem_univ _)]
    norm_num [Nat.card_unique]

end Langlands.Stabilization.StandardModel
