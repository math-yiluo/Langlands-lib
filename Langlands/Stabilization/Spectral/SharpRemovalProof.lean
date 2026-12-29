import Langlands.Stabilization.Spectral.SharpRemoval
import Langlands.Stabilization.Spectral.SharpAuxiliaryProof
import Langlands.Stabilization.Spectral.SharpDiscreteProof
import Langlands.Stabilization.Spectral.SharpFamilyProof
import Langlands.Stabilization.Spectral.AdelicDiscreteDecompositionProof

/-! # Proof of the comparison at fixed infinitesimal character -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability

universe v w v' w' u t z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {V : Finset (FinitePlace F)}

/-- At fixed types the trace at `ν` is a continuous linear functional of
finitely many character coordinates. -/
theorem PureDensity.traceAt_zero (hd : PureDensity A S V) {a : I → ℂ}
    (ha : S.FiniteAtTypes a) (ν : CanonicalInfinitesimalCharacter F G D.smooth)
    (hz : ∀ (f : A.Factors (places V)) g, Represents K V f g → S.traceAt a ν g = 0)
    (g : D.Test) (hg : IsUnitOff K.L V g.val) : S.traceAt a ν g = 0 := by
  obtain ⟨C, hc, hcl⟩ := hd g hg
  let s := (ha ν C).toFinset
  let L : (I → ℂ) →ₗ[ℂ] ℂ := ∑ i ∈ s, S.infinitesimalPart a ν i • LinearMap.proj i
  have eval (x : I → ℂ) : L x = ∑ i ∈ s, S.infinitesimalPart a ν i * x i := by
    simp [L]
  have agree (h : D.Test) (hh : C.Contains (K.full D).subtype h.val) :
      S.traceAt a ν h = L (fun i => (S.rep i).character h) := by
    rw [eval]
    apply tsum_eq_sum
    intro i hi
    by_contra hn
    obtain ⟨hi', hχ⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨he, hia⟩ := S.infinitesimalPart_ne_zero.mp hi'
    exact hi ((ha ν C).mem_toFinset.mpr ⟨hia, he, h, hh, hχ⟩)
  have cont : Continuous L := by
    simp_rw [show ⇑L = _ from funext eval]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have sub : Submodule.span ℂ (pureVectors A S V C) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, h, hr, hh, rfl⟩
    exact LinearMap.mem_ker.mpr ((agree h hh).symm.trans (hz f h hr))
  have closed : IsClosed (LinearMap.ker L : Set (I → ℂ)) := isClosed_eq cont continuous_const
  rw [agree g hc]
  exact LinearMap.mem_ker.mp (closure_minimal (SetLike.coe_subset_coe.mpr sub) closed hcl)

end Sharp

open Sharp

theorem sharpRemoval : SharpRemovalStatement.{v,w,v',w',u,t,z} := by
  intro F _ _ G _ _ _ D K ram I S A M _ _ T B E ν H R P N d hP hE ht V hr hV W ha hx
  have step (f : A.Factors (places V)) : R.disc P ν V hr f = H.value V f := by
    have h₁ := sharpDiscrete R P S N d ν hP ht hr (Finset.Subset.refl _) hV f
    have h₂ := sharpFamily H N hE hr (Finset.Subset.refl _) hV f
    rw [h₁.2.2.2.1 hV, h₂.2.2.2.2]
    apply tsum_congr
    intro χ
    obtain ⟨p, hp, hχ, hw⟩ := ha χ
    have hs : V ⊆ insert p V := Finset.subset_insert _ _
    have hu := A.large_mono (Finset.disjSum_mono Finset.Subset.rfl hs) hV
    have hm : (Sum.inr p : Place F) ∈ places (insert p V) := by simp [places]
    let y := B.globalProject χ (GlobalAction.enlarge B.unit (places (insert p V)) f)
    have hy := sharpAuxiliary R hr hs f χ p hp hm hχ (W p) hw
    have hg := R.represents (insert p V) (hr.trans hs) y
    have h₃ := sharpDiscrete R P S N d ν hP ht (hr.trans hs) (Finset.Subset.refl _) hu y
    have h₄ := sharpFamily H N hE (hr.trans hs) (Finset.Subset.refl _) hu y
    rw [(sharpDiscrete R P S N d ν hP ht hr hs hu f).2.2.2.2 hV χ,
      (sharpFamily H N hE hr hs hV f).2.2.2.1 χ]
    exact (h₃.1 _ hg).2.2.trans ((hx p hp hm y hy _ hg).trans (h₄.1 _ hg).symm)
  have pure (f : A.Factors (places V)) (g : D.Test) (hg : Represents K V f g) :
      S.traceAt d ν g = S.traceAt E.coefficients ν g := by
    have h₁ := (sharpDiscrete R P S N d ν hP ht hr (Finset.Subset.refl _) hV f).1 g hg
    have h₂ := (sharpFamily H N hE hr (Finset.Subset.refl _) hV f).1 g hg
    exact h₁.2.2.symm.trans ((step f).trans h₂)
  refine ⟨fun f => ⟨step f, pure f⟩, ?_⟩
  intro hd g hg
  have hb := (adelicDiscreteDecomposition E N hE).1
  have hsub := S.traceAt_sub hP.1.finite_at_types hb.finite_at_types ν
  rw [← sub_eq_zero, ← hsub]
  apply hd.traceAt_zero (S.isSemiFinite_sub hP.1 hb).finite_at_types ν _ g hg
  intro f h hh
  rw [hsub, pure f h hh, sub_self]

end Langlands.Stabilization.Spectral
