import Langlands.Stabilization.Spectral.Theorem.Propagation
import Langlands.Stabilization.Spectral.SharpFamilyProof
import Langlands.Stabilization.Spectral.AdelicDiscreteDecompositionProof

/-! # Separating the trace at fixed infinitesimal character from orbital densities -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp
open Langlands.Stabilization.Ordinary.Spectral

universe v w v' w' u t z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {g : Y → D.Test} {allowed : Set Y}
  {U : Submodule ℂ Y} {a : I → ℂ} {ν : CanonicalInfinitesimalCharacter F G D.smooth}

/-- Form the finite evaluation expansion at fixed types and apply torus separation. -/
theorem ProperSlice.vanish (P : ProperSlice S g allowed U) (ha : S.FiniteAtTypes a)
    (L : Y →ₗ[ℂ] ℂ) (hl : ∀ y, L y = S.traceAt a ν (g y))
    (hz : ∀ y ∈ allowed, L y = 0) : U ≤ LinearMap.ker L := by
  let s := (ha ν P.types).toFinset
  let R := Σ i : ↥s, Fin (P.n i.val)
  let points : R → P.X := fun r => P.point r.1.val r.2
  let coeff : R → ℂ := fun r => S.infinitesimalPart a ν r.1.val * P.weight r.1.val r.2
  have disc (y : U) : (L.comp U.subtype) y = ∑ r : R, coeff r * P.φ y (points r) := by
    have hsum : S.traceAt a ν (g y) =
        ∑ i ∈ s, S.infinitesimalPart a ν i * (S.rep i).character (g y) := by
      apply tsum_eq_sum
      intro i hi
      by_contra hn
      obtain ⟨hi', hχ⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨he, hia⟩ := S.infinitesimalPart_ne_zero.mp hi'
      exact hi ((ha ν P.types).mem_toFinset.mpr ⟨hia, he, _, P.contains y, hχ⟩)
    change L y.val = _
    rw [hl, hsum, Fintype.sum_sigma, ← Finset.sum_attach s]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P.discrete i.val y, Finset.mul_sum, coeff, points, mul_assoc]
  have hz' (y : U) (hy : ∀ j, P.orbital j y = 0) : (L.comp U.subtype) y = 0 :=
    hz _ (P.detect y hy)
  intro y hy
  exact vanishes_on_slice P.transform points coeff disc P.W P.χ P.algebra P.affine
    P.regularChar P.regularInv P.multiplier hz' ⟨y, hy⟩

/-- Pass to the sum of all the proper subspaces for the same local variable. -/
theorem proper_span (ha : S.FiniteAtTypes a) (L : Y →ₗ[ℂ] ℂ)
    (hl : ∀ y, L y = S.traceAt a ν (g y)) (hz : ∀ y ∈ allowed, L y = 0) :
    sSup {U | Nonempty (ProperSlice S g allowed U)} ≤ LinearMap.ker L := by
  apply sSup_le
  rintro U ⟨P⟩
  exact P.vanish ha L hl hz

theorem propagation : PropagationStatement.{v,w,v',w',u,t,z} := by
  intro F _ _ G _ _ _ D K ram I S A M _ _ T B E ν H R N d hd hE ht V hr hV allowed W hc hrst
    p hp hm f hf g hg
  let V' := insert p V
  let q : ↥(places V') := ⟨.inr p, hm⟩
  have hs : V ⊆ V' := Finset.subset_insert _ _
  have hr' := hr.trans hs
  have hu : A.Large (places V') := A.large_mono (Finset.disjSum_mono Finset.Subset.rfl hs) hV
  let l : M →ₗ[ℂ] ℂ := T.trace - ∑ j ∈ E.E V', E.weight j • H.form j
  let L := l.comp ((B.tensor (places V')).toLinearMap f q)
  have hb := (adelicDiscreteDecomposition E N hE).1
  have ha := S.isSemiFinite_sub hd hb
  have val (k : A.Factors (places V')) (x : D.Test) (hx : Represents K V' k x) :
      l (B.tensor (places V') k) = S.traceAt d ν x - S.traceAt E.coefficients ν x := by
    have eq := (sharpFamily H N hE hr' (Finset.Subset.refl _) hu k).1 x hx
    rw [← eq, ← ht, R.assembles V' hr' k x hx]
    simp only [l, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Family.value]
  let lift := fun y : A.Factor (.inr p) => R.lift V' hr' (Function.update f q y)
  have hl (y : A.Factor (.inr p)) : L y = S.traceAt (d - E.coefficients) ν (lift y) := by
    rw [S.traceAt_sub hd.finite_at_types hb.finite_at_types]
    exact val _ _ (R.represents V' hr' (Function.update f q y))
  have hz (y : A.Factor (.inr p)) (hy : y ∈ allowed p) : L y = 0 := by
    rw [hl, S.traceAt_sub hd.finite_at_types hb.finite_at_types, sub_eq_zero]
    exact hrst p hp hm (Function.update f q y) (by simpa [q] using hy) _ (R.represents V' hr' _)
  have hzero : L (f q) = 0 := proper_span ha.finite_at_types L hl hz (hc p hp hm f hf)
  change l (B.tensor (places V') (Function.update f q (f q))) = 0 at hzero
  rw [Function.update_eq_self, val f g hg] at hzero
  exact sub_eq_zero.mp hzero

end Langlands.Stabilization.Spectral.Theorem
