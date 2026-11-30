import Langlands.TraceFormula.WeilAdelicLocalCoordinates
import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof
import Langlands.TraceFormula.SplitUpperPlaceCoordinates
import Langlands.TraceFormula.FinitePlaceOrbitIsolation
import Langlands.TraceFormula.WeilRadicalVanishing
import Langlands.BaseChange.CuspFormFieldTransport
import Langlands.BaseChange.SplitMatchingChart
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.Global.AdelicLocalInclusion

/-! # A cuspidal split factor gives adelic radical vanishing -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField BigOperators

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupAutomorphism
open scoped FiniteExtension InfiniteExtension NumberField.LiesOver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

local notation "W" => cyclicWeilGroup K L n
local notation "WA" => AdelicGroupPoints K W
local notation "Φ" => cyclicWeilAdelicMap K L n

private local instance (F : Type u) [Field F] (r : ℕ) :
    IsAffine (cyclicBaseGroup F r).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin r) (CommRingCat.of F)

private local instance (F : Type u) [Field F] (r : ℕ) :
    Smooth (cyclicBaseGroup F r).X.hom :=
  GeneralLinear.smoothStatement (Fin r) (CommRingCat.of F)

variable (v : FinitePlace K) (m : ℕ)

local notation "Kᵥ" => v.adicCompletion K
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "WV" => PlaceGroupPoints K W (Sum.inr v)
local notation "GV" => Langlands.GeneralLinear n Kᵥ
local notation "V" => FinitePlacesAbove L v
local notation "GS" => (Fin (m + 1) → GV)

private local instance : Algebra Kᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- Matrix coordinates at a split place of the actual Weil restriction. -/
def splitWeilLocalCoordinates (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ)) :
    WV ≃* (Fin (m + 1) → GV) :=
  (localPointsEquiv K L n (.inr v)).trans
    ((localSplitGLEquiv K L v m n cSplit).trans (splitGLCoordinates Kᵥ n (m + 1)).toMulEquiv)

private theorem splitWeilLocalCoordinates_projection
    (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ))
    (index : V ≃ Fin (m + 1)) (completion : ∀ q : V, Kᵥ ≃ₐ[Kᵥ] q.1.adicCompletion L)
    (hCompletion : ∀ q, Continuous (completion q) ∧ Continuous (completion q).symm)
    (hProjection : ∀ (a : Eᵥ) q, finiteTensorMap (L := L) v a q = completion q (cSplit a (index q)))
    (q : V) (x : WA) :
    FiniteAdelicGL.localProjection L n q.1 (AdelicGL.finite L n (Φ x)) =
      generalLinearRingEquiv (completion q).toRingEquiv (hCompletion q).1 (hCompletion q).2
        (splitWeilLocalCoordinates K L n v m cSplit (atPlace K W (.inr v) x) (index q)) := by
  rw [cyclicWeilAdelicMap_finiteProjection]
  let y := localPointsEquiv K L n (.inr v) (atPlace K W (.inr v) x)
  change Matrix.GeneralLinearGroup.map _ y = generalLinearRingEquiv _ _ _
    (splitGLCoordinates Kᵥ n (m + 1) (localSplitGLEquiv K L v m n cSplit y) (index q))
  rw [splitGLCoordinates_apply]
  apply Units.ext
  apply Matrix.ext
  intro a b
  exact hProjection (y a b) q

/-- At the upper place labeled zero, the adelic norm is the ordered product of
the split coordinates, carried to the upper completion. -/
theorem splitWeilNormProjection (σ : L ≃ₐ[K] L) (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ))
    (hSplit : ∀ z, cSplit (localGalois K L σ (.inr v) z) =
      splitCyclicShift Kᵥ (m + 1) (cSplit z)) :
    ∃ (q : V) (e : Kᵥ ≃+* q.1.adicCompletion L) (he : Continuous e)
      (he' : Continuous e.symm), ∀ x : WA,
        let N := ((List.range (m + 1)).map fun k =>
          adelicAut K (unitGaloisAut K L (cyclicBaseGroup K n) σ ^ k) x).prod
        FiniteAdelicGL.localProjection L n q.1 (AdelicGL.finite L n (Φ N)) =
          generalLinearRingEquiv e he he'
            (List.ofFn (splitWeilLocalCoordinates K L n v m cSplit (atPlace K W (.inr v) x))).prod := by
  obtain ⟨index, completion, _, hCompletion, hProjection⟩ :=
    splitUpperPlaceCoordinates K L v (m + 1) cSplit
  let q := index.symm 0
  refine ⟨q, (completion q).toRingEquiv, (hCompletion q).1, (hCompletion q).2, fun x => ?_⟩
  let S := splitCyclicShift Kᵥ (m + 1)
  let D := localGalois K L σ (.inr v)
  let B := localSplitGLEquiv K L v m n cSplit
  let y := localPointsEquiv K L n (.inr v) (atPlace K W (.inr v) x)
  have hPow (k : ℕ) (a : Eᵥ) : cSplit ((D ^ k) a) = (S ^ k) (cSplit a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, hSplit, ih, pow_succ', AlgEquiv.mul_apply]
  have hNorm : B (cyclicNorm D (m + 1) y) = cyclicNorm S (m + 1) (B y) := by
    rw [cyclicNorm, cyclicNorm, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact hPow k (y a b)
  dsimp only
  rw [splitWeilLocalCoordinates_projection K L n v m cSplit index completion hCompletion hProjection q]
  change generalLinearRingEquiv _ _ _
      (splitGLCoordinates Kᵥ n (m + 1) (B (localPointsEquiv K L n (.inr v) _)) (index (index.symm 0))) =
    generalLinearRingEquiv _ _ _ (List.ofFn (splitGLCoordinates Kᵥ n (m + 1) (B y))).prod
  rw [localPointsEquiv_atPlace_norm, Equiv.apply_symm_apply, hNorm, splitGLCoordinates_norm_zero]

/-- Inserting one split coordinate on the base group agrees with insertion at the
corresponding finite place of the upper field. -/
theorem splitWeilLocalInsertion (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ)) (i : Fin (m + 1)) :
    ∃ (q : V) (e : q.1.adicCompletion L ≃+* Kᵥ) (he : Continuous e) (he' : Continuous e.symm),
      ∀ z : Langlands.GeneralLinear n (FiniteCompletion L q.1),
        Φ (ofPlace K W (.inr v) ((splitWeilLocalCoordinates K L n v m cSplit).symm
          (Function.update (1 : GS) i (generalLinearRingEquiv e he he' z)))) =
          AdelicGL.ofFinite L n (FiniteAdelicGL.localInclusion L n q.1 z) := by
  classical
  obtain ⟨index, completion, _, hCompletion, hProjection⟩ :=
    splitUpperPlaceCoordinates K L v (m + 1) cSplit
  let q := index.symm i
  let κ := splitWeilLocalCoordinates K L n v m cSplit
  let e₀ := generalLinearRingEquiv (n := n) (completion q).toRingEquiv
    (hCompletion q).1 (hCompletion q).2
  refine ⟨q, (completion q).symm.toRingEquiv, (hCompletion q).2, (hCompletion q).1, fun z => ?_⟩
  let y := κ.symm (Function.update (1 : GS) i (e₀.symm z))
  let x := ofPlace K W (.inr v) y
  change Φ x = _
  have hxLocal : κ (atPlace K W (.inr v) x) = Function.update (1 : GS) i (e₀.symm z) := by
    rw [show atPlace K W (.inr v) x = y from atPlace_ofPlace_same K W (.inr v) y]
    exact κ.apply_symm_apply _
  apply (AdelicGL.split L n).injective
  apply Prod.ext
  · change AdelicGL.infinite L n (Φ x) = AdelicGL.infinite L n (AdelicGL.ofFinite L n _)
    rw [AdelicGL.infinite_ofFinite]
    apply Units.ext
    apply Matrix.ext
    intro a b
    funext w
    let w₀ := w.comap (algebraMap K L)
    let w' : InfinitePlacesAbove L w₀ := ⟨w, ⟨rfl⟩⟩
    have h := cyclicWeilAdelicMap_infiniteProjection K L n w₀ w' x
    rw [show atPlace K W (.inl w₀) x = 1 from atPlace_ofPlace_of_ne K W (.inr v) (.inl w₀)
      (by simp) y, map_one, map_one] at h
    have hEntry := congrArg (fun g : Langlands.GeneralLinear n w.Completion => g a b) h
    by_cases hab : a = b
    · simp only [Units.val_one, Matrix.one_apply, ite_eq_left hab] at hEntry ⊢
      exact hEntry
    · simp only [Units.val_one, Matrix.one_apply, ite_eq_right hab] at hEntry ⊢
      exact hEntry
  · change AdelicGL.finite L n (Φ x) = AdelicGL.finite L n (AdelicGL.ofFinite L n _)
    rw [AdelicGL.finite_ofFinite]
    apply FiniteAdelicGL.ext_localProjection L n
    intro r
    by_cases hrq : r = q.1
    · subst r
      rw [FiniteAdelicGL.localProjection_localInclusion,
        splitWeilLocalCoordinates_projection K L n v m cSplit index completion hCompletion hProjection q,
        hxLocal]
      change e₀ (Function.update (1 : GS) i (e₀.symm z) (index (index.symm i))) = z
      rw [Equiv.apply_symm_apply, Function.update_self, ContinuousMulEquiv.apply_symm_apply]
    · rw [FiniteAdelicGL.localProjection_localInclusion_of_ne L n q.1 r hrq]
      by_cases hr : r.under (𝓞 K) = v
      · let r' : V := ⟨r, by rw [← hr]; exact liesOver_under r⟩
        have hir : index r' ≠ i := fun h =>
          hrq (congrArg Subtype.val (index.injective (h.trans (index.apply_symm_apply i).symm)))
        change FiniteAdelicGL.localProjection L n r'.1 (AdelicGL.finite L n (Φ x)) = _
        rw [splitWeilLocalCoordinates_projection K L n v m cSplit index completion hCompletion hProjection,
          hxLocal, Function.update_of_ne hir, Pi.one_apply, map_one]
      · let r₀ := r.under (𝓞 K)
        let r' : FinitePlacesAbove L r₀ := ⟨r, liesOver_under r⟩
        change FiniteAdelicGL.localProjection L n r'.1 (AdelicGL.finite L n (Φ x)) = _
        rw [cyclicWeilAdelicMap_finiteProjection K L n r₀ r',
          show atPlace K W (.inr r₀) x = 1 from
            atPlace_ofPlace_of_ne K W (.inr v) (.inr r₀) (Sum.inr_injective.ne hr) y,
          map_one, map_one]

/-- All translates of the slice at the chosen upper place have vanishing constant terms. -/
theorem splitWeilUpperCuspidalSlice (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ))
    (f : AdelicGL L n → ℂ) (ψ : Fin (m + 1) → GV → ℂ) (exterior : WA → ℂ)
    (i : Fin (m + 1)) :
    HasVanishingConstantTerms (ψ i) →
    (∀ x, f (Φ x) =
      (∏ j, ψ j (splitWeilLocalCoordinates K L n v m cSplit (atPlace K W (.inr v) x) j)) * exterior x) →
    (∀ (x : WA) (g : WV), exterior (x * ofPlace K W (.inr v) g) = exterior x) →
    ∃ q : V, ∀ x y : AdelicGL L n, HasVanishingConstantTerms
      (fun g : Langlands.GeneralLinear n (FiniteCompletion L q.1) =>
        f (x * AdelicGL.ofFinite L n (FiniteAdelicGL.localInclusion L n q.1 g) * y)) := by
  classical
  intro hi hTensor hExterior
  obtain ⟨q, a, ha, ha', hInsertion⟩ := splitWeilLocalInsertion K L n v m cSplit i
  obtain ⟨e, he⟩ := (generalLinearWeilAdelicTwist K L n).1
  change ⇑e = Φ at he
  let aGL := generalLinearRingEquiv (n := n) a ha ha'
  let incl := ofPlace K W (.inr v)
  let κ := splitWeilLocalCoordinates K L n v m cSplit
  let π (x : WA) := κ (atPlace K W (.inr v) x)
  refine ⟨q, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  let c := (∏ j ∈ Finset.univ.erase i, ψ j (π x j * π y j)) * exterior (x * y)
  have hTerm := cuspFormFieldTransport a ha ha' (fun z => ψ i (π x i * z * π y i))
    ((hi.comp_mul_right (π y i)).comp_mul_left (π x i))
  have hSlice : (fun g : Langlands.GeneralLinear n (FiniteCompletion L q.1) =>
      f (e x * AdelicGL.ofFinite L n (FiniteAdelicGL.localInclusion L n q.1 g) * e y)) =
      fun g => c * ψ i (π x i * aGL g * π y i) := by
    funext g
    let z := κ.symm (Function.update (1 : GS) i (aGL g))
    rw [← hInsertion g, ← congrFun he (incl z), ← map_mul, ← map_mul, congrFun he (x * incl z * y), hTensor]
    change (∏ j, ψ j (π (x * incl z * y) j)) * exterior (x * incl z * y) =
      c * ψ i (π x i * aGL g * π y i)
    have hExt : exterior (x * incl z * y) = exterior (x * y) := by
      have hmem : y⁻¹ * incl z * y ∈ incl.range := by
        rw [mem_range_ofPlace_iff]
        intro w hw
        simp only [incl, map_mul, map_inv, atPlace_ofPlace_of_ne K W (.inr v) w hw, mul_one, inv_mul_cancel]
      obtain ⟨b, hb⟩ := hmem
      rw [show x * incl z * y = x * y * incl b by rw [hb]; group, hExterior]
    have hCoord (j : Fin (m + 1)) : π (x * incl z * y) j =
        π x j * Function.update (1 : GS) i (aGL g) j * π y j := by
      simp only [π, map_mul, Pi.mul_apply, incl, atPlace_ofPlace_same, z, MulEquiv.apply_symm_apply]
    have hProd : (∏ j ∈ Finset.univ.erase i, ψ j (π (x * incl z * y) j)) =
        ∏ j ∈ Finset.univ.erase i, ψ j (π x j * π y j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hCoord, Function.update_of_ne (Finset.mem_erase.mp hj).1, Pi.one_apply, mul_one]
    rw [hExt, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hCoord i, Function.update_self, hProd]
    dsimp only [c]
    ring
  rw [hSlice]
  exact hTerm.const_mul c

/-- A tensor at a split base place with one cuspidal coordinate provides the
vanishing of every translated proper rational parabolic radical integral on the
Weil restriction. The exterior factor is independent of that base place. -/
def SplitWeilCuspidalFactorStatement (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ)) : Prop :=
  ∀ (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)
    (f : AdelicGL L n → ℂ) (ψ : Fin (m + 1) → GV → ℂ) (exterior : WA → ℂ),
    Continuous f → HasCompactSupport f →
    (∃ i, HasVanishingConstantTerms (ψ i)) →
    (∀ x, f (Φ x) =
      (∏ j, ψ j (splitWeilLocalCoordinates K L n v m cSplit (atPlace K W (.inr v) x) j)) * exterior x) →
    (∀ (x : WA) (g : WV), exterior (x * ofPlace K W (.inr v) g) = exterior x) →
    ∀ (Q : ProperRationalParabolic W) (x y : WA),
      ∫ z, f (Φ (x * (z : WA) * y)) ∂properParabolicHaarMeasure K W hPD hW Q = 0

theorem splitWeilCuspidalFactor (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ)) :
    SplitWeilCuspidalFactorStatement K L n v m cSplit := by
  intro hPD hW f ψ exterior hCont hCompact ⟨i, hi⟩ hTensor hExterior
  obtain ⟨q, hCuspidal⟩ :=
    splitWeilUpperCuspidalSlice K L n v m cSplit f ψ exterior i hi hTensor hExterior
  exact weilRadicalVanishing K L n hPD hW q.1 f hCont hCompact hCuspidal

end Langlands.TraceFormula
