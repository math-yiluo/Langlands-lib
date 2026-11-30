import Langlands.TraceFormula.SplitWeilCuspidalFactor
import Langlands.TraceFormula.GlobalizationTensor
import Langlands.TraceFormula.FinitePlacePositiveTensor
import Langlands.TraceFormula.PositiveAverageOrbitSupport

/-! # Geometric conditions for restricted adelic tensors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj BigOperators

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus
open Langlands.BaseChange Langlands.JacquetLanglands
open AdelicGroupAutomorphism Langlands.Global.AdelicFunctoriality
open scoped FiniteExtension

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Factorization

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints K G

variable {s : Finset (Place K)} {U : (j : Place K) → Subgroup (PlaceGroupPoints K G j)}
  {loc : (j : Place K) → PlaceGroupPoints K G j → ℂ} {f : AdelicGroupPoints K G → ℂ}

/-- The factor at a retained place can be removed. The resulting exterior is constant
under insertions at that place between two adelic arguments. -/
theorem IsAdelicFactorization.exists_exterior (h : IsAdelicFactorization K s loc U f)
    {i : Place K} (hi : i ∈ s) : ∃ outside : A → ℂ,
      (∀ x, f x = loc i (atPlace K G i x) * outside x) ∧
      ∀ (x y : A) (z : PlaceGroupPoints K G i), outside (x * ofPlace K G i z * y) = outside (x * y) := by
  classical
  let S : Set A := {x | ∀ j ∉ s, atPlace K G j x ∈ U j}
  let outside (x : A) := ∏ j ∈ s.erase i, loc j (atPlace K G j x)
  refine ⟨S.indicator outside, fun x => ?_, fun x y z => ?_⟩
  · rw [h x]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact (Finset.mul_prod_erase s (fun j => loc j (atPlace K G j x)) hi).symm
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  · have hAt (j : Place K) (hj : j ≠ i) :
        atPlace K G j (x * ofPlace K G i z * y) = atPlace K G j (x * y) := by
      rw [map_mul, map_mul, atPlace_ofPlace_of_ne K G i j hj, mul_one, map_mul]
    have hMem : x * ofPlace K G i z * y ∈ S ↔ x * y ∈ S := by
      apply forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [hAt j (fun hji => hj (hji.symm ▸ hi))]
    by_cases hxy : x * y ∈ S
    · rw [Set.indicator_of_mem (hMem.mpr hxy), Set.indicator_of_mem hxy]
      apply Finset.prod_congr rfl
      intro j hj
      rw [hAt j (Finset.ne_of_mem_erase hj)]
    · rw [Set.indicator_of_notMem (hMem.not.mpr hxy), Set.indicator_of_notMem hxy]

/-- At a retained place, the closed support of the full tensor projects into
that of its local factor. -/
theorem IsAdelicFactorization.tsupport_atPlace (h : IsAdelicFactorization K s loc U f)
    {i : Place K} (hi : i ∈ s) {x : A} (hx : x ∈ tsupport f) :
    atPlace K G i x ∈ tsupport (loc i) := by
  obtain ⟨outside, hEq, _⟩ := h.exists_exterior K G hi
  apply closure_minimal _ ((isClosed_tsupport (loc i)).preimage (atPlace K G i).continuous) hx
  intro y hy
  apply subset_tsupport
  intro hz
  apply hy
  change loc i (atPlace K G i y) = 0 at hz
  rw [hEq, hz, zero_mul]

/-- A nonzero positive average has a nonzero value of the local factor at
any retained finite place. -/
theorem IsAdelicFactorization.positiveAverage_local_ne_zero [LocallyOfFiniteType G.X.hom]
    (h : IsAdelicFactorization K s loc U f) {v : FinitePlace K} (hv : (Sum.inr v : Place K) ∈ s)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) (ρ : Measure (intrinsicSubgroup K T)) {x : normOneSubgroup K G}
    (hx : normOnePositiveAverage K G T i ρ f x ≠ 0) : loc (.inr v) (atPlace K G (.inr v) x) ≠ 0 := by
  obtain ⟨outside, hEq, _⟩ := h.exists_exterior K G hv
  intro hZero
  apply hx
  have hZeroOnTorus : ∀ a : intrinsicSubgroup K T, f (positivePointMap K G T i a * x) = 0 := by
    intro a
    rw [hEq, atPlace_positivePointMap_mul K G T i hT, hZero, zero_mul]
  simp only [normOnePositiveAverage, hZeroOnTorus, integral_zero]

/-- Conjugation by a finite local insertion changes only that local tensor factor. -/
theorem IsAdelicFactorization.conjugate_atFinitePlace [DecidableEq (Place K)]
    (h : IsAdelicFactorization K s loc U f) {v : FinitePlace K} (hv : (Sum.inr v : Place K) ∈ s)
    (a : PlaceGroupPoints K G (.inr v)) :
    let z := finitePlacePointInclusion K G v a
    let loc' := Function.update loc (.inr v) (fun x => loc (.inr v) (a * x * a⁻¹))
    IsAdelicFactorization K s loc' U (fun x => f (z * x * z⁻¹)) := by
  intro z loc' x
  let C : Set A := {y | ∀ j ∉ s, atPlace K G j y ∈ U j}
  have hAt (j : Place K) (hj : j ≠ .inr v) :
      atPlace K G j (z * x * z⁻¹) = atPlace K G j x := by
    simp only [z, map_mul, map_inv, atPlace_finitePlacePointInclusion_of_ne K G v j hj,
      one_mul, inv_one, mul_one]
  have hMem : z * x * z⁻¹ ∈ C ↔ x ∈ C := by
    apply forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [hAt j (fun hEq => hj (hEq.symm ▸ hv))]
  change f (z * x * z⁻¹) = C.indicator (fun y => ∏ j ∈ s, loc' j (atPlace K G j y)) x
  rw [h]
  by_cases hx : x ∈ C
  · rw [Set.indicator_of_mem (hMem.mpr hx), Set.indicator_of_mem hx]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = .inr v
    · subst j
      simp only [loc', Function.update_self, z, map_mul, map_inv, atPlace_finitePlacePointInclusion]
    · rw [hAt j hj]
      simp only [loc', Function.update_of_ne hj]
  · rw [Set.indicator_of_notMem (hMem.not.mpr hx), Set.indicator_of_notMem hx]

section Conjugation

variable (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i) (v : FinitePlace K)

local notation "H" => normOneSubgroup K G
local notation "j" => finitePlacePointInclusion K G v
local notation "j₁" => normOneFinitePlaceInclusion K G v T i hi I e hc

/-- The finite insertion and its positive-torus correction have the same
conjugation action on the full adelic group. -/
theorem normOneFinitePlaceInclusion_conj (a : PlaceGroupPoints K G (.inr v)) (x : A) :
    (j₁ a : A) * x * (j₁ a : A)⁻¹ = j a * x * (j a)⁻¹ := by
  let p := positiveFactor K G T i hi I e (j a)
  let c := positivePointMap K G T i p
  change (normOneFactor K G T i hi I e (j a) : A) * x *
    (normOneFactor K G T i hi I e (j a) : A)⁻¹ = _
  rw [normOneFactor_val]
  change (c⁻¹ * j a) * x * (c⁻¹ * j a)⁻¹ = _
  calc
    _ = c⁻¹ * (j a * x * (j a)⁻¹) * c := by group
    _ = _ := by
      rw [(positivePointMap_commute K G T i hc p _).inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]

/-- Conjugation by a finite insertion commutes with the positive average,
using its norm-one lift on the quotient side. -/
theorem normOnePositiveAverage_conj_finitePlace (a : PlaceGroupPoints K G (.inr v))
    (ρ : Measure (intrinsicSubgroup K T)) (φ : A → ℂ) (x : H) :
    normOnePositiveAverage K G T i ρ (fun y => φ (j a * y * (j a)⁻¹)) x =
      normOnePositiveAverage K G T i ρ φ (j₁ a * x * (j₁ a)⁻¹) := by
  rw [normOnePositiveAverage, normOnePositiveAverage]
  congr 1
  funext b
  change φ (j a * (positivePointMap K G T i b * (x : A)) * (j a)⁻¹) =
    φ (positivePointMap K G T i b * ((j₁ a : A) * (x : A) * (j₁ a : A)⁻¹))
  rw [normOneFinitePlaceInclusion_conj K G T i hi I e hc v]
  congr 1
  rw [← mul_assoc, (positivePointMap_commute K G T i hc b (j a)).eq.symm]
  simp only [mul_assoc]

include hi e hc in
/-- Conjugating the full test at a finite place preserves the ordinary adelic
orbits with a nonzero averaged value. -/
theorem exists_normOnePositiveAverage_conj_finitePlace_ne_zero_iff
    (a : PlaceGroupPoints K G (.inr v)) (ρ : Measure (intrinsicSubgroup K T)) (φ : A → ℂ) (r : H) :
    (∃ x : H, normOnePositiveAverage K G T i ρ (fun y => φ (j a * y * (j a)⁻¹)) (x⁻¹ * r * x) ≠ 0) ↔
      ∃ x : H, normOnePositiveAverage K G T i ρ φ (x⁻¹ * r * x) ≠ 0 := by
  simp only [normOnePositiveAverage_conj_finitePlace K G T i hi I e hc v]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x * (j₁ a)⁻¹, ?_⟩
    convert hx using 2
    group
  · rintro ⟨x, hx⟩
    refine ⟨x * j₁ a, ?_⟩
    convert hx using 2
    group

end Conjugation

end Factorization

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

local notation "G" => cyclicBaseGroup K n

section Ordinary

variable {s : Finset (Place K)}
  {U : (j : Place K) → Subgroup (PlaceGroupPoints K (cyclicBaseGroup K n) j)}
  {loc : (j : Place K) → PlaceGroupPoints K (cyclicBaseGroup K n) j → ℂ}
  {f : AdelicGroupPoints K (cyclicBaseGroup K n) → ℂ}

/-- A cuspidal local factor of an ordinary compact adelic tensor gives the
vanishing of its translated rational radical integrals. -/
theorem ordinaryAdelicFactorization_radicalVanishing (h : IsAdelicFactorization K s loc U f)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
    (hCont : Continuous f) (hCompact : HasCompactSupport f)
    {v : FinitePlace K} (hv : (Sum.inr v : Place K) ∈ s)
    (hCuspidal : HasVanishingConstantTerms (loc (.inr v) ∘ (localGLEquiv K n (.inr v)).symm))
    (P : ProperRationalParabolic G) (x y : AdelicGroupPoints K G) :
    ∫ z, f (x * (z : AdelicGroupPoints K G) * y)
      ∂properParabolicHaarMeasure K G hPD hG P = 0 := by
  let e := GeneralLinearGroupPoints.adelicHomeomorph K n
  let eLoc := localGLEquiv K n (.inr v)
  let ψ : FiniteLocalGL K n v → ℂ := loc (.inr v) ∘ eLoc.symm
  let f' := f ∘ e.symm
  obtain ⟨outside, hEq, hOutside⟩ := h.exists_exterior K G hv
  have hSlice (a b : AdelicGL K n) :
      HasVanishingConstantTerms (fun g : FiniteLocalGL K n v =>
        f' (a * AdelicGL.ofFinite K n (FiniteAdelicGL.localInclusion K n v g) * b)) := by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    let α : FiniteLocalGL K n v := eLoc (atPlace K G (.inr v) a)
    let β : FiniteLocalGL K n v := eLoc (atPlace K G (.inr v) b)
    have hFunction : (fun g : FiniteLocalGL K n v =>
        f' (e a * AdelicGL.ofFinite K n (FiniteAdelicGL.localInclusion K n v g) * e b)) =
        fun g => outside (a * b) * ψ (α * g * β) := by
      funext g
      let z := eLoc.symm g
      have hInsert : e (ofPlace K G (.inr v) z) =
          AdelicGL.ofFinite K n (FiniteAdelicGL.localInclusion K n v g) := by
        change GeneralLinearGroupPoints.adelicHomeomorph K n (ofPlace K G (.inr v) z) = _
        rw [GlobalizationTensor.adelicHomeomorph_ofPlace]
        change AdelicGL.ofFinite K n (FiniteAdelicGL.localInclusion K n v (eLoc (eLoc.symm g))) = _
        rw [MulEquiv.apply_symm_apply]
      change f (e.symm (e a * AdelicGL.ofFinite K n (FiniteAdelicGL.localInclusion K n v g) * e b)) = _
      rw [← hInsert, ← map_mul, ← map_mul, ContinuousMulEquiv.symm_apply_apply,
        hEq, hOutside, mul_comm]
      congr 1
      change loc (.inr v) (atPlace K G (.inr v) (a * ofPlace K G (.inr v) z * b)) =
        loc (.inr v) (eLoc.symm (α * g * β))
      congr 1
      apply eLoc.injective
      simp only [map_mul, atPlace_ofPlace_same, MulEquiv.apply_symm_apply, z, α, β]
    rw [hFunction]
    exact ((hCuspidal.comp_mul_right β).comp_mul_left α).const_mul _
  have hRadical := generalLinearRadicalIntegralVanishing K n hPD hG v f'
    (hCont.comp e.symm.continuous) (hCompact.comp_homeomorph e.symm.toHomeomorph)
    (generalLinearCuspFormLocalVanishing K n v f' hSlice) P x y
  change (∫ z, f (e.symm (e (x * (z : AdelicGroupPoints K G) * y)))
    ∂properParabolicHaarMeasure K G hPD hG P) = 0 at hRadical
  simpa only [ContinuousMulEquiv.symm_apply_apply] using hRadical

/-- An elliptic local support condition at a retained place gives the ordinary
elliptic support condition for the simple trace formula. -/
theorem ordinaryAdelicFactorization_ellipticSupport (h : IsAdelicFactorization K s loc U f)
    {v : FinitePlace K} (hv : (Sum.inr v : Place K) ∈ s)
    (hElliptic : ∀ p ∈ tsupport (loc (.inr v)),
      IsRegularElliptic (show FiniteLocalGL K n v from localGLEquiv K n (.inr v) p))
    (x : AdelicGroupPoints K G) (hx : x ∈ tsupport f) :
    IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n x))) := by
  change IsRegularElliptic (GlobalizationTensor.finiteComponent K n v
    (GeneralLinearGroupPoints.adelicHomeomorph K n x))
  rw [GlobalizationTensor.finiteComponent_adelicHomeomorph]
  exact hElliptic _ (h.tsupport_atPlace K G hv hx)

end Ordinary

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

local notation "W" => cyclicWeilGroup K L n
local notation "WA" => AdelicGroupPoints K W
local notation "Φ" => cyclicWeilAdelicMap K L n

private local instance (v : FinitePlace K) :
    Algebra (FiniteCompletion K v) (LocalBaseChangeAlgebra K L (.inr v)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)

section Split

variable {s : Finset (Place K)}
  {U : (j : Place K) → Subgroup (PlaceGroupPoints K (cyclicWeilGroup K L n) j)}
  {loc : (j : Place K) → PlaceGroupPoints K (cyclicWeilGroup K L n) j → ℂ}
  {f : AdelicGroupPoints K (cyclicWeilGroup K L n) → ℂ}
  (v : FinitePlace K) (m : ℕ)

local notation "Kᵥ" => FiniteCompletion K v
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr v)

/-- A cuspidal coordinate of one split factor gives radical vanishing for a full
adelic tensor on the Weil restriction. -/
theorem weilAdelicFactorization_radicalVanishing (h : IsAdelicFactorization K s loc U f)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)
    (hCont : Continuous f) (hCompact : HasCompactSupport f) (hv : (Sum.inr v : Place K) ∈ s)
    (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ))
    (ψ : Fin (m + 1) → Langlands.GeneralLinear n Kᵥ → ℂ)
    (hTensor : ∀ p, loc (.inr v) p = ∏ j, ψ j (splitWeilLocalCoordinates K L n v m cSplit p j))
    (hCuspidal : ∃ j, HasVanishingConstantTerms (ψ j))
    (P : ProperRationalParabolic W) (x y : WA) :
    ∫ z, f (x * (z : WA) * y) ∂properParabolicHaarMeasure K W hPD hW P = 0 := by
  obtain ⟨e, he⟩ := (generalLinearWeilAdelicTwist K L n).1
  change ⇑e = Φ at he
  let f' := f ∘ e.symm
  obtain ⟨outside, hEq, hOutside⟩ := h.exists_exterior K W hv
  have hEval (z : WA) : f' (Φ z) = f z := by
    change f (e.symm (Φ z)) = f z
    rw [← congrFun he z, ContinuousMulEquiv.symm_apply_apply]
  have hTensor' (z : WA) : f' (Φ z) =
      (∏ j, ψ j (splitWeilLocalCoordinates K L n v m cSplit (atPlace K W (.inr v) z) j)) * outside z := by
    rw [hEval, hEq, hTensor]
  have hExt (z : WA) (g : PlaceGroupPoints K W (.inr v)) : outside (z * ofPlace K W (.inr v) g) = outside z := by
    simpa only [mul_one] using hOutside z 1 g
  have hRadical := splitWeilCuspidalFactor K L n v m cSplit hPD hW f' ψ outside
    (hCont.comp e.symm.continuous) (hCompact.comp_homeomorph e.symm.toHomeomorph) hCuspidal hTensor' hExt P x y
  simpa only [hEval] using hRadical

/-- When the ordered product is elliptic on the closed support of a split local
factor, the adelic norm has elliptic support at an actual upper place. -/
theorem weilAdelicFactorization_ellipticSupport (h : IsAdelicFactorization K s loc U f)
    (hv : (Sum.inr v : Place K) ∈ s)
    (σ : L ≃ₐ[K] L) (cSplit : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ))
    (hSplit : ∀ z, cSplit (localGalois K L σ (.inr v) z) = splitCyclicShift Kᵥ (m + 1) (cSplit z))
    (hElliptic : ∀ p ∈ tsupport (loc (.inr v)),
      IsRegularElliptic (List.ofFn (splitWeilLocalCoordinates K L n v m cSplit p)).prod) :
    ∃ q : FinitePlacesAbove L v, ∀ x ∈ tsupport f,
      let N := ((List.range (m + 1)).map fun k =>
        adelicAut K (unitGaloisAut K L G σ ^ k) x).prod
      IsRegularElliptic (FiniteAdelicGL.localProjection L n q.1 (AdelicGL.finite L n (Φ N))) := by
  obtain ⟨q, e, he, he', hProjection⟩ := splitWeilNormProjection K L n v m σ cSplit hSplit
  refine ⟨q, fun x hx => ?_⟩
  dsimp only
  rw [hProjection x, generalLinearRingEquiv_isRegularElliptic_iff]
  exact hElliptic _ (h.tsupport_atPlace K W hv hx)

end Split

/-- On the Weil restriction, the cuspidal factor of one tensor and the elliptic
factor of a second give the two geometric conditions for a smoothed trace. -/
def WeilAdelicFactorizationGeometryStatement : Prop :=
  ∀ (σ : L ≃ₐ[K] L) (m : ℕ) (vCusp vEll : FinitePlace K)
    (s : Finset (Place K)), (Sum.inr vCusp : Place K) ∈ s → (Sum.inr vEll : Place K) ∈ s →
    ∀ (cCusp : LocalBaseChangeAlgebra K L (.inr vCusp) ≃ₐ[FiniteCompletion K vCusp]
      (Fin (m + 1) → FiniteCompletion K vCusp))
    (cEll : LocalBaseChangeAlgebra K L (.inr vEll) ≃ₐ[FiniteCompletion K vEll]
      (Fin (m + 1) → FiniteCompletion K vEll)),
    (∀ a, cEll (localGalois K L σ (.inr vEll) a) =
      splitCyclicShift (FiniteCompletion K vEll) (m + 1) (cEll a)) →
    ∀ (U : (j : Place K) → Subgroup (PlaceGroupPoints K W j))
      (loc₀ loc₁ : (j : Place K) → PlaceGroupPoints K W j → ℂ) (f₀ f₁ : WA → ℂ),
      IsAdelicFactorization K s loc₀ U f₀ → IsAdelicFactorization K s loc₁ U f₁ →
      Continuous f₀ → HasCompactSupport f₀ →
    ∀ (ψ : Fin (m + 1) → FiniteLocalGL K n vCusp → ℂ),
      (∀ p, loc₀ (.inr vCusp) p = ∏ j, ψ j (splitWeilLocalCoordinates K L n vCusp m cCusp p j)) →
      (∃ j, HasVanishingConstantTerms (ψ j)) →
      (∀ p ∈ tsupport (loc₁ (.inr vEll)),
        IsRegularElliptic (List.ofFn (splitWeilLocalCoordinates K L n vEll m cEll p)).prod) →
    ∀ (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W),
      (∀ (P : ProperRationalParabolic W) (x y : WA),
        ∫ z, f₀ (x * (z : WA) * y) ∂properParabolicHaarMeasure K W hPD hW P = 0) ∧
      ∃ w : FinitePlacesAbove L vEll, ∀ x ∈ tsupport f₁,
        let N := ((List.range (m + 1)).map fun k =>
          adelicAut K (unitGaloisAut K L G σ ^ k) x).prod
        IsRegularElliptic (FiniteAdelicGL.localProjection L n w.1 (AdelicGL.finite L n (Φ N)))

theorem weilAdelicFactorizationGeometry : WeilAdelicFactorizationGeometryStatement K n L := by
  intro σ m vCusp vEll s hCusp hEll cCusp cEll hSplit U loc₀ loc₁ f₀ f₁ hFac₀ hFac₁
    hCont hCompact ψ hTensor hVan hRegular hPD hW
  exact ⟨weilAdelicFactorization_radicalVanishing K n L vCusp m hFac₀ hPD hW hCont hCompact
    hCusp cCusp ψ hTensor hVan,
    weilAdelicFactorization_ellipticSupport K n L vEll m hFac₁ hEll σ cEll hSplit hRegular⟩

end Langlands.TraceFormula
