import Langlands.TraceFormula.AdelicFiniteSchwartzTensor
import Langlands.TraceFormula.WeilAdelicLocalCoordinates
import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof
import Langlands.TraceFormula.GlobalizationTensor
import Langlands.Global.FiniteAdelicGL.RestrictedProduct
import Langlands.Global.FiniteAdelicGL.StandardIntegralCompact
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # The integral finite adelic subgroups for base change -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality
open scoped FiniteExtension InfiniteExtension NumberField.LiesOver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

private theorem finiteMatrixTail_isClopen (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (outside : FinitePlace F → Prop) : IsClopen {x : FiniteAdelicGL F n | ∀ v, outside v →
      FiniteAdelicGL.localProjection F n v x ∈ FiniteAdelicGL.localIntegral F n v} := by
  let e := FiniteAdelicGL.restrictedProductEquiv F n
  refine ⟨?_, ?_⟩
  · rw [show {x : FiniteAdelicGL F n | ∀ v, outside v →
      FiniteAdelicGL.localProjection F n v x ∈ FiniteAdelicGL.localIntegral F n v} =
      ⋂ (v : FinitePlace F) (_ : outside v), (FiniteAdelicGL.localProjection F n v) ⁻¹'
        (FiniteAdelicGL.localIntegral F n v : Set _) by ext x; simp]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (FiniteAdelicGL.localIntegral F n v).isClosed.preimage (FiniteAdelicGL.localProjection F n v).continuous
  · have ho : IsOpen {x : FiniteAdelicGL.LocalRestrictedProduct F n | ∀ v, outside v →
        x v ∈ FiniteAdelicGL.localIntegral F n v} :=
      RestrictedProduct.isOpen_forall_imp_mem fun v => (FiniteAdelicGL.localIntegral F n v).isOpen
    exact ho.preimage e.continuous

private theorem matrixInfinite_eq_one_of_local (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (x : AdelicGL F n) (hx : ∀ w : InfinitePlace F,
      Matrix.GeneralLinearGroup.map (adeleProjection F (.inl w)).toRingHom x = 1) :
    AdelicGL.infinite F n x = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  funext w
  have h := congrArg (fun g : Langlands.GeneralLinear n w.Completion => g a b) (hx w)
  by_cases hab : a = b
  · simp only [Units.val_one, Matrix.one_apply, ite_eq_left hab] at h ⊢
    change (x a b).1 w = (1 : w.Completion)
    exact h
  · simp only [Units.val_one, Matrix.one_apply, ite_eq_right hab] at h ⊢
    change (x a b).1 w = (0 : w.Completion)
    exact h

private theorem atPlace_ofFinite_infinite_one (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    (x : FiniteAdelicGroupPoints K G) (w : InfinitePlace K) :
    atPlace K G (.inl w) (ofFinite K G x) = 1 := by
  change atInfinitePlace K G w (ofFinite K G x) = 1
  rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofFinite, map_one]

section Transport

variable (K F : Type u) [Field K] [NumberField K] [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] (n : ℕ)
  (lower : FinitePlace F → FinitePlace K)
  (localSubgroups : ∀ v, Subgroup (PlaceGroupPoints K G (.inr v)))
  (e : AdelicGroupPoints K G ≃ₜ* AdelicGL F n)

local notation "Af" => FiniteAdelicGroupPoints K G
local notation "A" => AdelicGroupPoints K G
local notation "π" => finiteTensorProjection K G

private theorem finiteIntegralTopology_of_comparison
    (hInt : ∀ (x : A) (v : FinitePlace K), atPlace K G (.inr v) x ∈ localSubgroups v ↔
      ∀ q : FinitePlace F, lower q = v →
        FiniteAdelicGL.localProjection F n q (AdelicGL.finite F n (e x)) ∈
          FiniteAdelicGL.localIntegral F n q)
    (hFin : ∀ b : Af, AdelicGL.infinite F n (e (ofFinite K G b)) = 1) :
    IsCompact {x : Af | ∀ v, π v x ∈ localSubgroups v} ∧
      ∀ s : Finset (FinitePlace K), IsClopen (finiteTensorTail K G s localSubgroups : Set Af) := by
  let p : Af → FiniteAdelicGL F n := fun x => AdelicGL.finite F n (e (ofFinite K G x))
  let q : FiniteAdelicGL F n → Af := fun y => finite K G (e.symm (AdelicGL.ofFinite F n y))
  have hp : Continuous p := (AdelicGL.finite F n).continuous.comp (e.continuous.comp (ofFinite K G).continuous)
  have hq : Continuous q := (finite K G).continuous.comp
    (e.symm.continuous.comp (AdelicGL.ofFinite F n).continuous)
  have hpq (x : Af) : q (p x) = x := by
    have he : AdelicGL.ofFinite F n (p x) = e (ofFinite K G x) := by
      apply (AdelicGL.split F n).injective
      change (AdelicGL.infinite F n (AdelicGL.ofFinite F n (p x)),
        AdelicGL.finite F n (AdelicGL.ofFinite F n (p x))) =
          (AdelicGL.infinite F n (e (ofFinite K G x)), AdelicGL.finite F n (e (ofFinite K G x)))
      rw [AdelicGL.infinite_ofFinite, AdelicGL.finite_ofFinite, hFin]
    change finite K G (e.symm (AdelicGL.ofFinite F n (p x))) = x
    rw [he, ContinuousMulEquiv.symm_apply_apply, finite_ofFinite]
  have hcond (x : Af) (v : FinitePlace K) : π v x ∈ localSubgroups v ↔
      ∀ w : FinitePlace F, lower w = v →
        FiniteAdelicGL.localProjection F n w (p x) ∈ FiniteAdelicGL.localIntegral F n w :=
    hInt (ofFinite K G x) v
  constructor
  · have hImage : {x : Af | ∀ v, π v x ∈ localSubgroups v} =
        q '' (FiniteAdelicGL.standardIntegral F n : Set (FiniteAdelicGL F n)) := by
      ext x
      constructor
      · intro hx
        refine ⟨p x, (FiniteAdelicGL.mem_standardIntegral_iff_local F n _).mpr ?_, hpq x⟩
        intro w
        exact (hcond x (lower w)).mp (hx (lower w)) w rfl
      · rintro ⟨y, hy, rfl⟩ v
        dsimp only [q]
        rw [finiteTensorProjection_finite, hInt, ContinuousMulEquiv.apply_symm_apply, AdelicGL.finite_ofFinite]
        exact fun w _ => (FiniteAdelicGL.mem_standardIntegral_iff_local F n y).mp hy w
    rw [hImage]
    exact (FiniteAdelicGL.isCompact_standardIntegral F n).image hq
  · intro s
    have hPre : (finiteTensorTail K G s localSubgroups : Set Af) =
        p ⁻¹' {x : FiniteAdelicGL F n | ∀ w, lower w ∉ s →
          FiniteAdelicGL.localProjection F n w x ∈ FiniteAdelicGL.localIntegral F n w} := by
      ext x
      change x ∈ finiteTensorTail K G s localSubgroups ↔ ∀ w, lower w ∉ s → _
      rw [mem_finiteTensorTail]
      refine ⟨fun h w hw => (hcond x (lower w)).mp (h _ hw) w rfl, ?_⟩
      intro h v hv
      exact (hcond x v).mpr fun w hw => h w (hw.symm ▸ hv)
    rw [hPre]
    exact (finiteMatrixTail_isClopen F n fun w => lower w ∉ s).preimage hp

end Transport

private local instance finiteIntegralGLAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance finiteIntegralGLSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private theorem glIntegralFamily_iff (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (v : FinitePlace K) (x : AdelicGroupPoints K (cyclicBaseGroup K n)) :
    atPlace K (cyclicBaseGroup K n) (.inr v) x ∈ glIntegralFamily K n (.inr v) ↔
      FiniteAdelicGL.localProjection K n v (AdelicGL.finite K n
        (GeneralLinearGroupPoints.adelicHomeomorph K n x)) ∈ FiniteAdelicGL.localIntegral K n v := by
  change _ ↔ GlobalizationTensor.finiteComponent K n v (GeneralLinearGroupPoints.adelicHomeomorph K n x) ∈ _
  rw [GlobalizationTensor.finiteComponent_adelicHomeomorph]
  rfl

/-- An actual adelic point of `GL_n` belongs to the standard local integral
subgroups outside a finite set. -/
theorem eventually_glIntegralFamily (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (x : AdelicGroupPoints K (cyclicBaseGroup K n)) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      atPlace K (cyclicBaseGroup K n) (.inr v) x ∈ glIntegralFamily K n (.inr v) :=
  (FiniteAdelicGL.eventually_localIntegral K n
    (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n x))).mono
      fun v hv => (glIntegralFamily_iff K n v x).mpr hv

/-- An actual adelic Weil point is locally integral outside the projections
of the finitely many exceptional upper places. -/
theorem eventually_weilIntegralFamily
    (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (n : ℕ) (x : AdelicGroupPoints K (cyclicWeilGroup K L n)) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      atPlace K (cyclicWeilGroup K L n) (.inr v) x ∈ localIntegralFamily K L n (.inr v) := by
  let y := AdelicGL.finite L n (cyclicWeilAdelicMap K L n x)
  let bad : Set (FinitePlace L) := {q |
    FiniteAdelicGL.localProjection L n q y ∉ FiniteAdelicGL.localIntegral L n q}
  have hbad : bad.Finite := Filter.mem_cofinite.mp (FiniteAdelicGL.eventually_localIntegral L n y)
  let lower (q : FinitePlace L) := q.under (𝓞 K)
  have hAvoid : ∀ᶠ v : FinitePlace K in Filter.cofinite, v ∉ lower '' bad := by
    change (lower '' bad)ᶜ ∈ Filter.cofinite
    rw [Filter.mem_cofinite, compl_compl]
    exact hbad.image lower
  refine hAvoid.mono fun v hv => (cyclicWeilAdelicMap_mem_localIntegral_iff K L n v x).2 ?_
  intro q
  by_contra hNot
  exact hv ⟨q.1, hNot, finitePlacesAbove_under v q⟩

/-- The actual ordinary and Weil integral subgroups have compact full integral finite part
and clopen integral tail away from any finite set. -/
def BaseChangeFiniteIntegralTopologyStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ),
    let G := cyclicBaseGroup K n
    let W := cyclicWeilGroup K L n
    (IsCompact {x : FiniteAdelicGroupPoints K G | ∀ v,
        finiteTensorProjection K G v x ∈ glIntegralFamily K n (.inr v)} ∧
      ∀ s : Finset (FinitePlace K), IsClopen
        (finiteTensorTail K G s (fun v => glIntegralFamily K n (.inr v)) : Set (FiniteAdelicGroupPoints K G))) ∧
    (IsCompact {x : FiniteAdelicGroupPoints K W | ∀ v,
        finiteTensorProjection K W v x ∈ localIntegralFamily K L n (.inr v)} ∧
      ∀ s : Finset (FinitePlace K), IsClopen
        (finiteTensorTail K W s (fun v => localIntegralFamily K L n (.inr v)) : Set (FiniteAdelicGroupPoints K W)))

set_option synthInstance.maxHeartbeats 200000 in
theorem baseChangeFiniteIntegralTopology : BaseChangeFiniteIntegralTopologyStatement.{u} := by
  intro K L _ _ _ _ _ _ n G W
  constructor
  · let e := GeneralLinearGroupPoints.adelicHomeomorph K n
    apply finiteIntegralTopology_of_comparison K K G n (fun v => v)
      (fun v => glIntegralFamily K n (.inr v)) e
    · intro x v
      exact (glIntegralFamily_iff K n v x).trans ⟨fun h w hw => hw.symm ▸ h, fun h => h v rfl⟩
    · intro x
      change AdelicGL.infinite K n
        (GeneralLinearGroupPoints.adelicHomeomorph K n (ofFinite K G x)) = 1
      rw [← GeneralLinearGroupPoints.infiniteHomeomorph_infinite, infinite_ofFinite, map_one]
  · obtain ⟨e, he⟩ := (generalLinearWeilAdelicTwist K L n).1
    change ⇑e = cyclicWeilAdelicMap K L n at he
    apply finiteIntegralTopology_of_comparison K L W n (fun v => v.under (𝓞 K))
      (fun v => localIntegralFamily K L n (.inr v)) e
    · intro x v
      rw [congrFun he x]
      refine (cyclicWeilAdelicMap_mem_localIntegral_iff K L n v x).trans ⟨?_, ?_⟩
      · intro h q hq
        subst v
        exact h ⟨q, liesOver_under q⟩
      · intro h q
        exact h q.1 (finitePlacesAbove_under v q)
    · intro x
      rw [congrFun he]
      apply matrixInfinite_eq_one_of_local L n
      intro q
      let w := q.comap (algebraMap K L)
      let q' : InfinitePlacesAbove L w := ⟨q, ⟨rfl⟩⟩
      let z := ofFinite K W x
      have hOne : atPlace K W (.inl w) z = 1 := atPlace_ofFinite_infinite_one K W x w
      change Matrix.GeneralLinearGroup.map (adeleProjection L (.inl q'.1)).toRingHom
        (cyclicWeilAdelicMap K L n z) = 1
      rw [cyclicWeilAdelicMap_infiniteProjection K L n w q', hOne, map_one, map_one]

end Langlands.TraceFormula
