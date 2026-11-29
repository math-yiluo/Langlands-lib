import Langlands.TraceFormula.FinitePlaceOrbitIsolation
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.BaseChange.EllipticCharacterOrthogonalityReduction
import Langlands.BaseChange.SplitMatchingQuotient

/-! # Compact elliptic neighborhoods for split orbit cutoffs -/

noncomputable section

universe u

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Global Langlands.JacquetLanglands

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
  (v : FinitePlace K) (m n : ℕ)

local notation "A" => FiniteCompletion K v
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "G" => GeneralLinear n A
local notation "E" => GeneralLinear n B
local notation "D" => (Fin (m + 1) → G)

private local instance : Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- The ordered product of the split coordinates of an associated point is
conjugate to the ordinary norm. When the ordinary norm is regular elliptic,
the split tuple and its product admit compact clopen neighborhoods within
the respective regular elliptic loci. -/
def RationalSplitCutoffNeighborhoodsStatement : Prop :=
  ∀ (σ : L ≃ₐ[K] L) (c : B ≃ₐ[A] (Fin (m + 1) → A)),
    (∀ z, c (localGalois K L σ (.inr v) z) = splitCyclicShift A (m + 1) (c z)) →
    ∀ (δ : E) (γ : G), IsNormAssociated (localGalois K L σ (.inr v)) (m + 1) δ γ →
      IsRegularElliptic γ →
    let coordinates := splitGLCoordinates A n (m + 1) (localSplitGLEquiv K L v m n c δ)
    ∃ (a : G) (upper : Set D) (lower : Set G),
      a * γ * a⁻¹ = (List.ofFn coordinates).prod ∧
      IsCompact upper ∧ IsClopen upper ∧ coordinates ∈ upper ∧
      (∀ tuple ∈ upper, IsRegularElliptic (List.ofFn tuple).prod) ∧
      IsCompact lower ∧ IsClopen lower ∧ (List.ofFn coordinates).prod ∈ lower ∧
      (∀ g ∈ lower, IsRegularElliptic g)

theorem rationalSplitCutoffNeighborhoods : RationalSplitCutoffNeighborhoodsStatement K L v m n := by
  intro σ c hTwist δ γ hAssoc hEll coordinates
  let : ValuativeRel A := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField A := (CompletionPadic.topologicalData v).localField
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let : T2Space G := LocalFieldTopology.generalLinear_t2Space A n
  let : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace A n
  let : TotallyDisconnectedSpace G := LocalFieldTopology.generalLinear_totallyDisconnectedSpace A n
  let s := localSplitGLEquiv K L v m n c
  let κ := splitGLCoordinates A n (m + 1)
  obtain ⟨b, hb⟩ := localSplitGLEquiv_normAssociated K L v m n σ c hTwist hAssoc
  let a : G := κ b 0
  have hConj : a⁻¹ * (List.ofFn coordinates).prod * a = γ :=
    splitAssociatedNorm_coordinate (s δ) γ b hb
  have hProduct : a * γ * a⁻¹ = (List.ofFn coordinates).prod := by
    rw [← hConj]
    group
  let V : Set G := {g | IsRegularElliptic g}
  let product (x : D) := (List.ofFn x).prod
  have hProd : Continuous product := (splitProductFiberChart («G» := G) m).symm.continuous.fst
  have hV : IsOpen V := isOpen_regularElliptic A n
  have hValue : product coordinates ∈ V := by
    change IsRegularElliptic (List.ofFn coordinates).prod
    rw [← hProduct]
    exact (isRegularElliptic_mul_conj_inv_iff a γ).mpr hEll
  obtain ⟨U, hUc, hUo, hCoordinate, hU⟩ :=
    exists_isCompact_isClopen_subset (hV.preimage hProd) hValue
  obtain ⟨V', hVc, hVo, hValue', hV'⟩ := exists_isCompact_isClopen_subset hV hValue
  exact ⟨a, U, V', hProduct, hUc, hUo, hCoordinate, fun x hx => hU hx,
    hVc, hVo, hValue', fun g hg => hV' hg⟩

end Langlands.TraceFormula
