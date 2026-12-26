import Langlands.TraceFormula.Ordinary.LocalTrace.Invariant
import Langlands.TraceFormula.Ordinary.LocalTrace.RGroupFactor

/-! # The function `i^M(τ)` and the measure `dτ` of the spectral side

Arthur, *A stable trace formula III*, §6, p. 75: in (6.2) and (6.4), `i^M(τ)` is the number
(3.2) of *On elliptic tempered characters* and `dτ` is the measure (3.5) there, with
`i𝔞*_{M,Z}` in place of `i𝔞*_M`. This file states these identifications as properties of the
fields `index` and `μ` of a `Spectral` structure and derives their consequences. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

universe u v w z y x

namespace Langlands.TraceFormula.Ordinary.LocalTrace

/-- The R-group data of a family of parameters `τ = (M_τ, σ, r)` of `T_disc(L, ζ)`: for each
`τ`, the space `𝔞_{M_τ}^L`, the group `W_σ` acting on it with its subgroups `W⁰_σ` and `R_σ`,
and the image of `r` in `R_σ`. -/
structure RGroupParams (T : Type z) where
  /-- The space `𝔞_{M_τ}^L`. -/
  V : T → Type y
  [instAddCommGroup : ∀ τ, AddCommGroup (V τ)]
  [instModule : ∀ τ, Module ℝ (V τ)]
  [instFiniteDimensional : ∀ τ, FiniteDimensional ℝ (V τ)]
  /-- The group `W_σ`. -/
  W : T → Type x
  [instGroup : ∀ τ, Group (W τ)]
  [instFintype : ∀ τ, Fintype (W τ)]
  /-- The action of `W_σ` on `𝔞_{M_τ}^L`, with `W⁰_σ` and `R_σ`. -/
  weyl : ∀ τ, RGroupWeyl (W τ) (V τ)
  /-- The image of `r` in `R_σ`. -/
  r : ∀ τ, (weyl τ).R

namespace RGroupParams

attribute [instance] instAddCommGroup instModule instFiniteDimensional instGroup instFintype

variable {T : Type z} (R : RGroupParams.{z, y, x} T)

/-- Arthur's number `i(τ)` of (3.2). -/
def index (τ : T) : ℝ :=
  (R.weyl τ).index (R.r τ)

/-- `i(τ) = 0` unless `W_σ(r)_reg` is nonempty. -/
theorem index_eq_zero (τ : T) (h : ¬ (R.weyl τ).IsDiscrete (R.r τ)) : R.index τ = 0 :=
  (R.weyl τ).index_eq_zero_of_not_isDiscrete _ h

/-- `i(τ) = 1` when `𝔞_{M_τ}^L = 0`, that is when `M_τ = L`. -/
theorem index_of_subsingleton (τ : T) [Subsingleton (R.V τ)] : R.index τ = 1 :=
  (R.weyl τ).index_of_subsingleton _

/-- Arthur's (3.7): `i(τ) = |det(1 - r)_{𝔞_{M_τ}^L}|⁻¹` when `W⁰_σ = 1`. -/
theorem index_of_eq_bot (τ : T) (h : (R.weyl τ).W₀ = ⊥) :
    R.index τ = ((R.weyl τ).discriminant (R.r τ))⁻¹ :=
  (R.weyl τ).index_of_eq_bot h _

end RGroupParams

namespace Spectral

variable {F : Type u} [Field F] {S : LeviSystem F} {D : Tests.{u, v} S}
  (P : Spectral.{u, v, z} D)

/-- The function `i^M(τ)` of `P` is Arthur's number (3.2) for the R-group data `R M`. -/
def IndexIsRGroup (R : ∀ M, RGroupParams.{z, y, x} (P.Param M)) : Prop :=
  ∀ M τ, P.index M τ = ((R M).index τ : ℂ)

/-- The measure `dτ` of `P` is Arthur's measure (3.5) for the orbit data `O M` of
`i𝔞*_{M,Z,F}` acting on `T_disc(M, ζ)` and the measures `ν M` (`dλ`) on `i𝔞*_{M,Z,F}`. -/
def MeasureIsDiscrete {A : S.Levi → Type x} [∀ M, AddCommGroup (A M)]
    [∀ M, MeasurableSpace (A M)] (O : ∀ M, DiscreteOrbits.{z, x, w} (P.Param M) (A M))
    (ν : ∀ M, Measure (A M)) : Prop :=
  ∀ M, P.μ M = (O M).measure (ν M)

variable {P}

theorem index_eq_zero {R : ∀ M, RGroupParams.{z, y, x} (P.Param M)} (hR : P.IndexIsRGroup R)
    (M : S.Levi) (τ : P.Param M) (h : ¬ ((R M).weyl τ).IsDiscrete ((R M).r τ)) :
    P.index M τ = 0 := by
  rw [hR, (R M).index_eq_zero τ h, Complex.ofReal_zero]

theorem index_eq_one {R : ∀ M, RGroupParams.{z, y, x} (P.Param M)} (hR : P.IndexIsRGroup R)
    (M : S.Levi) (τ : P.Param M) [Subsingleton ((R M).V τ)] : P.index M τ = 1 := by
  rw [hR, (R M).index_of_subsingleton τ, Complex.ofReal_one]

theorem index_of_eq_bot {R : ∀ M, RGroupParams.{z, y, x} (P.Param M)} (hR : P.IndexIsRGroup R)
    (M : S.Levi) (τ : P.Param M) (h : ((R M).weyl τ).W₀ = ⊥) :
    P.index M τ = ((((R M).weyl τ).discriminant ((R M).r τ))⁻¹ : ℝ) := by
  rw [hR, (R M).index_of_eq_bot τ h]

theorem _root_.Langlands.TraceFormula.Ordinary.LocalTrace.DiscreteOrbits.weight_ne_zero
    {T : Type z} {A : Type x} [AddCommGroup A] (O : DiscreteOrbits.{z, x, w} T A)
    (o : O.Orbit) : O.weight o ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.natCast_ne_top _))

/-- The spectral side (6.2) as a sum over the orbits of `i𝔞*_{L,Z,F}`:
`∫ i^L(τ) f_L(τ) dτ = ∑_τ |R̃_{σ,r}|⁻¹ |𝔞^∨_{L,σ}/𝔞^∨_{L,F}|⁻¹ ∫ i^L(τ_λ) f_L(τ_λ) dλ`. -/
theorem discrete_eq_tsum {A : S.Levi → Type x} [∀ M, AddCommGroup (A M)]
    [∀ M, MeasurableSpace (A M)] {O : ∀ M, DiscreteOrbits.{z, x, w} (P.Param M) (A M)}
    {ν : ∀ M, Measure (A M)} (hμ : P.MeasureIsDiscrete O ν) (L : S.Levi) (f : D.Test L)
    (hmeas : ∀ o, Measurable fun a => (O L).twist a ((O L).base o))
    (hw : ∀ o, (O L).weight o ≠ ∞)
    (hint : Integrable (fun τ => P.index L τ * P.trace L f τ) (P.μ L)) :
    P.discrete L f = ∑' o, ((O L).weight o).toReal •
      ∫ a, P.index L ((O L).twist a ((O L).base o)) *
        P.trace L f ((O L).twist a ((O L).base o)) ∂ν L := by
  rw [hμ L] at hint
  rw [discrete, hμ L, DiscreteOrbits.measure, integral_sum_measure hint]
  refine tsum_congr fun o => ?_
  have hle : (O L).weight o • (ν L).map (fun a => (O L).twist a ((O L).base o)) ≤
      Measure.sum fun o => (O L).weight o • (ν L).map fun a => (O L).twist a ((O L).base o) :=
    Measure.le_sum (fun o => (O L).weight o • (ν L).map fun a => (O L).twist a ((O L).base o)) o
  have hi := hint.mono_measure hle
  have hi' : Integrable (fun τ => P.index L τ * P.trace L f τ)
      ((ν L).map fun a => (O L).twist a ((O L).base o)) := by
    refine hi.of_measure_le_smul (c := ((O L).weight o)⁻¹) (ENNReal.inv_ne_top.mpr
      ((O L).weight_ne_zero o)) ?_
    rw [smul_smul, ENNReal.inv_mul_cancel ((O L).weight_ne_zero o) (hw o), one_smul]
  rw [integral_smul_measure, integral_map (hmeas o).aemeasurable hi'.aestronglyMeasurable]

end Spectral

end Langlands.TraceFormula.Ordinary.LocalTrace
