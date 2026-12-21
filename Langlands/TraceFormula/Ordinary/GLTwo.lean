import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Torsor
import Langlands.GroupScheme.Reductive.GeneralLinearNormalizer
import Langlands.Global.AdelicGroupPoints
import Langlands.Group.GL.UpperUnipotent

/-! # The ordinary diagonal Levi term of split `GL₂` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.GLTwo

open Langlands.Global Langlands.Global.GeneralLinearGroupPoints
  Langlands.GroupScheme.GeneralLinear Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  NumberField
open scoped CategoryTheory.MonObj

universe u

variable (F : Type u) [Field F]

/-- The split diagonal torus on rational matrix points. -/
def torus : Subgroup (RationalGL F 2) := (diagonalTorusUnits.{u} (Fin 2) F).range

/-- The permutation matrix exchanging the two lines. -/
def w : RationalGL F 2 := permGL F (Equiv.swap 0 1)

theorem mem_torus (g : RationalGL F 2) : g ∈ torus F ↔ IsDiagonalGL g := by
  constructor
  · rintro ⟨t, rfl⟩
    exact isDiagonalGL_diagonalTorusUnits _
  · intro h
    exact ⟨diagUnits h, diagonalTorusUnits_diagUnits h⟩

theorem w_inv : (w F)⁻¹ = w F := by
  apply Units.ext
  change permMatrix F (Equiv.swap (0 : Fin 2) 1)⁻¹ = permMatrix F (Equiv.swap 0 1)
  rfl

theorem w_not_mem : w F ∉ torus F := by
  intro h
  have h01 := (mem_torus F _).mp h 0 1 (by decide)
  simp [w, coe_permGL, permMatrix] at h01

theorem w_conj (t : ULift.{u} (Fin 2) → Fˣ) :
    w F * diagonalTorusUnits (Fin 2) F t * (w F)⁻¹ =
      diagonalTorusUnits (Fin 2) F (permuteCoords Fˣ (Equiv.swap 0 1) t) :=
  permGL_conj_diagonalTorusUnits F _ _

/-- A rational normalizer of the diagonal torus is diagonal or antidiagonal. -/
theorem normalizer_cases [CharZero F] (g : RationalGL F 2)
    (hg : ∀ x ∈ torus F, g * x * g⁻¹ ∈ torus F) :
    g ∈ torus F ∨ g * (w F)⁻¹ ∈ torus F := by
  let t : ULift.{u} (Fin 2) → Fˣ := fun i => if i.down = 0 then 1 else -1
  obtain ⟨s, hs⟩ := hg _ (show diagonalTorusUnits (Fin 2) F t ∈ torus F from ⟨t, rfl⟩)
  have he := mul_inv_eq_iff_eq_mul.mp hs.symm
  have row (i : Fin 2) : g i 0 = 0 ∨ g i 1 = 0 := by
    have eqn (j : Fin 2) := congrArg (fun z : RationalGL F 2 => z.val i j) he
    simp only [Units.val_mul, coe_diagonalTorusUnits, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at eqn
    have h0 := eqn 0
    have h1 := eqn 1
    norm_num [t] at h0 h1
    by_cases h : g i 0 = 0
    · exact .inl h
    right
    have hs0 : (s ⟨i⟩ : F) = 1 := mul_right_cancel₀ h (by rw [← h0, one_mul])
    rw [hs0, one_mul] at h1
    linear_combination -h1 / 2
  have col (j : Fin 2) (h : g 0 j = 0) : g 1 j ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne_zero_col g j
    fin_cases i
    · exact (hi h).elim
    · exact hi
  rcases row 0 with h0 | h1
  · have h11 := (row 1).resolve_left (col 0 h0)
    right
    rw [mem_torus, w_inv]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      simp [Units.val_mul, w, coe_permGL, permMatrix, Matrix.mul_apply, h0, h11]
  · have h10 := (row 1).resolve_right (col 1 h1)
    left
    rw [mem_torus]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h1 | exact h10

variable [NumberField F]

/-- Split `GL₂` over the given number field. -/
abbrev ambient := groupScheme (Fin 2) (CommRingCat.of F)

local notation "H" => AdelicGroupPoints F (ambient F)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F (ambient F)

/-- Rational matrices on the adelic point carrier. -/
def principal : RationalGL F 2 →* H :=
  (AdelicGroupPoints.rational F (ambient F)).comp (rationalEquiv F 2).symm.toMonoidHom

theorem adelicEquiv_principal (g : RationalGL F 2) :
    adelicEquiv F 2 (principal F g) = AdelicGL.rational F 2 g := by
  change adelicEquiv F 2 (AdelicGroupPoints.rational F _ ((rationalEquiv F 2).symm g)) = _
  rw [adelicEquiv_rational, MulEquiv.apply_symm_apply]

theorem principal_injective : Function.Injective (principal F) := by
  intro g h e
  apply AdelicGL.rational_injective F 2
  rw [← adelicEquiv_principal, ← adelicEquiv_principal, e]

theorem principal_range : (principal F).range = Γ := by
  ext x
  exact ⟨fun ⟨g, hg⟩ => ⟨(rationalEquiv F 2).symm g, hg⟩,
    fun ⟨g, hg⟩ => ⟨rationalEquiv F 2 g, by simpa [principal] using hg⟩⟩

/-- The rational diagonal subgroup in the adelic group. -/
def diagonal : Subgroup H := (torus F).map (principal F)

theorem principal_mem (g : RationalGL F 2) : principal F g ∈ diagonal F ↔ g ∈ torus F :=
  Subgroup.mem_map_iff_mem (principal_injective F)

open Classical in
/-- The diagonal Levi and upper radical in the ordinary formula. The action is
used on normalizers, where the two cases are the identity and exchange. -/
def levi : LeviDatum H Γ (MulEquiv.refl _) where
  MF := diagonal F
  le_GF := (Subgroup.map_le_range _ _).trans (principal_range F).le
  UP := (Langlands.GeneralLinear.upperUnipotent 2 (AdeleRing (𝓞 F) F)).comap
    (adelicEquiv F 2).toMonoidHom
  dim := 2
  aG := diagonalLine
  act d := if d ∈ diagonal F then 1 else swapCoordinates
  act_aG d := by
    split_ifs
    · simp
    · exact le_comap_of_sub_smul_mem _ _ _ swap_sub_one_sub_smul_mem
  act_mul d m hm := by rw [Subgroup.mul_mem_cancel_left _ hm]

/-- Principal image of the unsigned exchange. -/
def exchange : H := principal F (w F)

theorem exchange_not_mem : exchange F ∉ (levi F).MF :=
  fun h => w_not_mem F ((principal_mem F _).mp h)

theorem exchange_mem : exchange F ∈ twistedNormalizer Γ (levi F).MF (MulEquiv.refl _) := by
  have hconj : ∀ x ∈ diagonal F, exchange F * x * (exchange F)⁻¹ ∈ diagonal F := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    unfold exchange
    rw [← map_mul, ← map_inv, ← map_mul, w_conj, principal_mem]
    exact ⟨_, rfl⟩
  apply mem_twistedNormalizer_iff.mpr
  refine ⟨⟨(rationalEquiv F 2).symm (w F), rfl⟩, fun x => ⟨hconj x, fun h => ?_⟩⟩
  have h' := hconj _ h
  have hw : (exchange F)⁻¹ = exchange F := by rw [exchange, ← map_inv, w_inv]
  change x ∈ diagonal F
  change exchange F * (exchange F * x * (exchange F)⁻¹) * (exchange F)⁻¹ ∈ diagonal F at h'
  have e : exchange F * (exchange F * x * (exchange F)⁻¹) * (exchange F)⁻¹ = x := by
    calc
      _ = (exchange F)⁻¹ * (exchange F * x * (exchange F)⁻¹) * exchange F := by rw [hw]
      _ = x := by group
  rwa [e] at h'

local notation "Classes" => TwistedClass Γ (LeviDatum.MF (levi F)) (MulEquiv.refl _)

/-- The singular class. -/
def identityClass : Classes :=
  ⟦⟨1, mem_twistedNormalizer_iff.mpr ⟨(Γ).one_mem, fun x => by simp⟩⟩⟧

/-- The class of the permutation matrix. -/
def exchangeClass : Classes := ⟦⟨exchange F, exchange_mem F⟩⟧

theorem class_cases (q : Classes) : q = identityClass F ∨ q = exchangeClass F := by
  induction q using Quotient.inductionOn with
  | h d =>
    obtain ⟨x, hx⟩ := d
    obtain ⟨hxΓ, hn⟩ := mem_twistedNormalizer_iff.mp hx
    rw [← principal_range] at hxΓ
    obtain ⟨g, rfl⟩ := hxΓ
    have h : ∀ y ∈ torus F, g * y * g⁻¹ ∈ torus F := by
      intro y hy
      rw [← principal_mem, map_mul, map_mul, map_inv]
      exact (hn _).mp ((principal_mem F y).mpr hy)
    rcases normalizer_cases F g h with hg | hg
    · left
      symm
      apply Quotient.sound
      change principal F g * (1 : H)⁻¹ ∈ diagonal F
      simpa using (principal_mem F g).mpr hg
    · right
      symm
      apply Quotient.sound
      change principal F g * (principal F (w F))⁻¹ ∈ diagonal F
      rwa [← map_inv, ← map_mul, principal_mem]

theorem identity_det : (levi F).classDet (identityClass F) = 0 := by
  rw [identityClass, LeviDatum.classDet_mk, LeviDatum.det]
  have h : diagonalLine ≤ diagonalLine.comap (1 - 1 : Module.End ℝ (Fin 2 → ℝ)) := by
    intro x _
    rw [Submodule.mem_comap]
    simp
  refine (quotientDet_congr diagonalLine ?_ ((levi F).act_aG 1) h).trans
    (quotientDet_one_sub_one h)
  simp [levi]
  exact sub_self _

theorem exchange_det : (levi F).classDet (exchangeClass F) = -2 := by
  have hw : exchange F ∉ diagonal F := exchange_not_mem F
  rw [exchangeClass, LeviDatum.classDet_mk, LeviDatum.det]
  refine (quotientDet_congr diagonalLine ?_ ((levi F).act_aG (exchange F))
    (le_comap_of_sub_smul_mem _ _ _ swap_sub_one_sub_smul_mem)).trans quotientDet_swap_sub_one
  simp [levi, hw]
  rfl

/-- Order of the actual rational normalizer quotient. -/
theorem weyl_order : weylOrder Γ (levi F).MF = 2 := by
  have hne : identityClass F ≠ exchangeClass F := by
    intro h
    have e := identity_det F
    rw [h, exchange_det] at e
    norm_num at e
  let _ : Nonempty Classes := ⟨identityClass F⟩
  rw [← nat_card_twistedClass (θ := MulEquiv.refl _)]
  let c : Bool → Classes := fun b => if b then exchangeClass F else identityClass F
  have hc : Function.Bijective c := by
    constructor
    · intro a b
      cases a <;> cases b <;> simp [c, hne, Ne.symm hne]
    · intro q
      rcases class_cases F q with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective c hc), Nat.card_eq_fintype_card]
  rfl

theorem proper : (levi F).IsProper := by
  intro h
  have e := identity_det F
  rw [identityClass, LeviDatum.classDet_mk, LeviDatum.det, quotientDet_of_eq_top _ h] at e
  exact one_ne_zero e

/-- The regular class in the ordinary torus term. -/
def regular : RegularClass (levi F) := ⟨exchangeClass F, by rw [exchange_det]; norm_num⟩

theorem regular_eq (q : RegularClass (levi F)) : q = regular F := by
  apply Subtype.ext
  rcases class_cases F q.val with h | h
  · exact (q.property (by rw [h, identity_det])).elim
  · exact h

instance : Unique (RegularClass (levi F)) where
  default := regular F
  uniq := regular_eq F

/-- The two factors in the ordinary coefficient, using `W₀ᵀ = 1` and `W₀ᴳ = S₂`. -/
theorem coefficient_factors (q : RegularClass (levi F)) :
    (levi F).coefficient q.val =
      (Nat.card (⊥ : Subgroup (Equiv.Perm (Fin 2))) : ℝ) / Nat.card (Equiv.Perm (Fin 2)) *
        |(levi F).classDet q.val|⁻¹ := by
  rw [LeviDatum.coefficient, weyl_order, Subgroup.card_bot, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

theorem coefficient (q : RegularClass (levi F)) : (levi F).coefficient q.val = 1 / 4 := by
  rw [regular_eq F q, LeviDatum.coefficient, weyl_order]
  change (↑(2 : ℕ) : ℝ)⁻¹ * |(levi F).classDet (exchangeClass F)|⁻¹ = _
  rw [exchange_det]
  norm_num

theorem sum_regular (J : RegularClass (levi F) → ℂ) :
    ∑ q, ((levi F).coefficient q.val : ℂ) * J q = 1 / 4 * J (regular F) := by
  rw [Fintype.sum_subsingleton _ (regular F), coefficient]
  norm_num

end Langlands.TraceFormula.Ordinary.GLTwo
