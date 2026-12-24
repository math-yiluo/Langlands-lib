import Langlands.TraceFormula.Ordinary.OutsideSplitLine
import Langlands.TraceFormula.Ordinary.OutsideSplitLevels
import Langlands.TraceFormula.Ordinary.OutsideSplitChamber
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # The adelic character and its outside Satake family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped CategoryTheory.MonObj
open Classical Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.HeckeFunctionalEquation Langlands.GroupScheme.splitTorus
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global
open Langlands.Stabilization.Spectral Langlands.Shimura.LevelHecke

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V T : Finset (FinitePlace K)}
local notation "A" => AdelicGroupPoints K (group K)

/-- The Hecke character pulled back along the split coordinate. -/
def onAdeles : A →* ℂ :=
  (Units.coeHom ℂ).comp (χ.onIdeles.toMonoidHom.comp (adelicCoordinate K).toMulEquiv.toMonoidHom)

theorem continuous_onAdeles : Continuous (onAdeles χ) :=
  Units.continuous_val.comp (χ.onIdeles.continuous.comp (adelicCoordinate K).continuous)

theorem norm_onAdeles (hu : χ.IsUnitary) (x : A) : ‖onAdeles χ x‖ = 1 := hu _

theorem rational_coord (x : RationalGroupPoints K (group K)) :
    adelicCoordinate K (rational K (group K) x) =
      diagonalUnits K (algebraPointsEquiv (R := CommRingCat.of K) Unit K x ()) :=
  congrFun (algebraPointsEquiv_naturality (R := CommRingCat.of K) Unit
    (Algebra.ofId K (Adeles K)) x) ()

theorem onAdeles_rational (x : RationalGroupPoints K (group K)) :
    onAdeles χ (rational K (group K) x) = 1 := by
  change (χ.onIdeles (adelicCoordinate K (rational K (group K) x)) : ℂ) = 1
  rw [rational_coord, HeckeCharacter.onIdeles_diagonalUnits, Units.val_one]

variable (h : ramified χ ⊆ V)

theorem onAdeles_product (g : awayPoints K (group K) V) :
    onAdeles χ g.val =
      ∏ᶠ v : {v : FinitePlace K // v ∉ V}, (spectrum K).eval v.val
        ((family χ V h).value v.val v.property) (atPlace K (group K) (.inr v.val) g.val) := by
  let a := adelicCoordinate K g.val
  let S := multiplicativeIntegralControl χ ∪ nonunitPlaces a
  let f := fun v => (χ.finiteComponent v (finiteIdeleProjection K v a) : ℂ)
  have hinf : (ideleProductEquiv K a).1 = 1 := (infinite_one K g.val).mp g.property.1
  have hm : onAdeles χ g.val = ∏ v ∈ S, f v := by
    change (χ.onIdeles a : ℂ) = _
    rw [multiplicative_product_atInfinity χ a S Finset.subset_union_left Finset.subset_union_right,
      hinf, map_one, one_mul, Units.coe_prod]
  have hc : ∀ {v}, f v ≠ 1 → (v ∉ V ↔ v ∈ S) := by
    intro v hv
    constructor
    · intro hvV
      by_contra hs
      have hn : v ∉ nonunitPlaces a := fun hn => hs (Finset.mem_union_right _ hn)
      let u := integralUnitAt a v hn
      exact hv (congrArg Units.val
        (unramified χ h hvV (finiteIdeleProjection K v a) ⟨u.val.property, u.inv.property⟩))
    · intro _ hvV
      have he : finiteIdeleProjection K v a = 1 := by
        unfold a
        rw [← finite_coord, g.property.2 v hvV, map_one]
      exact hv (by simp [f, he])
  rw [hm, ← finprod_cond_eq_prod_of_cond_iff f hc, ← finprod_subtype_eq_finprod_cond]
  apply finprod_congr
  intro v
  rw [eval_family, finite_coord]

theorem onAdeles_level (h : ramified χ ⊆ V) :
    ∀ g ∈ (awayLevel K V).subgroup, onAdeles χ g.val = 1 := by
  intro g hg
  rw [onAdeles_product χ h]
  exact finprod_eq_one_of_forall_eq_one fun v =>
    eigen_unit v.val _ _ ((mem_awayLevel K V g).mp hg v.val v.property)

/-- The outside level character on the line of the global character. -/
def awayCharacter (h : ramified χ ⊆ V) : (levels K).Character V :=
  lineCharacter ((onAdeles χ).comp (awayPoints K (group K) V).subtype)
    (awayLevel K V).subgroup (onAdeles_level χ h)

theorem hasAway : HasAwayHeckeCharacter (lineAction (onAdeles χ)) (awayPoints K (group K) V)
    ((levels K).away V) (awayCharacter χ h) ⊤ :=
  line_hasAway (onAdeles χ) _ _ (onAdeles_level χ h)

theorem awayCharacter_eval (g : awayPoints K (group K) V) :
    awayCharacter χ h (doubleCoset ((levels K).away V) g) = onAdeles χ g.val := by
  apply lineCharacter_doubleCoset ((onAdeles χ).comp (awayPoints K (group K) V).subtype)
    (awayLevel K V) (onAdeles_level χ h) g
  intro k _
  apply Subtype.ext
  apply (adelicCoordinate K).injective
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_comm]

theorem onePlace_mem {v : FinitePlace K} (hv : v ∉ V) (x : Points v) :
    atOnePlace K (group K) v x ∈ awayPoints K (group K) V := by
  constructor
  · apply (InfiniteAdelicGroupPoints.completions K (group K)).injective
    rw [map_one]
    funext w
    rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
    exact atPlace_finiteSetInsertion_of_not_mem K (group K) _ _ (j := .inl w) (by simp)
  · intro w hw
    have hne : w ≠ v := fun e => hv (e ▸ hw)
    exact atPlace_finiteSetInsertion_of_not_mem K (group K) _ _ (j := .inr w) (by simp [hne])

set_option maxHeartbeats 600000 in
theorem awayCharacter_single (v : FinitePlace K) (hv : v ∉ V) (x : Points v) :
    AdelicLevels.localValue (awayCharacter χ h) v x =
      (spectrum K).eval v ((family χ V h).value v hv) x := by
  unfold AdelicLevels.localValue awayHeckeValue
  rw [dite_eq_left (onePlace_mem hv x), awayCharacter_eval, onAdeles_product χ h,
    finprod_eq_single _ (⟨v, hv⟩ : {w : FinitePlace K // w ∉ V})]
  · have he : atPlace K (group K) (.inr v) (atOnePlace K (group K) v x) = x := by
      unfold atOnePlace
      rw [atPlace_finiteSetInsertion_of_mem K (group K) _ _ (by simp)]
      simp
    exact congrArg ((spectrum K).eval v ((family χ V h).value v hv)) he
  · intro w hw
    have hne : w.val ≠ v := fun e => hw (Subtype.ext e)
    have he : atPlace K (group K) (.inr w.val) (atOnePlace K (group K) v x) = 1 :=
      atPlace_finiteSetInsertion_of_not_mem K (group K) _ _ (by simp [hne])
    rw [eval_family]
    change (χ.finiteComponent w.val (coordinate w.val
      (atPlace K (group K) (.inr w.val) (atOnePlace K (group K) v x))) : ℂ) = 1
    rw [he, map_one, map_one, Units.val_one]

/-- The adelic level character realizes the uniformizer Satake classes at every good place. -/
theorem realizes : AdelicLevels.Realizes (awayCharacter χ h) (family χ V h) where
  level := rfl
  single := awayCharacter_single χ h
  product g := (awayCharacter_eval χ h g).trans (onAdeles_product χ h g)

theorem realizes_iff (p : (spectrum K).Family V) :
    AdelicLevels.Realizes (awayCharacter χ h) p ↔ p = family χ V h := by
  constructor
  · intro hp
    exact family_unique χ h p fun v hv x =>
      (hp.single v hv x).symm.trans ((awayCharacter_single χ h v hv x).trans
        (eval_family χ h v hv x))
  · rintro rfl
    exact realizes χ h

theorem awayCharacter_restrict (i : V ⊆ T) {v : FinitePlace K} (hv : v ∉ T) (x : Points v) :
    AdelicLevels.localValue (awayCharacter χ h) v x =
      AdelicLevels.localValue (awayCharacter χ (h.trans i)) v x := by
  rw [awayCharacter_single χ h v (fun he => hv (i he)), awayCharacter_single χ (h.trans i) v hv,
    eval_family, eval_family]

open Langlands.GMFamily OutsideSplitting in
/-- Change of places with an independently realized outside character, compared on
single-place insertions only. -/
theorem change_of_realizes {L : Submodule ℝ ℝ} (hL : L ∈ leviSpaces roots axis)
    (i : V ⊆ T) {c : (levels K).Character T} {p : (spectrum K).Family T}
    (hc : AdelicLevels.Realizes c p)
    (he : ∀ v ∉ T, ∀ x, AdelicLevels.localValue c v x =
      AdelicLevels.localValue (awayCharacter χ (h.trans i)) v x) :
    ∃ hp : Satake.FiniteOrder (upperWeight K) p,
      coefficient χ h L = combine roots axis (Satake.r roots axis (upperWeight K) p hp)
        (finiteCoefficient (T \ V) (Satake.blocks (upperWeight K) (family χ V h))
          roots axis chamber) L :=
  Satake.change_of_localValue root_set axis_levi upper_chamber (order χ h) hL i
    (realizes χ h) hc fun v hv x =>
      (awayCharacter_restrict χ h i hv x).trans (he v hv x).symm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
