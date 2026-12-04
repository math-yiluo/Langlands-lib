import Langlands.TraceFormula.RestrictedTensor.UnitSpaceCoefficients

/-! # Exact coefficients on an adelic point with integral tail -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.RestrictedTensor

universe u uE uV

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ p : FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr p))]
  (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (hUc : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
  (μp : ∀ p : FinitePlace F, Measure (PlaceGroupPoints F G (.inr p)))
  [∀ p, (μp p).IsHaarMeasure]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
  (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
  {V : FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}
  (hρ : ∀ p, IsAdmissible (ρ p)) (S : Finset (FinitePlace F))
  (ψ : ∀ p, Module.Dual ℂ (V p)) (w : ∀ p, V p)

local notation "Q" => unitProjection U μp π hπn hπc hρ S ψ w
local notation "M" => unitSpace U μp π hπn hπc hρ S ψ w
local notation "ιp" => fun p : FinitePlace F => ofPlace F G (Sum.inr p)

/-- The coefficient of `x` and `Q† y`, with `x` fixed by `Q`, is the product of the
archimedean coefficient of `x` and `y` with the local factors up to the integral tail. -/
def UnitSpaceTailCoefficientIdentity : Prop :=
  ∀ (T : Finset (FinitePlace F)) (a k : AdelicGroupPoints F G), S ⊆ T →
    k ∈ compactTail U T →
    a = ofInfinite F G (infinite F G a) *
      (T.toList.map fun p => ιp p (atPlace F G (.inr p) a)).prod * k →
    ∀ (x : M) (y : E),
      inner ℂ (ContinuousLinearMap.adjoint Q y) (π a (x : E)) =
        (∏ p ∈ T, ψ p (ρ p (atPlace F G (.inr p) a) (w p))) *
          inner ℂ y (π (ofInfinite F G (infinite F G a)) (x : E))

/-- Enlarge the exceptional set in the unit projection and remove the compact tail from the
complementary coefficient. -/
theorem unitSpace_tail_coefficient (hirr : ∀ p, (ρ p).IsIrreducible)
    (hsep : ∀ p, OccurrencesSeparate π (ιp p) (ρ p)) (hψw : ∀ p, ψ p (w p) = 1)
    (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p)))
    (hunit : ∀ p, p ∉ S → (ψ p).smulRight (w p) = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
      (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p))) :
    UnitSpaceTailCoefficientIdentity U μp π hπn hπc hρ S ψ w := by
  intro T a k hST hk ha x y
  let Q' := unitProjection U μp π hπn hπc hρ T ψ w
  let P := tailProjection U π T
  have hQ : Q' = Q := unitProjection_eq_of_subset U hUc μp π hπn hπc hρ S ψ w hirr hsep he hunit hST
  have hxQ : Q' (x : E) = (x : E) := by
    rw [hQ]
    exact unitProjection_apply_of_mem U μp π hπn hπc hρ S ψ w x.property
  have hPQ : P ∘L Q' = Q' := by
    change tailProjection U π T ∘L unitProjection U μp π hπn hπc hρ T ψ w = _
    unfold unitProjection Q'
    rw [← ContinuousLinearMap.comp_assoc,
      localProd_comm_tailProjection U μp π hπn hπc hρ ψ w hirr hsep he T,
      ContinuousLinearMap.comp_assoc, tailProjection_idem]
    rfl
  have hxP : P (x : E) = (x : E) := by
    simpa only [ContinuousLinearMap.comp_apply, hxQ] using
      congrArg (fun L : E →L[ℂ] E => L (x : E)) hPQ
  have hkx : π k (x : E) = (x : E) :=
    (tailProjection_apply_eq_self_iff U π).mp hxP k hk
  let aInf := ofInfinite F G (infinite F G a)
  let τ (p : FinitePlace F) := atPlace F G (.inr p) a
  let aT := (T.toList.map fun p => ιp p (τ p)).prod
  have hcomm : Commute aInf aT := by
    refine Commute.list_prod_right _ _ fun b hb => ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
    exact (IsotypicTrace.ofPlace_mul_comm F G p (τ p)
      ((IsotypicTrace.mem_awaySubgroup F G p).mpr
        (finitePlace_of_infinite F G p (infinite F G a)))).symm
  have hsplit : a = aT * (aInf * k) := by
    calc a = aInf * aT * k := ha
      _ = aT * (aInf * k) := by rw [hcomm.eq, mul_assoc]
  have hcompl (p : FinitePlace F) (hp : p ∈ T) : atPlace F G (.inr p) (aInf * k) = 1 := by
    rw [map_mul, finitePlace_of_infinite, ((mem_compactTail U).mp hk).2.1 p hp, mul_one]
  have hxM : (x : E) ∈ unitSpace U μp π hπn hπc hρ T ψ w :=
    (mem_unitSpace U μp π hπn hπc hρ T ψ w).mpr hxQ
  have hcomp := unitSpace_coefficient_product U μp π hπn hπc hρ T ψ w hirr hsep hψw he
    τ (aInf * k) hcompl x hxM y
  change inner ℂ (ContinuousLinearMap.adjoint Q' y) (π (aT * (aInf * k)) (x : E)) =
    (∏ p ∈ T, ψ p (ρ p (τ p) (w p))) *
      inner ℂ (ContinuousLinearMap.adjoint Q' y) (π (aInf * k) (x : E)) at hcomp
  rw [← hsplit, hQ, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left] at hcomp
  have htranslate : π (aInf * k) (x : E) = π aInf (x : E) := by
    rw [map_mul, mul_apply_eq_comp, hkx]
  have hQtranslate : Q (π aInf (x : E)) = π aInf (x : E) :=
    unitProjection_apply_of_mem U μp π hπn hπc hρ S ψ w
      (unitSpace_invariant U μp π hπn hπc hρ S ψ w hirr hsep he (infinite F G a) x x.property)
  rw [htranslate, hQtranslate] at hcomp
  rwa [ContinuousLinearMap.adjoint_inner_left]

omit [LocallyOfFiniteType G.X.hom] in
/-- On an integral level where the rank-one operator is the normalized compact average,
the normalized coefficient is one. -/
theorem unitLevel_coefficient_one (hψw : ∀ p, ψ p (w p) = 1) (p : FinitePlace F)
    (hunit : (ψ p).smulRight (w p) = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
      (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)))
    {g : PlaceGroupPoints F G (.inr p)} (hg : g ∈ U p) : ψ p (ρ p g (w p)) = 1 := by
  have hw := Hecke.heckeAction_normalizedIndicator_mem (μp p) (ρ p) (hρ p).1 (U p) (hUc p) (w p)
  rw [← hunit, LinearMap.smulRight_apply, hψw, one_smul] at hw
  have hfix : ρ p g (w p) = w p := hw ⟨g, hg⟩
  rw [hfix, hψw]

/-- Every global coefficient obtained from the unit space is the archimedean coefficient
times the finite-support product of normalized local coefficients. -/
theorem unitSpace_adelic_coefficient_product
    (hirr : ∀ p, (ρ p).IsIrreducible) (hsep : ∀ p, OccurrencesSeparate π (ιp p) (ρ p))
    (hψw : ∀ p, ψ p (w p) = 1) (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p)))
    (hunit : ∀ p, p ∉ S → (ψ p).smulRight (w p) = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
      (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)))
    (hev : ∀ a : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in Filter.cofinite,
      atPlace F G (.inr p) a ∈ U p)
    (a : AdelicGroupPoints F G) (x : M) (y : E) :
    inner ℂ (ContinuousLinearMap.adjoint Q y) (π a (x : E)) =
      (∏ᶠ p, ψ p (ρ p (atPlace F G (.inr p) a) (w p))) *
        inner ℂ y (π (ofInfinite F G (infinite F G a)) (x : E)) := by
  have hbad := Filter.eventually_cofinite.mp (hev a)
  let S₀ := S ∪ hbad.toFinset
  obtain ⟨T, hT, k, hk, ha⟩ := exists_tail_decomposition U hev S₀ a
  have hST : S ⊆ T := Finset.subset_union_left.trans hT
  have hprod :
      (∏ᶠ p, ψ p (ρ p (atPlace F G (.inr p) a) (w p))) =
        ∏ p ∈ T, ψ p (ρ p (atPlace F G (.inr p) a) (w p)) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro p hp
    by_contra hpT
    have hpS : p ∉ S := fun h => hpT (hST h)
    have hpa : atPlace F G (.inr p) a ∈ U p := by
      by_contra hn
      exact hpT (hT (Finset.mem_union_right S (hbad.mem_toFinset.mpr hn)))
    exact hp (unitLevel_coefficient_one U hUc μp hρ ψ w hψw p (hunit p hpS) hpa)
  rw [hprod]
  exact unitSpace_tail_coefficient U hUc μp π hπn hπc hρ S ψ w hirr hsep hψw he hunit
    T a k hST hk (by simpa only [mul_assoc] using ha) x y

end Langlands.TraceFormula.RestrictedTensor
