import Langlands.Stabilization.TwistedElliptic.RationalBlocks
import Langlands.Stabilization.TwistedElliptic.StableIndexProof
import Langlands.Stabilization.TwistedElliptic.EllipticClassesProof
import Langlands.Stabilization.TwistedElliptic.RationalExpansionInputs

/-! # Rational summability and regrouping by stable classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- Summability of the rational terms for every given measure family and system
of representatives, extracted from `RationalExpansionStatement`. -/
def RationalSummabilityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (M : EllipticMeasures hG θ) (Γ : Set (EllipticPoint hG θ)), IsGamma hG θ Γ →
    ∀ (ω : Character G) (f : Test G), TrivialOnRational ω → IsTest hG f →
      Summable (fun p : Γ => M.term ω f p.val)

theorem rationalSummability_of_expansion (hx : RationalExpansionStatement.{u}) :
    RationalSummabilityStatement.{u} := by
  intro F _ _ G hG θ hθ hs M Γ hΓ ω f hw hf
  exact ((hx hG θ hθ hs).2.2 M Γ hΓ ω f hw hf).2.2.1

/-- The compact incidence condition alone suffices for the summability clause. -/
theorem rationalSummability_of_finiteness (hfin : EllipticFinitenessStatement.{u}) :
    RationalSummabilityStatement.{u} := by
  intro F _ _ G hG θ hθ hs M Γ hΓ ω f _ hf
  apply summable_of_hasFiniteSupport
  refine (hfin hG θ hθ hs Γ hΓ (tsupport f) hf.2.1.isCompact).subset ?_
  intro p hp
  by_contra hne
  apply hp
  simp only [Set.mem_ofPred_eq, not_exists] at hne
  change M.term ω f p.val = 0
  unfold EllipticMeasures.term
  rw [RationalExpansion.orbital_eq_zero M p.val ω f
    (fun z x => image_eq_zero_of_notMem_tsupport (hne z x)), mul_zero]

/-- Converse to `hasSum_div_multiplicity` at the level of summability. -/
theorem summable_of_div_multiplicity {X Y : Type*} (r : X → Y) (n : Y → ℕ)
    (hn : ∀ y, 0 < n y) (hc : ∀ y, Nat.card {x // r x = y} = n y)
    {f : Y → ℂ} (h : Summable fun x => f (r x) / n (r x)) : Summable f := by
  classical
  refine (show HasSum f (∑' x, f (r x) / n (r x)) from
    (h.hasSum.tsum_fiberwise r).congr_fun ?_).summable
  intro y
  let s := {x | r x = y}
  have : Finite s := Nat.finite_of_card_ne_zero ((hc y).trans_ne (hn y).ne')
  let _ := Fintype.ofFinite s
  have card : Fintype.card s = n y := Nat.card_eq_fintype_card.symm.trans (hc y)
  have e (x : s) : r x.val = y := x.property
  change f y = ∑' x : s, f (r x.val) / n (r x.val)
  simp only [tsum_fintype, e, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
  exact (mul_div_cancel₀ _ (by exact_mod_cast (hn y).ne')).symm

namespace RationalBlocks

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G} {S Γ : Set (EllipticPoint hG θ)}

theorem tildeIota_eq {r : GroupedClasses hG θ S → Γ} (hr : IsClassMap hG θ r)
    (z : GroupedClasses hG θ S) :
    tildeIota hG θ z.1.val.val = iota hG θ (r z).val.val * j hG θ (r z).val.val := by
  rw [(stableIndex hG θ z.1.val.val).2.2.2.2 _ (hr.stable z)]
  exact (stableIndex hG θ (r z).val.val).2.2.2.1

theorem tildeIota_ne_zero (p : rationalPoints G) : (tildeIota hG θ p : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (stableIndex hG θ p).2.1.ne'

theorem j_pos (p : rationalPoints G) : 0 < j hG θ p := (stableIndex hG θ p).2.2.1

theorem fiber_card {r : GroupedClasses hG θ S → Γ}
    (hΓ : IsGamma hG θ Γ) (hS : IsSigma hG θ S) (hr : IsClassMap hG θ r) (q : Γ) :
    Nat.card {z // r z = q} = j hG θ q.val.val := by
  obtain ⟨r', hr', hfib⟩ := (ellipticClasses hG θ).2.2.2 Γ S hΓ hS
  obtain rfl : r = r' := hr.unique hr'
  exact Nat.card_congr (hfib q).some

variable (M : EllipticMeasures hG θ) (ω : Character G) (f : Test G)

theorem hasSum_stableTerm {r : GroupedClasses hG θ S → Γ} (hr : IsClassMap hG θ r)
    (hcard : ∀ q : Γ, Nat.card {z // r z = q} = j hG θ q.val.val)
    (hsum : Summable (fun q : Γ => M.term ω f q.val)) :
    HasSum (M.stableTerm r ω f) (∑' q : Γ, M.term ω f q.val) := by
  have h := hasSum_div_multiplicity r (fun q : Γ => j hG θ q.val.val)
    (fun q => j_pos q.val.val) hcard hsum
  have e : M.stableTerm r ω f = fun z => M.term ω f (r z).val / (j hG θ (r z).val.val : ℂ) :=
    funext fun z => M.stableTerm_eq_div r ω f z (tildeIota_eq hr z)
  rw [e]
  exact h

theorem summable_kernelTerm (r : GroupedClasses hG θ S → Γ) {a : ℂ}
    (H : HasSum (M.stableTerm r ω f) a) (p : S) :
    Summable fun k => M.kernelTerm r ω f ⟨p, k⟩ :=
  (summable_div_const_iff (tildeIota_ne_zero p.val.val)).mp (H.summable.sigma_factor p)

theorem stableTerm_mk (r : GroupedClasses hG θ S → Γ) (p : S)
    (k : RationalKernel hG θ p.val.val) :
    M.stableTerm r ω f ⟨p, k⟩ = M.kernelTerm r ω f ⟨p, k⟩ / (tildeIota hG θ p.val.val : ℂ) := by
  unfold EllipticMeasures.stableTerm
  rfl

theorem hasSum_block (r : GroupedClasses hG θ S → Γ) {a : ℂ}
    (H : HasSum (M.stableTerm r ω f) a) (p : S) :
    HasSum (fun k => M.stableTerm r ω f ⟨p, k⟩) (M.rationalBlock r ω f p) := by
  have e : (fun k => M.stableTerm r ω f ⟨p, k⟩) =
      fun k => M.kernelTerm r ω f ⟨p, k⟩ / (tildeIota hG θ p.val.val : ℂ) :=
    funext (stableTerm_mk M ω f r p)
  rw [e]
  unfold EllipticMeasures.rationalBlock
  exact (summable_kernelTerm M ω f r H p).hasSum.div_const _

theorem hasSum_rationalBlock (r : GroupedClasses hG θ S → Γ) {a : ℂ}
    (H : HasSum (M.stableTerm r ω f) a) : HasSum (M.rationalBlock r ω f) a :=
  HasSum.sigma (g := M.rationalBlock r ω f) H (hasSum_block M ω f r H)

end RationalBlocks

open RationalBlocks

/-- Distribute each rational term equally among the points of its fibre. -/
theorem rationalBlocks_of_summability (hsum : RationalSummabilityStatement.{u}) :
    RationalBlocksStatement.{u} := by
  intro F _ _ G hG θ hθ hs M Γ S hΓ hS r hr ω f hw hf
  have H := hasSum_stableTerm M ω f hr (fiber_card hΓ hS hr)
    (hsum hG θ hθ hs M Γ hΓ ω f hw hf)
  have HB := hasSum_rationalBlock M ω f r H
  refine ⟨fun z => M.stableTerm_eq_div r ω f z (tildeIota_eq hr z), H,
    summable_kernelTerm M ω f r H, HB.summable, ?_⟩
  rw [EllipticMeasures.ellipticTrace, HB.tsum_eq]

/-- Regrouping by stable classes requires exactly summability of the rational terms. -/
theorem rationalBlocks_iff_summability :
    RationalBlocksStatement.{u} ↔ RationalSummabilityStatement.{u} := by
  refine ⟨?_, rationalBlocks_of_summability⟩
  intro hb F _ _ G hG θ hθ hs M Γ hΓ ω f hw hf
  obtain ⟨S, hS⟩ := (ellipticClasses hG θ).2.2.1
  obtain ⟨r, hr, _⟩ := (ellipticClasses hG θ).2.2.2 Γ S hΓ hS
  obtain ⟨he, H, _⟩ := hb hG θ hθ hs M Γ S hΓ hS r hr ω f hw hf
  refine summable_of_div_multiplicity r (fun q => j hG θ q.val.val)
    (fun q => j_pos q.val.val) (fiber_card hΓ hS hr) ?_
  exact H.summable.congr he

end Langlands.Stabilization.TwistedElliptic
