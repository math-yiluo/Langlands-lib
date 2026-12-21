import Langlands.Stabilization.TwistedElliptic.RationalExpansion

/-! # Regrouping the rational expansion by stable classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

/-- Split each summand equally over a finite nonempty fibre. The fibre
cardinalities need not be uniformly bounded. -/
theorem hasSum_div_multiplicity {X Y : Type*} (r : X → Y) (n : Y → ℕ)
    (hn : ∀ y, 0 < n y) (hc : ∀ y, Nat.card {x // r x = y} = n y)
    {f : Y → ℂ} (hf : Summable f) :
    HasSum (fun x => f (r x) / n (r x)) (∑' y, f y) := by
  classical
  let s := fun y => {x | r x = y}
  have fin (y : Y) : Finite (s y) :=
    Nat.finite_of_card_ne_zero ((hc y).trans_ne (hn y).ne')
  let inst (y : Y) : Fintype (s y) := Fintype.ofFinite _
  have card (y : Y) : Fintype.card (s y) = n y := Nat.card_eq_fintype_card.symm.trans (hc y)
  let g := fun x => f (r x) / n (r x)
  have e (y : Y) (x : s y) : g x.val = f y / n y := by
    unfold g
    rw [show r x.val = y from x.property]
  have absSum : Summable (fun x => ‖g x‖) := by
    refine (summable_partition (s := s) (fun x => norm_nonneg _) ?_).mpr ?_
    · exact fun x => ⟨r x, rfl, fun _ h => Eq.symm h⟩
    refine ⟨fun y => (hasSum_fintype _).summable, hf.norm.congr ?_⟩
    intro y
    simp only [tsum_fintype, e, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul,
      norm_div, Complex.norm_natCast]
    exact (mul_div_cancel₀ _ (by exact_mod_cast (hn y).ne')).symm
  have h := absSum.of_norm.hasSum.tsum_fiberwise r
  have ht : HasSum f (∑' x, g x) := by
    refine h.congr_fun ?_
    intro y
    change f y = ∑' x : s y, g x.val
    simp only [tsum_fintype, e, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
    exact (mul_div_cancel₀ _ (by exact_mod_cast (hn y).ne')).symm
  rw [ht.tsum_eq]
  exact absSum.of_norm.hasSum

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}
  {S Γ : Set (EllipticPoint hG θ)}

theorem IsClassMap.stable {r : GroupedClasses hG θ S → Γ} (h : IsClassMap hG θ r)
    (z : GroupedClasses hG θ S) :
    StablyConjugate hG θ z.1.val.val (r z).val.val := by
  obtain ⟨x, hx, c, _, hc⟩ := (h z (r z)).mp rfl
  exact ⟨x, hx, fun σ => ⟨c.val.val σ, hc σ⟩⟩

theorem IsClassMap.unique {r r' : GroupedClasses hG θ S → Γ}
    (h : IsClassMap hG θ r) (h' : IsClassMap hG θ r') : r = r' := by
  funext z
  exact (h z (r' z)).mpr ((h' z (r' z)).mp rfl)

namespace EllipticMeasures

variable (M : EllipticMeasures hG θ) (r : GroupedClasses hG θ S → Γ)

/-- Rational summands indexed by the pointed kernel, before division by
the order of the stable component group. -/
def kernelTerm (ω : Character G) (f : Test G) (z : GroupedClasses hG θ S) : ℂ :=
  (M.tau (r z).val : ℂ) * M.orbital (r z).val ω (fixedAverage M.dz f)

def stableTerm (ω : Character G) (f : Test G) (z : GroupedClasses hG θ S) : ℂ :=
  M.kernelTerm r ω f z / (tildeIota hG θ z.1.val.val : ℂ)

theorem stableTerm_eq_div (ω : Character G) (f : Test G) (z : GroupedClasses hG θ S)
    (he : tildeIota hG θ z.1.val.val = iota hG θ (r z).val.val * j hG θ (r z).val.val) :
    M.stableTerm r ω f z = M.term ω f (r z).val / j hG θ (r z).val.val := by
  unfold stableTerm kernelTerm term
  rw [he, Nat.cast_mul, div_mul_eq_div_div, div_mul_eq_mul_div]

def rationalBlock (ω : Character G) (f : Test G) (p : S) : ℂ :=
  (∑' k, M.kernelTerm r ω f ⟨p, k⟩) / (tildeIota hG θ p.val.val : ℂ)

end EllipticMeasures

/-- The two regroupings at the beginning of the proof of Labesse V.2.1. -/
def RationalBlocksStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (M : EllipticMeasures hG θ) (Γ S : Set (EllipticPoint hG θ)),
      IsGamma hG θ Γ → IsSigma hG θ S →
      ∀ (r : GroupedClasses hG θ S → Γ), IsClassMap hG θ r →
      ∀ (ω : Character G) (f : Test G), TrivialOnRational ω → IsTest hG f →
        (∀ z, M.stableTerm r ω f z = M.term ω f (r z).val / j hG θ (r z).val.val) ∧
        HasSum (M.stableTerm r ω f) (∑' q : Γ, M.term ω f q.val) ∧
        (∀ p : S, Summable fun k => M.kernelTerm r ω f ⟨p, k⟩) ∧
        Summable (M.rationalBlock r ω f) ∧
        M.ellipticTrace Γ ω f = (jacobian θ : ℂ) * ∑' p : S, M.rationalBlock r ω f p

end Langlands.Stabilization.TwistedElliptic
