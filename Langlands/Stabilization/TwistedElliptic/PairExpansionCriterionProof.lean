import Langlands.Stabilization.TwistedElliptic.PairExpansionCriterion
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormComparisonProof
import Langlands.Stabilization.TwistedElliptic.RationalElliptic
import Langlands.Stabilization.TwistedElliptic.ConnectedEnlargementProof
import Langlands.Stabilization.TwistedElliptic.SpecialIndexProof
import Langlands.Stabilization.TwistedElliptic.SpecialBracketProof
import Langlands.Stabilization.TwistedElliptic.EllipticClassesProof

/-! # Reindexing the classes which admit special prenorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

namespace PairExpansion

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  (hG : IsConnectedReductive G) (H : Comparisons.{u})
  {S Γ : Set (EllipticPoint hG θ)} {P : Set (AdmissiblePair D)} {ω : Character G}

/-- Ellipticity transfers along a specified special prenorm using inner
descent at that witness. -/
theorem elliptic_of_witness (p : EllipticPoint hG θ) (X : SpecialData D)
    (hx : D.SpecialPrenorm p.val X.point) : X.Elliptic := by
  obtain ⟨A, hA, ha, w, hw, hw'⟩ := hx
  have hi := (specialInner hG θ L D p.val A ha ⟨w, hw, hw'⟩).2 w hw hw'
  rw [hA] at hi
  exact (rationalElliptic hG D X.model p.val w
    ⟨hw.trans hA, ⟨A, hA, ha, hw'⟩, p.property.1, hi⟩).mp p.property

include H

set_option maxHeartbeats 1200000 in
/-- The special blocks sum to the subseries indexed by the rational
representatives admitting a special prenorm. -/
theorem sum_realized_blocks (hS : IsSigma hG θ S) (hP : IsPairSystem ω P)
    (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (f : Test G)
    (hc : ∀ X : SpecialData D, X.Elliptic → X.dx.Comparison ω (fixedAverage M.dz f) hG)
    (hs : Summable fun p : S => M.characterBlock N ω f p.val) :
    HasSum (block hG H P (fixedAverage M.dz f))
      (∑' p : {p : S // ∃ q, D.SpecialPrenorm p.val.val q},
        M.characterBlock N ω f p.val.val) := by
  let T : Set S := {p | ∃ q, D.SpecialPrenorm p.val.val q}
  have hex (p : T) : ∃ X : SpecialData D, D.SpecialPrenorm p.val.val.val X.point := by
    obtain ⟨q, hq⟩ := p.property
    have h : D.IsSpecialPoint q := by
      obtain ⟨A, hA, ha, _⟩ := hq
      exact ⟨A, hA, ha⟩
    obtain ⟨X, hX⟩ := SpecialData.exists_of_special hG connectedEnlargement H.measure q h
    exact ⟨X, by rw [hX]; exact hq⟩
  choose X hX using hex
  let r (p : T) := cls hG H (X p)
  have eqv (p q : T) : StablyConjugate hG θ p.val.val.val q.val.val.val ↔ r p = r q := by
    rw [D.stable_iff_stablyConjugateSpecial hG (hX p) (hX q)]
    exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  have inj : Function.Injective r := by
    intro p q e
    exact Subtype.ext ((hS p.val.val).unique ((eqv p p).mpr rfl) ((eqv p q).mpr e))
  have zero (c : Classes hG H D) (hn : c ∉ Set.range r) :
      block hG H P (fixedAverage M.dz f) c = 0 := by
    by_contra hz
    have : Nonempty (Above hG H P c) := by
      by_contra! h
      exact hz (by unfold block; exact tsum_empty)
    obtain ⟨B⟩ := this
    let Y := B.val.val.base
    have hy : Y.Elliptic := (hP.1 _ B.val.property).1
    have hcY := hc Y hy
    have hy' : Y.dx.characterSum ω (fixedAverage M.dz f) ≠ 0 := by
      intro h
      apply hz
      rw [← show cls hG H Y = c from B.property, block_eq hG H hP _ Y hy hcY.1, h, zero_div]
    obtain ⟨p, hpY⟩ := hcY.2.1 hy'
    obtain ⟨q, hq, _⟩ := hS p
    have hqY := D.specialPrenorm_of_stablyConjugate hG hq hpY
    let t : T := ⟨q, Y.point, hqY⟩
    have e : cls hG H Y = r t :=
      Quotient.sound ((D.stable_iff_stablyConjugateSpecial hG hpY (hX t)).mp hq)
    exact hn ⟨t, e.symm.trans B.property⟩
  refine (inj.hasSum_iff zero).mp ((hs.subtype T).hasSum.congr_fun ?_)
  intro p
  have hy := elliptic_of_witness hG p.val.val (X p) (hX p)
  have hx := hc (X p) hy
  change block hG H P _ (cls hG H (X p)) = _
  rw [block_eq hG H hP _ _ hy hx.1, SpecialData.index_rational hG H.index _ _ (hX p),
    Enlargement.Volume.averaged_eq _ _ _ M N hx p.val.val (hX p)]
  rfl

set_option maxHeartbeats 1200000 in
/-- The individual pairs form a summable family. The trace is the twisted
coefficient times their sum plus the same coefficient times the rational
subseries with no special prenorm. -/
theorem trace_eq_add (hc : SpecialComparisonStatement.{u})
    (hs : PrestabilizationStatement.{u}) (hfin : SpecialFinitenessStatement.{u})
    (hθ : IsQuasiSemisimple θ 1) (hreg : SplitRegular θ)
    (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (hΓ : IsGamma hG θ Γ) (hS : IsSigma hG θ S) (hP : IsPairSystem ω P)
    (f : Test G) (hw : TrivialOnRational ω) (hf : IsTest hG f) :
    (Summable fun A : P => A.val.term (fixedAverage M.dz f)) ∧
    M.ellipticTrace Γ ω f = (M.twistedTau N : ℂ) *
      ((∑' A : P, A.val.term (fixedAverage M.dz f)) +
        ∑' p : {p : S // ¬ ∃ q, D.SpecialPrenorm p.val.val q},
          M.characterBlock N ω f p.val.val) := by
  obtain ⟨_, hblocks, htrace⟩ := ((hs hG θ hθ hreg).2 M N).2 Γ S hΓ hS ω f hw hf
  have hspecial (X : SpecialData D) (hx : X.Elliptic) :=
    (hc hG D X.dx X.special hx hθ hreg X.normalized ω f hw hf).2 M.dz M.split
  have hsum := summable_pairs hG H specialSpaceStatement hfin connectedEnlargement
    hθ hreg hP M.dz f hf.2.1 (fun X hx => (hspecial X hx).1)
  have hb := sum_realized_blocks hG H hS hP M N f hspecial hblocks
  have h := hb.unique (hsum.hasSum.tsum_fiberwise (project hG H (P := P)))
  let T : Set S := {p | ∃ q, D.SpecialPrenorm p.val.val q}
  refine ⟨hsum, htrace.trans (congrArg ((M.twistedTau N : ℂ) * ·) ?_)⟩
  rw [← h]
  exact ((hblocks.subtype T).tsum_add_tsum_compl (hblocks.subtype Tᶜ)).symm

end PairExpansion

/-- Under the comparison, prestabilization and finiteness hypotheses, the
remaining condition for the pair expansion is exactly the vanishing of
the complementary rational subseries. -/
theorem pairExpansionCriterion : PairExpansionCriterionStatement.{u} := by
  intro hp hm hc hs hfin
  let H : PairExpansion.Comparisons.{u} := ⟨hp, specialIndex, specialBracket, hm⟩
  constructor
  · intro he F _ _ G hG θ L D hθ hreg M N S hS ω f hw hf
    obtain ⟨Γ, hΓ⟩ := (ellipticClasses hG θ).2.1
    obtain ⟨h, ht⟩ := he hG D hθ hreg ω hw
    obtain ⟨P, hP⟩ := h
    have ha := (PairExpansion.trace_eq_add hG H hc hs hfin hθ hreg M N hΓ hS hP f hw hf).2
    have hb := (ht M N Γ P hΓ hP f hf).2
    have hn : (M.twistedTau N : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((hs hG θ hθ hreg).2 M N).1.ne'
    exact add_eq_left.mp (mul_left_cancel₀ hn (ha.symm.trans hb))
  · intro hz F _ _ G hG θ L D hθ hreg ω hw
    refine ⟨PairExpansion.exists_system hG hp D ω, ?_⟩
    intro M N Γ P hΓ hP f hf
    obtain ⟨S, hS⟩ := (ellipticClasses hG θ).2.2.1
    obtain ⟨hsum, he⟩ := PairExpansion.trace_eq_add hG H hc hs hfin hθ hreg M N hΓ hS hP f hw hf
    rw [hz hG D hθ hreg M N S hS ω f hw hf, add_zero] at he
    exact ⟨hsum, he⟩

end Langlands.Stabilization.TwistedElliptic
