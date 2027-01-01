import Langlands.Stabilization.TwistedElliptic.ParameterBlocks
import Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

/-! # Sums over a selection of ordinary MW parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace MW

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  (D : TwistedInnerForm θ L) (A : Frame L)
  {P : Set (AdmissiblePair D)} {Γ S : Set (EllipticPoint hG θ)}

/-- All labels of elliptic special models. No rationality is required here. -/
def specialLabels : Set (Stab A D) :=
  {t | ∃ Y : SpecialData D, Y.Elliptic ∧ t = specialLabel A Y}

/-- The part admitting an elliptic admissible triple. This includes the entire
parameter as soon as one triple exists. -/
def tripleLabels : Set (Stab A D) :=
  {t | ∃ U : AdmissibleTriple D, t = specialLabel A U.pair.base}

theorem tripleLabels_subset : tripleLabels D A ⊆ specialLabels D A := by
  rintro t ⟨U, h⟩
  exact ⟨U.pair.base, U.elliptic, h⟩

theorem mem_tripleLabels_iff (p : EllipticPoint hG θ) :
    ellipticLabel D A p ∈ tripleLabels D A ↔
      ∃ U : AdmissibleTriple D, D.SpecialPrenorm p.val U.pair.base.point :=
  exists_congr fun U => ellipticLabel_eq_specialLabel_iff D A p U.pair.base

theorem mem_specialLabels_iff (hm : SpecialMeasureStatement.{u}) (p : EllipticPoint hG θ) :
    ellipticLabel D A p ∈ specialLabels D A ↔ ∃ q, D.SpecialPrenorm p.val q := by
  constructor
  · rintro ⟨Y, _, hy⟩
    exact ⟨Y.point, (ellipticLabel_eq_specialLabel_iff D A p Y).mp hy⟩
  · rintro ⟨q, hq⟩
    have h : D.IsSpecialPoint q := by
      obtain ⟨B, hb, hs, _⟩ := hq
      exact ⟨B, hb, hs⟩
    obtain ⟨Y, hy⟩ := SpecialData.exists_of_special hG connectedEnlargement hm q h
    rw [← hy] at hq
    exact ⟨Y, PairExpansion.elliptic_of_witness hG p Y hq,
      (ellipticLabel_eq_specialLabel_iff D A p Y).mpr hq⟩

private theorem hasSum_selected {α β : Type*} (l : α → β) (C : Set β)
    {g : α → ℂ} (hs : Summable g) (v : β → ℂ)
    (eq : ∀ t ∈ C, (∑' a : {a // l a = t}, g a.val) = v t) :
    HasSum (fun a : {a // l a ∈ C} => g a.val) (∑' t : C, v t.val) := by
  let π (a : {a // l a ∈ C}) : C := ⟨l a.val, a.property⟩
  have h := (hs.subtype (l ⁻¹' C)).hasSum
  have ht := h.tsum_fiberwise π
  suffices he : HasSum (fun t : C => v t.val) (∑' a : {a // l a ∈ C}, g a.val) by
    rw [he.tsum_eq]
    exact h
  refine ht.congr_fun fun t => ?_
  let e : {a // π a = t} ≃ {a // l a = t.val} :=
    { toFun := fun a => ⟨a.val.val, congrArg Subtype.val a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.symm ▸ t.property⟩, Subtype.ext a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((e.tsum_eq (fun a => g a.val)).trans (eq t.val t.property)).symm

variable (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (ω : Character G) (f : Test G)

/-- A selected subseries can be calculated on the original rational representatives. -/
theorem hasSum_rationalOn (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hw : TrivialOnRational ω) (hf : IsTest hG f) (C : Set (Stab A D)) :
    HasSum (fun q : {q : Γ // ellipticLabel D A q.val ∈ C} =>
      M.term ω f q.val.val / ((M.ambientTau : ℂ) / N.index))
      (∑' t : C, normalizedValue D A M N ω f Γ t.val) := by
  have h := ((rationalExpansion hG θ hθ hs).2.2 M Γ hΓ ω f hw hf).2.2.1
  refine hasSum_selected (fun q : Γ => ellipticLabel D A q.val) C
    (h.div_const ((M.ambientTau : ℂ) / N.index)) _ fun t _ => ?_
  exact tsum_div_const

/-- With the Fourier comparison the same value is the sum over selected stable classes. -/
theorem hasSum_stableOn (he : OrbitalSignStatement.{u}) (hp : OrbitalPoissonStatement.{u})
    (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ) (hΓ : IsGamma hG θ Γ)
    (hS : IsSigma hG θ S) (hw : TrivialOnRational ω) (hf : IsTest hG f) (C : Set (Stab A D)) :
    HasSum (fun p : {p : S // ellipticLabel D A p.val ∈ C} => M.characterBlock N ω f p.val.val)
      (∑' t : C, normalizedValue D A M N ω f Γ t.val) := by
  let l (p : {p : S // ellipticLabel D A p.val ∈ C}) : C :=
    ⟨ellipticLabel D A p.val.val, p.property⟩
  have hi : Function.Injective l := fun _ _ e =>
    Subtype.ext (ellipticLabel_injective D A hS (congrArg Subtype.val e))
  have hz (t : C) (ht : t ∉ Set.range l) : normalizedValue D A M N ω f Γ t.val = 0 := by
    apply normalizedValue_eq_zero
    intro p h
    obtain ⟨q, hq, _⟩ := hS p
    have e := ((ellipticLabel_eq_iff D A _ _).mpr hq).symm.trans h
    exact ht ⟨⟨q, e.symm ▸ t.property⟩, Subtype.ext e⟩
  have h := (normalizedValue_summable D A M N ω f hθ hs hΓ hw hf).subtype C
  refine ((hi.hasSum_iff hz).mpr h.hasSum).congr_fun fun p => ?_
  exact (normalizedValue_eq_characterBlock D A M N ω f he hp hθ hs hΓ hS hw hf p.val).symm

variable {D ω}

/-- On a set of whole elliptic special parameters one can sum the individual
pairs, retaining all the characters and pair indices over a selected label. -/
theorem hasSum_pairsOn (hm : SpecialMeasureStatement.{u}) (hc : SpecialComparisonStatement.{u})
    (he : OrbitalSignStatement.{u}) (hp : OrbitalPoissonStatement.{u})
    (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ) (hΓ : IsGamma hG θ Γ)
    (hP : IsPairSystem ω P) (hw : TrivialOnRational ω) (hf : IsTest hG f)
    {C : Set (Stab A D)} (hC : C ⊆ specialLabels D A) :
    HasSum (fun B : {B : P // specialLabel A B.val.base ∈ C} =>
      B.val.val.term (fixedAverage M.dz f)) (∑' t : C, normalizedValue D A M N ω f Γ t.val) := by
  have h := ((pairExpansionFiniteSupport hG D hθ hs ω).2 hm P hP M.dz f hf).2
  refine hasSum_selected (fun B : P => specialLabel A B.val.base) C h _ fun t ht => ?_
  obtain ⟨Y, hy, rfl⟩ := hC ht
  have hx := (hc hG D Y.dx Y.special hy hθ hs Y.normalized ω f hw hf).2 M.dz M.split
  exact (normalizedValue_eq_pairValue A M N f hm he hp hθ hs hΓ hP hw hf Y hy hx).symm

end MW
end Langlands.Stabilization.TwistedElliptic
