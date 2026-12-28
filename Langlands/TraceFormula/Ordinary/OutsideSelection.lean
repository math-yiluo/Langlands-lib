import Langlands.TraceFormula.Ordinary.OutsideRealization
import Langlands.TraceFormula.Ordinary.OutsideHeckeExpansion
import Langlands.TraceFormula.Ordinary.LabelExpansion

/-! # Outside Satake parameters selected by discrete tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

universe w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
  {V T : Finset (FinitePlace F)} {U : HeckeSpectrum F G} {L : AdelicLevels F G}
  {p : U.Family V} {q : U.Family T}

private theorem outside_anti (i : V ⊆ T) :
    CanonicalSelectedTrace.outside (G := G) L.L T ≤
      CanonicalSelectedTrace.outside (G := G) L.L V := by
  rintro x ⟨hx, hi, ho⟩
  refine ⟨hx, fun v hv => hi v (i hv), fun v _ => ?_⟩
  by_cases hv : v ∈ T
  · rw [hi v hv]
    exact (L.L v).one_mem
  · exact ho v hv

variable [LocallyOfFiniteType G.X.hom] {π : UnitaryClass.{0,0} (normOneSubgroup F G)}

/-- Compare both Hecke sums on the fixed vector for the smaller exceptional set. -/
theorem localValue_of_labels {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    {hG : IsConnectedReductive G} {ν ν' : CanonicalInfinitesimalCharacter F G hs}
    {c : L.Character V} {b : L.Character T} (i : V ⊆ T)
    (hc : π.HasLabel hG L.L V (heckeLabel hs V (L.away V) (ν, c)))
    (hp : AdelicLevels.Realizes c p)
    (hb : π.HasLabel hG L.L T (heckeLabel hs T (L.away T) (ν', b)))
    (v : FinitePlace F) (hv : v ∉ T) (g : _) :
    AdelicLevels.localValue c v g = AdelicLevels.localValue b v g := by
  have hv' : v ∉ V := fun h => hv (i h)
  obtain ⟨x, hx, hn, hf, -⟩ := hc.2.1
  have hf' : ∀ k ∈ CanonicalSelectedTrace.outside (G := G) L.L T,
      π.model.inflated hG k x = x := fun k hk => hf k (outside_anti i hk)
  have h₁ := hc.2.2.2
  have h₂ := hb.2.2.2
  rw [hp.level] at h₁ h₂ hf hf'
  obtain ⟨s, h⟩ := (U.character v (fun h => hv' (p.good h)) (p.value v hv')).1 g
  have e₁ := h₁ _ (ofPlace_mem_away hv' g) _ (U.transversal_ofPlace hv' h) x hx hf
  have e₂ := h₂ _ (ofPlace_mem_away hv g) _ (U.transversal_ofPlace hv h) x hx hf'
  rw [← atOnePlace_eq_ofPlace] at e₁ e₂
  exact smul_left_injective ℂ hn (e₁.symm.trans e₂)

variable [IsAffineHom G.X.hom] {D : DiscreteComponent.{w} F G} {t : ℝ}

/-- A family realizing the full away character of a label on the given class. -/
def Selected (D : DiscreteComponent.{w} F G) (L : AdelicLevels F G)
    (π : UnitaryClass.{0,0} (normOneSubgroup F G)) (p : U.Family V) : Prop :=
  ∃ (ν : CanonicalInfinitesimalCharacter F G D.data.induction.hsmooth) (c : L.Character V),
    π.HasLabel D.data.induction.hG L.L V
      (heckeLabel D.data.induction.hsmooth V (L.away V) (ν, c)) ∧ AdelicLevels.Realizes c p

theorem Selected.restrict_eq (hp : Selected D L π p) (i : V ⊆ T)
    (hq : Selected D L π q) : p.restrict i = q := by
  obtain ⟨ν, c, hc, h⟩ := hp
  obtain ⟨ν', b, hb, h'⟩ := hq
  exact family_eq_of_localValue h h' i (localValue_of_labels i hc h hb)

theorem Selected.unique (hp : Selected D L π p) {r : U.Family V} (hr : Selected D L π r) :
    p = r :=
  hp.restrict_eq (Finset.Subset.refl V) hr

theorem Selected.restrict (hp : Selected D L π p) (i : V ⊆ T)
    (ho : OutsideAlgebra.SphericalOff L T) : Selected D L π (p.restrict i) := by
  obtain ⟨ν, c, hc, h⟩ := hp
  obtain ⟨x, hx, hn, hf, -⟩ := hc.2.1
  have ht : π.OutsideFixed D.data.induction.hG L T :=
    ⟨x, hx, hn, fun k hk => hf k (outside_anti i hk)⟩
  obtain ⟨b, hb⟩ := π.exists_heckeLabel D.data.induction.hG L T ν hc.infinitesimal ht
    (OutsideAlgebra.commutative L T ho)
  refine ⟨ν, b, hb, realizes_of_single h.level hb ?_⟩
  intro v hv g
  exact (localValue_of_labels i hc h hb v hv g).symm.trans
    (h.single v (fun hv' => hv (i hv')) g)

theorem Selected.toClass_eq (hp : Selected D L π p) (hq : Selected D L π q)
    (ho : OutsideAlgebra.SphericalOff L (V ∪ T)) : p.toClass = q.toClass := by
  have ep := hp.restrict (Finset.subset_union_left (s₂ := T)) ho
  have eq := hq.restrict (Finset.subset_union_right (s₁ := V)) ho
  calc
    p.toClass = (p.restrict (Finset.subset_union_left (s₂ := T))).toClass :=
      Quotient.sound (Filter.Eventually.of_forall fun _ _ _ => rfl)
    _ = (q.restrict (Finset.subset_union_right (s₁ := V))).toClass :=
      congrArg HeckeSpectrum.Family.toClass (ep.unique eq)
    _ = q.toClass := Quotient.sound (Filter.Eventually.of_forall fun _ _ _ => rfl)

attribute [local instance] DiscreteComponent.haar

theorem existsUnique_of_test (hS : U.SatakeSurjective) (hg : U.bad ⊆ V) (hK : L.L = U.K)
    (ho : OutsideAlgebra.SphericalOff L V) (hπ : π ∈ D.support t) (B : D.A.Level)
    (hB : B.MatchesOutside L V) (f : B.space) (hn : π.character D.dg (B.lift f).val ≠ 0) :
    ∃! q : U.Family V, Selected D L π q := by
  obtain ⟨s, hs, -⟩ := D.label_of_nonzero L V t B hB ho f π hπ hn
  obtain ⟨⟨ν, c⟩, he⟩ := s.property.1.1
  rw [← he] at hs
  obtain ⟨q, hq, -⟩ := existsUnique_realizes hS hg hK hs
  have h : Selected D L π q := ⟨ν, c, hs, hq⟩
  exact ⟨q, h, fun r hr => hr.unique h⟩

theorem Selected.spherical (hp : Selected D L π p) : Spherical p := by
  obtain ⟨ν, c, hc, h⟩ := hp
  exact spherical_of_realizes hc h

theorem Selected.unitary (hp : Selected D L π p) (hu : HermitianTransform U) : Unitary p :=
  hp.spherical.unitary hu

theorem Selected.finiteOrder {J : Type*} {S : Finset J} {W : S → Weight U}
    (hp : Selected D L π p) (hg : ∀ β, ∃ n k, (W β).CoefficientGrowth V n k)
    (hc : ∀ β, HasContinuation (product (W β) p)) : FiniteOrder W p :=
  hp.spherical.finiteOrder hg hc

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
