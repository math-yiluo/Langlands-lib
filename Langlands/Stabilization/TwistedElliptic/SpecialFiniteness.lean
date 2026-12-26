import Langlands.Stabilization.TwistedElliptic.PairExpansion
import Langlands.Stabilization.TwistedElliptic.SpecialSpace
import Langlands.Stabilization.TwistedElliptic.PrenormProof

/-! # Finiteness of the special classes meeting a compact set -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- Only finitely many stable classes of elliptic special points have an
adelic point with that special prenorm locally everywhere in `A_L · Ω`, for a
compact set `Ω`. This is a finiteness input for summability over individual
pairs in Labesse (2004), Theorem V.3.2. -/
def SpecialFinitenessStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ Ω : Set (AdelicGroupPoints F G), IsCompact Ω →
    ∃ Q : Set (Geom L.group), Q.Finite ∧
      ∀ {q : Geom L.group} (M : StableModel L q) (R : TorusResolution M.i)
        (P : Enlargement M R), M.Elliptic →
        (∃ (z : positiveTwistedCentre θ) (δ : AdelicGroupPoints F G),
          z.val * δ ∈ Ω ∧ P.LocallyEverywhere D δ) →
        ∃ r ∈ Q, D.StablyConjugateSpecial q r

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {ω : Character G}

namespace Enlargement.Volume

variable {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R}

theorem orbital_eq_zero (dx : P.Volume D) (κ : R.K) (f : Test G)
    (h : ∀ a : P.Space D, f (P.endpoint D a) = 0) : dx.orbital κ f = 0 := by
  let := dx.topology
  let := borel (P.Space D)
  have h0 : P.integrand D κ f = 0 := by
    funext a
    rw [Pi.zero_apply, ← norm_eq_zero, P.norm_integrand D κ f a, h a, norm_zero]
  unfold orbital
  rw [h0]
  exact integral_zero _ _

end Enlargement.Volume

namespace PairExpansion

variable (hG : IsConnectedReductive G) (H : Comparisons.{u})

include hG H

variable {P : Set (AdmissiblePair D)}

set_option maxHeartbeats 1200000 in
/-- Summability over the pairs of one stable class, from the summability of the
κ-orbital integrals at one special point of the class (V.3.1). -/
theorem summable_block (hP : IsPairSystem ω P) (f : Test G) (X : SpecialData D)
    (hx : X.Elliptic) (hs : Summable fun κ : X.R.Fibre D ω => X.dx.orbital κ.val f) :
    Summable fun B : Above hG H P (cls hG H X) => B.val.val.term f := by
  let V := Above hG H P (cls hG H X)
  have he := AdmissiblePair.equivalence hG H.pairs D
  have stable (B : V) : D.StablyConjugateSpecial X.point B.val.val.base.point :=
    Quotient.exact (show cls hG H X = project hG H B.val from B.property.symm)
  have lift (B : V) : ∃ κ : X.R.Fibre D ω, (X.pair κ.val).Equivalent B.val.val := by
    obtain ⟨y,hy⟩ := D.stable_iff_identifies.mp ((stable_equivalence hG H D).symm (stable B))
    obtain ⟨κ,hκ⟩ :=
      SpecialData.carries_exists hG H.pairs B.val.val.base X y hy B.val.val.character
    have hBκ : B.val.val.Equivalent (X.pair κ) := ⟨y,hκ⟩
    have hw := AdmissiblePair.matches_of_equivalent hG H.pairs H.bracket hBκ
      (hP.1 _ B.val.property).2
    exact ⟨⟨κ,hw⟩,he.symm hBκ⟩
  choose s hs' using lift
  have inj : Function.Injective s := by
    intro B B' e
    have hB' : (X.pair (s B).val).Equivalent B'.val.val := by
      rw [e]
      exact hs' B'
    exact Subtype.ext ((hP.2 (X.pair (s B).val) ⟨hx,(s B).property⟩).unique (hs' B) hB')
  have bound (B : V) : ‖B.val.val.term f‖ ≤ ‖X.dx.orbital (s B).val f‖ := by
    have e : X.dx.orbital (s B).val f = B.val.val.orbital f :=
      AdmissiblePair.orbital_eq hG H.pairs H.measure (hs' B) f
    rw [e]
    unfold AdmissiblePair.term
    rcases Nat.eq_zero_or_pos (B.val.val.base.pairIndex B.val.val.character) with h | h
    · simp [h]
    · rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr h)
  exact Summable.of_norm_bounded (hs.norm.comp_injective inj) bound

/-- Summability over the pairs above any class. -/
theorem summable_above (hP : IsPairSystem ω P) (f : Test G)
    (hs : ∀ X : SpecialData D, X.Elliptic →
      Summable fun κ : X.R.Fibre D ω => X.dx.orbital κ.val f)
    (c : Classes hG H D) : Summable fun B : Above hG H P c => B.val.val.term f := by
  rcases isEmpty_or_nonempty (Above hG H P c) with h | h
  · exact summable_empty
  · obtain ⟨B⟩ := h
    let X := B.val.val.base
    have hx : X.Elliptic := (hP.1 _ B.val.property).1
    have e : cls hG H X = c := B.property
    have h := summable_block hG H hP f X hx (hs X hx)
    rw [e] at h
    exact h

omit H in
/-- A nonzero term forces a point of the special space whose endpoint meets
`A_L · supp f` for the averaged test function. -/
theorem exists_of_term_ne_zero (hsp : SpecialSpaceStatement.{u})
    (dz : Measure (positiveTwistedCentre θ)) (f : Test G) (A : AdmissiblePair D)
    (hA : A.term (fixedAverage dz f) ≠ 0) :
    ∃ (z : positiveTwistedCentre θ) (δ : AdelicGroupPoints F G),
      z.val * δ ∈ tsupport f ∧ A.base.P.LocallyEverywhere D δ := by
  have ho : A.orbital (fixedAverage dz f) ≠ 0 := by
    intro h
    apply hA
    unfold AdmissiblePair.term
    rw [h, zero_div]
  have ha : ∃ a : A.base.P.Space D, fixedAverage dz f (A.base.P.endpoint D a) ≠ 0 := by
    by_contra! h
    exact ho (Enlargement.Volume.orbital_eq_zero A.base.dx A.character _ h)
  obtain ⟨a,ha⟩ := ha
  have hz : ∃ z : positiveTwistedCentre θ, f (z.val * A.base.P.endpoint D a) ≠ 0 := by
    by_contra! h
    apply ha
    unfold fixedAverage
    simp only [h, integral_zero]
  obtain ⟨z,hz⟩ := hz
  refine ⟨z, A.base.P.endpoint D a, subset_tsupport f hz, ?_⟩
  exact ((A.base.P.locallyEverywhere_iff D (hsp hG D A.base.P A.base.special).1
    A.base.special _).mpr ⟨a,rfl⟩)

/-- Only finitely many classes carry a nonzero term. -/
theorem finite_classes (hsp : SpecialSpaceStatement.{u}) (hfin : SpecialFinitenessStatement.{u})
    (he : ConnectedEnlargementStatement.{u}) (hθ : IsQuasiSemisimple θ 1)
    (hreg : SplitRegular θ) (hP : IsPairSystem ω P)
    (dz : Measure (positiveTwistedCentre θ)) (f : Test G) (hf : HasCompactSupport f) :
    {c : Classes hG H D | ∃ B : Above hG H P c,
      B.val.val.term (fixedAverage dz f) ≠ 0}.Finite := by
  obtain ⟨Q,hQ,hQ'⟩ := hfin hG D hθ hreg (tsupport f) hf.isCompact
  let Q' : Set (Geom L.group) := {r | r ∈ Q ∧ D.IsSpecialPoint r}
  have : Finite Q' := (hQ.subset fun _ h => h.1).to_subtype
  have hY (r : Q') : ∃ Y : SpecialData D, Y.point = r.val :=
    SpecialData.exists_of_special hG he H.measure r.val r.property.2
  choose Y hY using hY
  refine (Set.finite_range fun r : Q' => cls hG H (Y r)).subset ?_
  rintro c ⟨B,hB⟩
  let X := B.val.val.base
  have hx : X.Elliptic := (hP.1 _ B.val.property).1
  obtain ⟨r,hr,hst⟩ := hQ' X.model X.R X.P hx
    (exists_of_term_ne_zero hG hsp dz f B.val.val hB)
  have hsr : D.IsSpecialPoint r := by
    obtain ⟨_,B',_,hB',_,hb',_⟩ := hst
    exact ⟨B',hB',hb'⟩
  refine ⟨⟨r,hr,hsr⟩, ?_⟩
  have e : D.StablyConjugateSpecial X.point (Y ⟨r,hr,hsr⟩).point := by
    rw [hY]
    exact hst
  exact (Quotient.sound e).symm.trans B.property

/-- Summability over individual pairs in Theorem V.3.2. -/
theorem summable_pairs (hsp : SpecialSpaceStatement.{u}) (hfin : SpecialFinitenessStatement.{u})
    (he : ConnectedEnlargementStatement.{u}) (hθ : IsQuasiSemisimple θ 1)
    (hreg : SplitRegular θ) (hP : IsPairSystem ω P)
    (dz : Measure (positiveTwistedCentre θ)) (f : Test G) (hf : HasCompactSupport f)
    (hs : ∀ X : SpecialData D, X.Elliptic →
      Summable fun κ : X.R.Fibre D ω => X.dx.orbital κ.val (fixedAverage dz f)) :
    Summable fun A : P => A.val.term (fixedAverage dz f) := by
  classical
  let t := fun A : P => A.val.term (fixedAverage dz f)
  let s := fun c : Classes hG H D => {B : P | project hG H B = c}
  have hfc := finite_classes hG H hsp hfin he hθ hreg hP dz f hf
  refine Summable.of_norm ((summable_partition (s := s) (fun A => norm_nonneg (t A))
    (fun A => ⟨project hG H A, rfl, fun _ h => Eq.symm h⟩)).mpr ⟨?_, ?_⟩)
  · intro c
    exact (summable_above hG H hP _ hs c).norm
  · apply summable_of_hasFiniteSupport
    show (Function.support _).Finite
    refine hfc.subset ?_
    intro c hc
    by_contra hn
    apply hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hn
    show ∑' A : s c, ‖t A.val‖ = 0
    have h0 : (fun A : s c => ‖t A.val‖) = 0 := by
      funext A
      rw [Pi.zero_apply, norm_eq_zero]
      exact hn ⟨A.val, A.property⟩
    rw [h0]
    exact tsum_zero

/-- The Library statements from which Theorem V.3.2 is derived. -/
structure Inputs : Prop where
  comparisons : Comparisons.{u}
  specialPrenorm : SpecialPrenormStatement.{u}
  enlargement : ConnectedEnlargementStatement.{u}
  transport : RationalTransportStatement.{u}
  comparison : SpecialComparisonStatement.{u}
  classes : EllipticClassesStatement.{u}
  prestabilization : PrestabilizationStatement.{u}
  space : SpecialSpaceStatement.{u}
  finiteness : SpecialFinitenessStatement.{u}

end PairExpansion

/-- Theorem V.3.2, including summability over individual pairs, from its inputs. -/
theorem PairExpansion.of_inputs (H : PairExpansion.Inputs.{u}) : PairExpansionStatement.{u} := by
  intro F _ _ G hG θ L D hθ hreg ω hw
  refine ⟨PairExpansion.exists_system hG H.comparisons.pairs D ω, ?_⟩
  intro M N Γ P hΓ hP f hf
  have hs (X : SpecialData D) (hx : X.Elliptic) :=
    ((H.comparison hG D X.dx X.special hx hθ hreg X.normalized ω f hw hf).2 M.dz M.split).1
  have hsum := PairExpansion.summable_pairs hG H.comparisons H.space H.finiteness H.enlargement
    hθ hreg hP M.dz f hf.2.1 hs
  exact ⟨hsum, PairExpansion.expansion_of_summable hG H.comparisons prenorm H.specialPrenorm
    H.enlargement H.transport H.comparison H.classes H.prestabilization hθ hreg M N hΓ hP f hw hf
    hsum⟩

end Langlands.Stabilization.TwistedElliptic
