import Langlands.Stabilization.TwistedElliptic.PairExpansionFiniteSupport
import Langlands.Stabilization.TwistedElliptic.SpecialFinitenessProof
import Langlands.Stabilization.TwistedElliptic.SpecialPeriodicityProof
import Langlands.Stabilization.TwistedElliptic.SpecialPairsProof
import Langlands.Stabilization.TwistedElliptic.SpecialBracketProof
import Langlands.Stabilization.TwistedElliptic.SpecialIndexProof
import Langlands.Stabilization.TwistedElliptic.IdentifiesProof

/-! # Finite support for the elliptic pair expansion -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

namespace PairExpansion

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L} {ω : Character G}
  {P : Set (AdmissiblePair D)}

set_option maxHeartbeats 1400000

private theorem same_class {q r s : Geom L.group} (h : D.StablyConjugateSpecial q s)
    (k : D.StablyConjugateSpecial r s) : D.StablyConjugateSpecial q r := by
  obtain ⟨y, hy⟩ := D.stable_iff_identifies.mp h
  obtain ⟨z, hz⟩ := D.stable_iff_identifies.mp k
  exact D.stable_iff_identifies.mpr
    ⟨_, hy.trans hz.symm (LPair.cochain_ratio_mem_I_of_special specialCentre)⟩

variable (hG : IsConnectedReductive G)
include hG

/-- Choose one set of special data per stable class, then carry the characters
of an arbitrary system to the chosen data. -/
theorem exists_system_common_base (D : TwistedInnerForm θ L) (ω : Character G) :
    ∃ P : Set (AdmissiblePair D), IsPairSystem ω P ∧
      ∀ A B : P, D.StablyConjugateSpecial A.val.base.point B.val.base.point →
        A.val.base = B.val.base := by
  classical
  obtain ⟨S, hS⟩ := exists_system hG specialPairs D ω
  have he := AdmissiblePair.equivalence hG specialPairs D
  let s : Setoid (SpecialData D) := {
    r := fun X Y => D.StablyConjugateSpecial X.point Y.point
    iseqv := {
      refl := fun X => AdmissiblePair.stable (he.refl (X.pair 1))
      symm := by
        intro X Y h
        obtain ⟨y, hy⟩ := D.stable_iff_identifies.mp h
        exact D.stable_iff_identifies.mpr ⟨_, hy.symm⟩
      trans := by
        intro X Y Z h k
        obtain ⟨z, hz⟩ := D.stable_iff_identifies.mp k
        exact same_class h (D.stable_iff_identifies.mpr ⟨_, hz.symm⟩) } }
  let c (X : SpecialData D) := Quotient.mk s X
  have lift (B : S) : ∃ A : AdmissiblePair D, B.val.Equivalent A ∧
      A.base = (c B.val.base).out := by
    let X := (c B.val.base).out
    have h : D.StablyConjugateSpecial B.val.base.point X.point :=
      Quotient.exact (Quotient.out_eq (c B.val.base)).symm
    obtain ⟨y, hy⟩ := D.stable_iff_identifies.mp h
    obtain ⟨ν, hν⟩ := SpecialData.carries_exists hG specialPairs B.val.base X y hy B.val.character
    exact ⟨X.pair ν, ⟨y, hν⟩, rfl⟩
  choose a ha hb using lift
  refine ⟨Set.range a, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨B, rfl⟩
    have hg := hS.1 _ B.property
    exact ⟨(AdmissiblePair.elliptic_iff hG specialPairs (ha B)).mp hg.1,
      AdmissiblePair.matches_of_equivalent hG specialPairs specialBracket (ha B) hg.2⟩
  · intro A hg
    obtain ⟨B, hB, hu⟩ := hS.2 A hg
    refine ⟨⟨a B, Set.mem_range_self B⟩, he.trans hB (ha B), ?_⟩
    rintro ⟨_, C, rfl⟩ hC
    exact Subtype.ext (congrArg a (hu C (he.trans hC (he.symm (ha C)))))
  · rintro ⟨_, B, rfl⟩ ⟨_, C, rfl⟩ h
    change D.StablyConjugateSpecial (a B).base.point (a C).base.point at h
    have hc : c (a B).base = c (a C).base := Quotient.sound h
    change (a B).base = (a C).base
    rw [hb B, hb C] at hc ⊢
    exact congrArg Quotient.out ((Quotient.out_eq _).symm.trans (hc.trans (Quotient.out_eq _)))

private theorem finite_at_base (hP : IsPairSystem ω P) (X : SpecialData D)
    (dz : Measure (positiveTwistedCentre θ)) (f : Test G) (hf : IsTest hG f) :
    {A : P | A.val.base = X ∧ A.val.orbital (fixedAverage dz f) ≠ 0}.Finite := by
  have hp := (Enlargement.Volume.periodic_of_classEdge hG X.special
    X.R.finiteIndex_classEdge X.normalized hf).2 dz
  have hs := X.dx.finite_support ω (fixedAverage dz f) (specialBracket hG D X.R X.special).2.1 hp
  refine ((hs.image (fun κ : X.R.Fibre D ω => X.pair κ.val)).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨Y, κ⟩, hY⟩ ⟨h, hn⟩
  change Y = X at h
  subst Y
  exact ⟨⟨κ, (hP.1 _ hY).2⟩, hn, rfl⟩

/-- Geometric finiteness bounds the possible bases. Periodicity bounds
individual matching characters at each such base. -/
theorem finite_orbital_support (hθ : IsQuasiSemisimple θ 1) (hreg : SplitRegular θ)
    (hP : IsPairSystem ω P) (hb : ∀ A B : P,
      D.StablyConjugateSpecial A.val.base.point B.val.base.point → A.val.base = B.val.base)
    (dz : Measure (positiveTwistedCentre θ)) (f : Test G) (hf : IsTest hG f) :
    (Function.support fun A : P => A.val.orbital (fixedAverage dz f)).Finite := by
  obtain ⟨Q, hQ, hcover⟩ := specialFinitenessStatement hG D hθ hreg (tsupport f) hf.2.1.isCompact
  let T (r : Geom L.group) : Set P := {A | D.StablyConjugateSpecial A.val.base.point r ∧
    A.val.orbital (fixedAverage dz f) ≠ 0}
  have ht (r : Geom L.group) : (T r).Finite := by
    rcases Set.eq_empty_or_nonempty (T r) with hem | ⟨B, hB⟩
    · rw [hem]; exact Set.finite_empty
    refine (finite_at_base hG hP B.val.base dz f hf).subset ?_
    exact fun A hA => ⟨hb A B (same_class hA.1 hB.1), hA.2⟩
  refine (hQ.biUnion (fun r _ => ht r)).subset ?_
  intro A hA
  have hi := SpecialData.pairIndex_pos hG specialPairs specialIndex A.val.base A.val.character
  have hn : A.val.term (fixedAverage dz f) ≠ 0 :=
    div_ne_zero hA (Nat.cast_ne_zero.mpr hi.ne')
  obtain ⟨r, hr, hst⟩ := hcover A.val.base.model A.val.base.R A.val.base.P
    (hP.1 _ A.property).1 (exists_of_term_ne_zero hG specialSpaceStatement dz f A.val hn)
  exact Set.mem_iUnion₂.mpr ⟨r, hr, hst, hA⟩

private theorem transfer_support (hm : SpecialMeasureStatement.{u}) (hP : IsPairSystem ω P)
    {S : Set (AdmissiblePair D)} (hS : IsPairSystem ω S) (f : Test G)
    (hs : (Function.support fun B : S => B.val.orbital f).Finite) :
    (Function.support fun A : P => A.val.orbital f).Finite := by
  have he := AdmissiblePair.equivalence hG specialPairs D
  choose a ha using fun A : P => (hS.2 _ (hP.1 _ A.property)).exists
  have hi : Function.Injective a := by
    intro A B hab
    have heq : A.val.Equivalent B.val := he.trans (ha A) (he.symm (hab.symm ▸ ha B))
    exact (hP.2 _ (hP.1 _ A.property)).unique (he.refl _) heq
  refine (hs.preimage hi.injOn).subset ?_
  intro A hA
  change (a A).val.orbital f ≠ 0
  rw [← AdmissiblePair.orbital_eq hG specialPairs hm (ha A) f]
  exact hA

omit hG in
private theorem term_support (P : Set (AdmissiblePair D)) (f : Test G)
    (hs : (Function.support fun A : P => A.val.orbital f).Finite) :
    (Function.support fun A : P => A.val.term f).Finite ∧ Summable fun A : P => A.val.term f := by
  have ht : (Function.support fun A : P => A.val.term f).Finite := by
    refine hs.subset ?_
    intro A hA h
    apply hA
    change A.val.orbital f = 0 at h
    simp only [AdmissiblePair.term, h, zero_div]
  exact ⟨ht, summable_of_hasFiniteSupport ht⟩

end PairExpansion

open PairExpansion in
theorem pairExpansionFiniteSupport : PairExpansionFiniteSupportStatement.{u} := by
  intro F _ _ G hG θ L D hθ hreg ω
  obtain ⟨S, hS, hb⟩ := exists_system_common_base hG D ω
  have hs := finite_orbital_support hG hθ hreg hS hb
  refine ⟨⟨S, hS, fun dz f hf => term_support S _ (hs dz f hf)⟩, ?_⟩
  intro hm P hP dz f hf
  exact term_support P _ (transfer_support hG hm hP hS _ (hs dz f hf))

end Langlands.Stabilization.TwistedElliptic
