import Langlands.Stabilization.TwistedElliptic.SpecialIndex

/-! # The expansion over elliptic admissible pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

namespace PairExpansion

private theorem collect {U V : Type*} (r : U → V) (n : V → ℕ) (d : ℕ) (e : V → ℕ)
    (hn : ∀ v, 0 < n v) (hc : ∀ v, Nat.card {x // r x = v} = n v)
    (hd : ∀ v, d = n v * e v) (f : U → ℂ) (g : V → ℂ) (hs : Summable f)
    (h : ∀ x, f x = g (r x)) : (∑' v, g v / e v) = (∑' x, f x) / d := by
  classical
  have hh := (hs.div_const (d : ℂ)).hasSum.tsum_fiberwise r
  rw [tsum_div_const] at hh
  refine HasSum.tsum_eq (hh.congr_fun ?_)
  intro v
  let s := {x | r x = v}
  have : Finite s := Nat.finite_of_card_ne_zero ((hc v).trans_ne (hn v).ne')
  let _ := Fintype.ofFinite s
  have card : Fintype.card s = n v := Nat.card_eq_fintype_card.symm.trans (hc v)
  have hv (x : s) : f x.val = g v := (h x.val).trans (congrArg g x.property)
  change g v / e v = ∑' x : s, f x.val / d
  rw [tsum_fintype]
  simp only [hv, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, hd v, Nat.cast_mul]
  rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (hn v).ne')]

private theorem representatives {U : Type*} (E : U → U → Prop) (he : Equivalence E)
    (P : U → Prop) : ∃ S : Set U, (∀ x ∈ S, P x) ∧ ∀ x, P x → ∃! y : S, E x y.val := by
  let s : Setoid {x // P x} := ⟨fun x y => E x.val y.val,
    ⟨fun _ => he.refl _, fun h => he.symm h, fun h k => he.trans h k⟩⟩
  let rep (c : Quotient s) : U := c.out.val
  refine ⟨Set.range rep, ?_, ?_⟩
  · rintro _ ⟨c,rfl⟩
    exact c.out.property
  · intro x hx
    let c := Quotient.mk s ⟨x,hx⟩
    refine ⟨⟨rep c,c,rfl⟩, Quotient.exact c.out_eq.symm, ?_⟩
    rintro ⟨_,d,rfl⟩ hd
    have h : c = d := (Quotient.sound (s := s) (a := ⟨x,hx⟩) (b := d.out) hd).trans d.out_eq
    exact Subtype.ext (congrArg rep h.symm)

private theorem count {U V : Type*} (R : U → V → Prop)
    (h : ∀ x, ∃! y, R x y) (h' : ∀ y, ∃! x, R x y) : Nat.card U = Nat.card V := by
  choose f hf using fun x => (h x).exists
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y e
    exact (h' (f y)).unique (e ▸ hf x) (hf y)
  · intro y
    obtain ⟨x,hx⟩ := (h' y).exists
    exact ⟨x,(h x).unique (hf x) hx⟩

end PairExpansion

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {ω : Character G}

namespace AdmissiblePair

def Good (ω : Character G) (A : AdmissiblePair D) : Prop := A.base.Elliptic ∧ A.Matches ω

def term (A : AdmissiblePair D) (f : Test G) : ℂ :=
  A.orbital f / (A.base.pairIndex A.character : ℂ)

theorem stable {A B : AdmissiblePair D} (h : A.Equivalent B) :
    D.StablyConjugateSpecial A.base.point B.base.point := by
  obtain ⟨y,_,hc,_⟩ := h
  exact D.stable_iff_identifies.mpr ⟨y,hc.1⟩

end AdmissiblePair

/-- One representative of every elliptic admissible pair class with bracket `ω`. -/
def IsPairSystem (ω : Character G) (P : Set (AdmissiblePair D)) : Prop :=
  (∀ A ∈ P, AdmissiblePair.Good ω A) ∧
  ∀ A, AdmissiblePair.Good ω A → ∃! B : P, A.Equivalent B.val

namespace PairExpansion

theorem exists_system (hG : IsConnectedReductive G) (ht : SpecialPairsStatement.{u})
    (D : TwistedInnerForm θ L) (ω : Character G) :
    ∃ P : Set (AdmissiblePair D), IsPairSystem ω P :=
  representatives _ (AdmissiblePair.equivalence hG ht D) (AdmissiblePair.Good ω)

/-- Inputs for changing representatives within one stable class. -/
structure Comparisons : Prop where
  pairs : SpecialPairsStatement.{u}
  index : SpecialIndexStatement.{u}
  bracket : SpecialBracketStatement.{u}
  measure : SpecialMeasureStatement.{u}

variable (hG : IsConnectedReductive G) (H : Comparisons.{u})

include hG H

theorem stable_equivalence (D : TwistedInnerForm θ L) :
    Equivalence (fun X Y : SpecialData D => D.StablyConjugateSpecial X.point Y.point) where
  refl X := AdmissiblePair.stable (A := X.pair 1) (B := X.pair 1)
    ((AdmissiblePair.equivalence hG H.pairs D).refl _)
  symm := by
    intro X Y h
    obtain ⟨y,hy⟩ := D.stable_iff_identifies.mp h
    obtain ⟨ν,hν⟩ := SpecialData.carries_exists hG H.pairs X Y y hy 1
    exact AdmissiblePair.stable (AdmissiblePair.equivalence hG H.pairs D |>.symm
      (x := X.pair 1) (y := Y.pair ν) ⟨y,hν⟩)
  trans := by
    intro X Y Z h k
    obtain ⟨y,hy⟩ := D.stable_iff_identifies.mp h
    obtain ⟨z,hz⟩ := D.stable_iff_identifies.mp k
    obtain ⟨ν,hν⟩ := SpecialData.carries_exists hG H.pairs X Y y hy 1
    obtain ⟨ρ,hρ⟩ := SpecialData.carries_exists hG H.pairs Y Z z hz ν
    exact AdmissiblePair.stable (A := X.pair 1) (B := Z.pair ρ)
      ⟨y*z,AdmissiblePair.carries_mul hG H.pairs hν hρ⟩

def pointSetoid (hG : IsConnectedReductive G) (H : Comparisons.{u}) (D : TwistedInnerForm θ L) :
    Setoid (SpecialData D) :=
  ⟨fun X Y => D.StablyConjugateSpecial X.point Y.point, stable_equivalence hG H D⟩

abbrev Classes (hG : IsConnectedReductive G) (H : Comparisons.{u}) (D : TwistedInnerForm θ L) :=
  Quotient (pointSetoid hG H D)

def cls (hG : IsConnectedReductive G) (H : Comparisons.{u}) (X : SpecialData D) :
    Classes hG H D := Quotient.mk _ X

variable {P : Set (AdmissiblePair D)}

def project (hG : IsConnectedReductive G) (H : Comparisons.{u}) (B : P) :
    Classes hG H D := cls hG H B.val.base

abbrev Above (hG : IsConnectedReductive G) (H : Comparisons.{u}) (P : Set (AdmissiblePair D))
    (c : Classes hG H D) := {B : P // project hG H B = c}

set_option maxHeartbeats 1800000 in
private theorem fibre_card (X : SpecialData D) (B : AdmissiblePair D)
    (hB : D.StablyConjugateSpecial X.point B.base.point) (hb : B.Matches ω)
    {V : Type*} (r : X.R.Fibre D ω → V) (v : V)
    (hr : ∀ κ, r κ = v ↔ (X.pair κ.val).Equivalent B) :
    Nat.card {κ // r κ = v} = B.base.multiplicity B.character := by
  obtain ⟨y,hy⟩ := D.stable_iff_identifies.mp hB
  have he := AdmissiblePair.equivalence hG H.pairs D
  apply count (U := {κ // r κ = v}) (V := B.base.Orbit B.character)
    (fun κ ν => (X.pair κ.val.val).Carries (B.base.pair ν.val) y)
  · intro κ
    obtain ⟨ν,hν⟩ := SpecialData.carries_exists hG H.pairs X B.base y hy κ.val.val
    have hBκ := he.symm ((hr _).mp κ.property)
    refine ⟨⟨ν,he.trans hBκ (show (X.pair κ.val.val).Equivalent (B.base.pair ν) from
      ⟨y,hν⟩)⟩,hν,?_⟩
    intro ρ hρ
    exact Subtype.ext (SpecialData.carries_unique X B.base y hρ hν)
  · intro ν
    obtain ⟨C,hC⟩ := ((H.pairs hG D X).2 B.base y).1 hy
    have hy' := (((H.pairs hG D X).2 B.base y).2 C hC).2.2.1.1
    obtain ⟨κ,hκ⟩ := SpecialData.carries_exists hG H.pairs B.base X y⁻¹ hy' ν.val
    have hBκ : B.Equivalent (X.pair κ) := he.trans ν.property
      (show (B.base.pair ν.val).Equivalent (X.pair κ) from ⟨y⁻¹,hκ⟩)
    have hw := AdmissiblePair.matches_of_equivalent hG H.pairs H.bracket hBκ hb
    have hκ' := AdmissiblePair.carries_inv hG H.pairs hκ
    rw [inv_inv] at hκ'
    refine ⟨⟨⟨κ,hw⟩,(hr _).mpr (he.symm hBκ)⟩,hκ',?_⟩
    intro ρ hρ
    exact Subtype.ext (Subtype.ext (SpecialData.carries_unique B.base X y⁻¹
      (AdmissiblePair.carries_inv hG H.pairs hρ) hκ))

def block (hG : IsConnectedReductive G) (H : Comparisons.{u}) (P : Set (AdmissiblePair D))
    (f : Test G) (c : Classes hG H D) : ℂ := ∑' B : Above hG H P c, B.val.val.term f

set_option maxHeartbeats 1200000 in
theorem block_eq (hP : IsPairSystem ω P) (f : Test G) (X : SpecialData D) (hx : X.Elliptic)
    (hs : Summable fun κ : X.R.Fibre D ω => X.dx.orbital κ.val f) :
    block hG H P f (cls hG H X) = X.dx.characterSum ω f / (X.index : ℂ) := by
  let V := Above hG H P (cls hG H X)
  have pick (κ : X.R.Fibre D ω) : ∃ B : V, (X.pair κ.val).Equivalent B.val.val := by
    obtain ⟨B,hB⟩ := (hP.2 (X.pair κ.val) ⟨hx,κ.property⟩).exists
    have e : cls hG H X = project hG H B := Quotient.sound (AdmissiblePair.stable hB)
    exact ⟨⟨B,e.symm⟩,hB⟩
  choose r hr using pick
  have unique (κ : X.R.Fibre D ω) (B : V) :
      r κ = B ↔ (X.pair κ.val).Equivalent B.val.val := by
    refine ⟨fun h => h ▸ hr κ, fun h => Subtype.ext ?_⟩
    exact (hP.2 (X.pair κ.val) ⟨hx,κ.property⟩).unique (hr κ) h
  have stable (B : V) : D.StablyConjugateSpecial X.point B.val.val.base.point :=
    Quotient.exact (show cls hG H X = project hG H B.val from B.property.symm)
  refine collect r (fun B => B.val.val.base.multiplicity B.val.val.character) X.index
    (fun B => B.val.val.base.pairIndex B.val.val.character)
    (fun B => SpecialData.multiplicity_pos hG H.pairs H.index _ _) ?_ ?_
    (fun κ => X.dx.orbital κ.val f) (fun B => B.val.val.orbital f) hs ?_
  · intro B
    exact fibre_card hG H X B.val.val (stable B) (hP.1 _ B.val.property).2 r B
      (fun κ => unique κ B)
  · intro B
    exact (SpecialData.index_eq hG H.index X _ (stable B)).trans
      (SpecialData.index_factor hG H.pairs H.index _ _)
  · intro κ
    exact AdmissiblePair.orbital_eq hG H.pairs H.measure (hr κ) f

theorem prenorm_class (hp : PrenormStatement.{u}) (hs : SpecialPrenormStatement.{u})
    (p q : EllipticPoint hG θ)
    (X Y : SpecialData D) (hx : D.SpecialPrenorm p.val X.point)
    (hy : D.SpecialPrenorm q.val Y.point) :
    StablyConjugate hG θ p.val q.val ↔ cls hG H X = cls hG H Y := by
  obtain ⟨A,hA,ha,ha'⟩ := hx
  obtain ⟨B,hB,hb,hb'⟩ := hy
  constructor
  · intro h
    have h' : D.StablyConjugateSpecial X.point Y.point :=
      ⟨A,B,hA,hB,ha,hb,((hp L).2 hG θ D).2 p.val q.val A B ha' hb' |>.mp h⟩
    exact Quotient.sound h'
  · intro h
    have h' : D.StablyConjugateSpecial X.point Y.point := Quotient.exact h
    exact (((hs hG θ L D).2 p.val p.property.1).2 q.val q.property.1).mpr
      ⟨X.point,Y.point,⟨A,hA,ha,ha'⟩,⟨B,hB,hb,hb'⟩,h'⟩

theorem exists_models (hp : SpecialPrenormStatement.{u}) (he : ConnectedEnlargementStatement.{u})
    (D : TwistedInnerForm θ L) (p : EllipticPoint hG θ) :
    ∃ X : SpecialData D, D.SpecialPrenorm p.val X.point := by
  obtain ⟨q,hq,_⟩ := ((hp hG θ L D).2 p.val p.property.1).1.1
  have h : D.IsSpecialPoint q := by
    obtain ⟨A,hA,ha,_⟩ := hq
    exact ⟨A,hA,ha⟩
  obtain ⟨X,hx⟩ := SpecialData.exists_of_special hG he H.measure q h
  exact ⟨X,by rw [hx]; exact hq⟩

omit H in
theorem elliptic_of_prenorm (ht : RationalTransportStatement.{u})
    (p : EllipticPoint hG θ) (X : SpecialData D) (hx : D.SpecialPrenorm p.val X.point) :
    X.Elliptic := by
  obtain ⟨A,hA,ha,w,hw,hw'⟩ := hx
  exact ((ht hG D X.model p.val w (hw.trans hA) ⟨A,hA,ha,hw'⟩).2.1).mp p.property

variable {S Γ : Set (EllipticPoint hG θ)}

/-- Sum the blocks over all special classes. The terms outside the
image of the rational classes vanish after grouping. -/
theorem sum_blocks (hp : PrenormStatement.{u}) (hq : SpecialPrenormStatement.{u})
    (he : ConnectedEnlargementStatement.{u}) (ht : RationalTransportStatement.{u})
    (hS : IsSigma hG θ S) (hP : IsPairSystem ω P)
    (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (f : Test G)
    (hc : ∀ X : SpecialData D, X.Elliptic → X.dx.Comparison ω (fixedAverage M.dz f) hG)
    (hs : Summable fun p : S => M.characterBlock N ω f p.val) :
    HasSum (block hG H P (fixedAverage M.dz f))
      (∑' p : S, M.characterBlock N ω f p.val) := by
  choose X hX using exists_models hG H hq he D
  let r (p : S) := cls hG H (X p.val)
  have eqv (p q : EllipticPoint hG θ) :=
    prenorm_class hG H hp hq p q (X p) (X q) (hX p) (hX q)
  have inj : Function.Injective r := by
    intro p q e
    exact (hS p.val).unique ((eqv _ _).mpr rfl) ((eqv _ _).mpr e)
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
    obtain ⟨p,hpY⟩ := hcY.2.1 hy'
    obtain ⟨q,hq',_⟩ := hS p
    exact hn ⟨q, ((prenorm_class hG H hp hq p q.val Y (X q.val) hpY (hX q.val)).mp hq').symm.trans
      B.property⟩
  refine (inj.hasSum_iff zero).mp (hs.hasSum.congr_fun ?_)
  intro p
  have hy := elliptic_of_prenorm hG ht p.val (X p.val) (hX _)
  have hx := hc (X p.val) hy
  change block hG H P _ (cls hG H (X p.val)) = _
  rw [block_eq hG H hP _ _ hy hx.1, SpecialData.index_rational hG H.index _ _ (hX p.val),
    Enlargement.Volume.averaged_eq _ _ _ M N hx p.val (hX p.val)]
  rfl

/-- Reindex V.2.1 using V.3.1 once the series over individual pairs
is known to be summable. -/
theorem expansion_of_summable (hp : PrenormStatement.{u}) (hq : SpecialPrenormStatement.{u})
    (he : ConnectedEnlargementStatement.{u}) (ht : RationalTransportStatement.{u})
    (hc : SpecialComparisonStatement.{u}) (hr : EllipticClassesStatement.{u})
    (hs : PrestabilizationStatement.{u}) (hθ : IsQuasiSemisimple θ 1) (hreg : SplitRegular θ)
    (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (hΓ : IsGamma hG θ Γ) (hP : IsPairSystem ω P) (f : Test G)
    (hw : TrivialOnRational ω) (hf : IsTest hG f)
    (hsum : Summable fun A : P => A.val.term (fixedAverage M.dz f)) :
    M.ellipticTrace Γ ω f =
      (M.twistedTau N : ℂ) * ∑' A : P, A.val.term (fixedAverage M.dz f) := by
  obtain ⟨S,hS⟩ := (hr hG θ).2.2.1
  obtain ⟨_,hblocks,htrace⟩ := ((hs hG θ hθ hreg).2 M N).2 Γ S hΓ hS ω f hw hf
  have hspecial (X : SpecialData D) (hx : X.Elliptic) :=
    (hc hG D X.dx X.special hx hθ hreg X.normalized ω f hw hf).2 M.dz M.split
  have hb := sum_blocks hG H hp hq he ht hS hP M N f hspecial hblocks
  have h := hb.unique (hsum.hasSum.tsum_fiberwise (project hG H (P := P)))
  exact htrace.trans (congrArg ((M.twistedTau N : ℂ) * ·) h)

end PairExpansion

/-- Labesse (2004), Theorem V.3.2, with arbitrary representatives and
summability over the individual elliptic admissible pairs. -/
def PairExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (ω : Character G), TrivialOnRational ω →
      (∃ P : Set (AdmissiblePair D), IsPairSystem ω P) ∧
      ∀ (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
        (Γ : Set (EllipticPoint hG θ)) (P : Set (AdmissiblePair D)),
        IsGamma hG θ Γ → IsPairSystem ω P → ∀ f : Test G, IsTest hG f →
        (Summable fun A : P => A.val.term (fixedAverage M.dz f)) ∧
        M.ellipticTrace Γ ω f =
          (M.twistedTau N : ℂ) * ∑' A : P, A.val.term (fixedAverage M.dz f)

end Langlands.Stabilization.TwistedElliptic
