import Langlands.Stabilization.TwistedElliptic.MWAssociation
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # Rational realization of MW parameters for an inner twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer InnerFormTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}

namespace MW

/-- The automorphism of the rational origin becomes inner over the algebraic closure. -/
def InnerTwist (θ : G ≅ G) : Prop :=
  ∃ g : rationalPoints (overClosure G),
    (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ = (overClosure G).innerIso g

/-- The torus geometry and Weyl cocycle lifting used in VII.1.3. -/
structure Lifting (A : Frame L) (D : TwistedInnerForm θ L) : Prop where
  fixed : ∀ t : A.T.Points, geomAut L.twist (A.T.incl t) = A.T.incl t
  contained : A.T.incl.range ≤ borel A.P
  semisimple : ∀ (r : rationalPoints G) (x : Geom L.group),
    D.translate x (geometricPoint r) ∈ A.T.incl.range → IsQuasiSemisimple θ r
  lift : ∀ (w : Gal F → MulAut A.T.Target), IsLocallyConstant w →
    (∀ σ, w σ ∈ A.T.weyl) →
    (∀ σ τ, w (σ * τ) = w σ * A.T.gal σ * w τ * (A.T.gal σ)⁻¹) →
    ∃ x, ∀ σ, A.T.Carries A.T (D.translatedCochain x σ) (w σ)

/-- Kottwitz's rational point on the twisted quotient, expressed by equality
of the cosets `gT` and `σ(g)n(σ)⁻¹T`. -/
def FixedCosets (A : Frame L) : Prop :=
  ∀ (w : Gal F → MulAut A.T.Target), IsLocallyConstant w →
    (∀ σ, w σ ∈ A.T.weyl) →
    (∀ σ τ, w (σ * τ) = w σ * A.T.gal σ * w τ * (A.T.gal σ)⁻¹) →
    ∀ n : Gal F → Geom L.group, (∀ σ, A.T.Carries A.T (n σ) (w σ)) →
    ∃ g : Geom L.group, ∀ σ, g⁻¹ * (σ • g) * (n σ)⁻¹ ∈ A.T.incl.range

omit [NumberField F] in
theorem lift_of_fixedCosets (hf : FixedCosets A)
    (hy : ∃ y, ∀ σ, IsCentralPoint (D.translatedCochain y σ))
    (w : Gal F → MulAut A.T.Target) (hw : IsLocallyConstant w)
    (hm : ∀ σ, w σ ∈ A.T.weyl)
    (hc : ∀ σ τ, w (σ * τ) = w σ * A.T.gal σ * w τ * (A.T.gal σ)⁻¹) :
    ∃ x, ∀ σ, A.T.Carries A.T (D.translatedCochain x σ) (w σ) := by
  obtain ⟨y,hy⟩ := hy
  choose n hn using show ∀ σ, ∃ m, A.T.Carries A.T m (w σ) from hm
  obtain ⟨g,hg⟩ := hf w hw hm hc n hn
  refine ⟨g⁻¹ * y,fun σ => ?_⟩
  have h₁ := (A.faithful.2 _).mpr (hg σ)
  have h₂ := (A.faithful.2 _).mpr (A.geometric.2.1 _ (hy σ))
  have e : D.translatedCochain (g⁻¹ * y) σ =
      D.translatedCochain y σ * (g⁻¹ * (σ • g) * (n σ)⁻¹ * n σ) := by
    rw [inv_mul_cancel_right, (commute_of_isCentralPoint (hy σ) _).eq]
    rw [mul_assoc, ← (commute_of_isCentralPoint (hy σ) (σ • g)).eq]
    unfold TwistedInnerForm.translatedCochain
    rw [smul_mul', smul_inv']
    group
  rw [e]
  exact ((hn σ).trans h₁).trans h₂

/-- A rational point with a single choice of transporter realizing the given positive pair. -/
def Realizes (p : Parameter A D) (r : Semisimple θ) : Prop :=
  ∃ x : Geom L.group,
    let q := D.translate x (geometricPoint r.val)
    A.T.Represents q p.val.mu ∧ ∀ σ : Gal F,
      A.T.Carries A.T (D.translatedCochain x σ) (p.val.ω σ) ∧
      A.Based (D.translatedCochain x σ) σ q (D.z σ * q)

omit [NumberField F] in
private theorem conj_cancel (x q : Geom L.group) :
    (geomChart L.twist).conj x ((geomChart L.twist).conj x⁻¹ q) = q := by
  rw [← Endoscopy.TwistedSpace.conj_mul, inv_mul_cancel]
  change (1 : Geom L.group)⁻¹ * q * geomAut L.twist 1 = q
  simp

omit [NumberField F] in
private theorem torus_comm (a b : A.T.Points) : Commute (A.T.incl a) (A.T.incl b) := by
  change A.T.incl a * A.T.incl b = A.T.incl b * A.T.incl a
  rw [← map_mul, ← map_mul, mul_comm]

omit [NumberField F] in
private theorem borel_iff (B : Subgroup (Geom L.group)) {t : Geom L.group}
    (ht : t ∈ B) (g : Geom L.group) : t * g * t⁻¹ ∈ B ↔ g ∈ B := by
  constructor
  · intro h
    simpa [mul_assoc] using B.mul_mem (B.inv_mem ht) (B.mul_mem h ht)
  · exact fun h => B.mul_mem (B.mul_mem ht h) (B.inv_mem ht)

/-- In the inner case positivity holds for every representative of a Weyl element. -/
theorem Lifting.based (U : Lifting A D) (p : Parameter A D)
    {q : Geom L.group} (hq : A.T.Represents q p.val.mu) (σ : Gal F)
    {n : Geom L.group} (hn : A.T.Carries A.T n (p.val.ω σ)) :
    A.Based n σ q (D.z σ * q) := by
  obtain ⟨m,hm,he,hb⟩ := p.property q hq σ
  have hd : A.T.Carries A.T (n * m⁻¹) (.refl _) := by
    simpa using hm.symm.trans hn
  obtain ⟨t,ht⟩ := (A.faithful.2 _).mp hd
  have en : n = A.T.incl t * m := by rw [ht, inv_mul_cancel_right]
  rw [en]
  constructor
  · rw [mul_inv_rev, Endoscopy.TwistedSpace.conj_mul, he]
    change (A.T.incl t)⁻¹⁻¹ * (D.z σ * q) * geomAut L.twist (A.T.incl t)⁻¹ = _
    obtain ⟨a,rfl,_⟩ := hq
    rw [inv_inv, map_inv, U.fixed, ← mul_assoc, (commute_of_isCentralPoint (D.z_central σ) _).symm.eq,
      mul_assoc (D.z σ), (torus_comm (A := A) t a).eq, ← mul_assoc (D.z σ),
      mul_inv_cancel_right]
  · intro g hg
    rw [mul_inv_rev, show A.T.incl t * m * (σ • g) * (m⁻¹ * (A.T.incl t)⁻¹) =
      A.T.incl t * (m * (σ • g) * m⁻¹) * (A.T.incl t)⁻¹ by simp only [mul_assoc]]
    exact (borel_iff _ (U.contained ⟨t,rfl⟩) _).trans (hb g hg)

private theorem descent_of_based {x q : Geom L.group}
    (h : ∀ σ : Gal F, A.Based (D.translatedCochain x σ) σ q (D.z σ * q)) :
    D.Descent q (D.translatedCochain x) := by
  intro σ
  let n := D.translatedCochain x σ
  calc
    σ • q = (geomChart L.twist).conj n
        ((geomChart L.twist).conj n⁻¹ (σ • q)) := (conj_cancel _ _).symm
    _ = (geomChart L.twist).conj n (D.z σ * q) := congrArg _ (h σ).1
    _ = D.z σ * (geomChart L.twist).conj n q := by
      change n⁻¹ * (D.z σ * q) * geomAut L.twist n = D.z σ * (n⁻¹ * q * geomAut L.twist n)
      rw [← mul_assoc, (commute_of_isCentralPoint (D.z_central σ) n⁻¹).symm.eq]
      simp only [mul_assoc]

/-- Lifting the Weyl cocycle realizes every positive representative by a rational point. -/
theorem Lifting.realizes (U : Lifting A D) (hG : IsConnectedReductive G) (p : Parameter A D) :
    ∃ r : Semisimple θ, Realizes p r := by
  obtain ⟨x,hx⟩ := U.lift p.val.ω p.val.continuous p.val.weyl p.val.cocycle
  obtain ⟨a,ha⟩ := A.geometric.2.2.2.2.1 p.val.mu
  let q := A.T.incl a
  have hq : A.T.Represents q p.val.mu := ⟨a,rfl,ha⟩
  have hb := fun σ => U.based p hq σ (hx σ)
  obtain ⟨hφ,_,_,hdesc⟩ := twistedInnerForm_forall hG θ L D
  obtain ⟨g,hg⟩ := hφ.2 ((geomChart L.twist).conj x q)
  have eq : D.translate x g = q := by
    unfold TwistedInnerForm.translate
    rw [hg]
    simpa only [inv_inv] using conj_cancel (L := L) x⁻¹ q
  obtain ⟨r,rfl⟩ := (hdesc g x).mpr (by rw [eq]; exact descent_of_based hb)
  refine ⟨⟨r,U.semisimple r x ⟨a,eq.symm⟩⟩,x,?_⟩
  dsimp only
  rw [eq]
  exact ⟨hq,fun σ => ⟨hx σ,hb σ⟩⟩

variable {p : Parameter A D} {r : Semisimple θ}

/-- Change from the transporter for a prenorm to the transporter realizing the parameter. -/
theorem Realizes.associated (h : Realizes p r) {X : LPair D} (hx : X.IsPrenorm r.val) :
    Associated X p := by
  obtain ⟨x,hq,hb⟩ := h
  obtain ⟨y,hy,ha⟩ := hx
  refine ⟨x * y⁻¹,?_⟩
  have e : (geomChart L.twist).conj (x * y⁻¹)⁻¹ X.point =
      D.translate x (geometricPoint r.val) := by
    rw [← hy, mul_inv_rev, inv_inv, Endoscopy.TwistedSpace.conj_mul]
    unfold TwistedInnerForm.translate
    rw [conj_cancel]
  dsimp only
  rw [e]
  refine ⟨hq,fun σ => ⟨D.translatedCochain x σ,(hb σ).1,(hb σ).2,?_⟩⟩
  have ec : x * y⁻¹ * X.a σ * (σ • (x * y⁻¹))⁻¹ = D.translatedCochain x σ := by
    rw [← ha]
    unfold TwistedInnerForm.translatedCochain
    rw [smul_mul', smul_inv']
    group
  rw [ec, mul_inv_cancel]
  exact Subgroup.one_mem _

theorem Realizes.chi_eq (h : Realizes p r) (hG : IsConnectedReductive G) (H : Inputs.{u}) :
    chi hG H A D (cls hG r) = Quotient.mk (conjugacy A D) p := by
  obtain ⟨X,hx⟩ := exists_pair hG H D r
  exact (chi_prenorm hG H A D r X hx).trans
    (parameter_of_associated H.association (h.associated hx))

theorem Lifting.bijective (U : Lifting A D) (hG : IsConnectedReductive G) (H : Inputs.{u}) :
    Function.Bijective (chi hG H A D) := by
  refine ⟨injective hG H A D,?_⟩
  intro c
  induction c using Quotient.inductionOn with
  | _ p =>
    obtain ⟨r,hr⟩ := U.realizes hG p
    exact ⟨cls hG r,hr.chi_eq hG H⟩

end MW

/-- The stable-class map of VII.1.2 and the quasi-split inner case of VII.1.3. -/
def MWRealizationStatement : Prop :=
  ∃ H : MW.Inputs.{u},
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F),
    Nonempty (MW.Frame L) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
      {θ : G ≅ G} (D : TwistedInnerForm θ L) (A : MW.Frame L),
      Function.Injective (MW.chi hG H A D) ∧
      (∀ (r : MW.Semisimple θ) (Y : AdmissiblePair D), D.SpecialPrenorm r.val Y.base.point →
        MW.chi hG H A D (MW.cls hG r) = MW.ofPair H A Y) ∧
      (IsQuasiSplit G → MW.InnerTwist θ →
        (∀ p : MW.Parameter A D, ∃ r : MW.Semisimple θ, MW.Realizes p r) ∧
        Function.Bijective (MW.chi hG H A D))

theorem MW.of_lifting (H : MW.Inputs.{u}) (hf : MWParametersStatement.{u})
    (hl : ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
      {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
      (A : MW.Frame L) (D : TwistedInnerForm θ L), IsQuasiSplit G → MW.InnerTwist θ →
      MW.Lifting A D) : MWRealizationStatement.{u} := by
  refine ⟨H,fun {_} _ _ L => ⟨(hf L).1,?_⟩⟩
  intro G hG θ D A
  refine ⟨MW.injective hG H A D,MW.chi_pair hG H A,?_⟩
  intro hq hi
  exact ⟨(hl A D hq hi).realizes hG,(hl A D hq hi).bijective hG H⟩

end Langlands.Stabilization.TwistedElliptic
