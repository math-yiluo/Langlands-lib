import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalence
import Langlands.Stabilization.TwistedElliptic.SpecialIndex

/-! # Restricting a character of the stable centralizer complex to an elliptic torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

namespace Adelic

variable {S T U : CommGroupScheme (Spec (CommRingCat.of F))}

theorem classMap_comp (f : S.toGrp ⟶ T.toGrp) (g : T.toGrp ⟶ U.toGrp) (x : Classes S) :
    classMap g (classMap f x) = classMap (f ≫ g) x := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change proj U ((y ≫ f.hom.hom) ≫ g.hom.hom) = proj U (y ≫ f.hom.hom ≫ g.hom.hom)
    rw [Category.assoc]

theorem classMap_inverse (e : S.toGrp ≅ T.toGrp) (x : Classes S) :
    classMap e.inv (classMap e.hom x) = x := by
  rw [classMap_comp, e.hom_inv_id]
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change proj S (y ≫ 𝟙 _) = proj S y
    rw [Category.comp_id]

theorem classMap_square {V : CommGroupScheme (Spec (CommRingCat.of F))}
    {f : S.toGrp ⟶ T.toGrp} {g : U.toGrp ⟶ V.toGrp}
    {b : S.toGrp ⟶ U.toGrp} {c : T.toGrp ⟶ V.toGrp}
    (h : f ≫ c = b ≫ g) (x : Classes S) : classMap c (classMap f x) = classMap g (classMap b x) := by
  rw [classMap_comp, classMap_comp, h]

omit [NumberField F] in
private theorem inverse_square {V : CommGroupScheme (Spec (CommRingCat.of F))}
    {f : S.toGrp ⟶ T.toGrp} {g : U.toGrp ⟶ V.toGrp}
    (b : S.toGrp ≅ U.toGrp) (c : T.toGrp ≅ V.toGrp)
    (h : f ≫ c.hom = b.hom ≫ g) : g ≫ c.inv = b.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, c.hom_inv_id, Category.comp_id]

end Adelic

namespace EndoscopicTorus

/-- The ambient cochain condition of `SpecialBracket` for a torus resolution. -/
def HasInnerAb (T : EndoscopicTorus L) (D : TwistedInnerForm θ L)
    (g : AdelicGroupPoints F G) (z : T.R.AmbientH0) : Prop :=
  ∃ (X : WidePoints T.R.CG) (t : WidePoints T.R.T.toGrp)
    (w : Gal F → WidePoints T.R.Tsc.toGrp) (U : Gal F → Geom T.R.CG),
    D.linearPart g = wideMap (T.R.πG ≫ T.R.dG) X * wideMap T.R.t t ∧
    IsLocallyConstant U ∧
    (∀ σ : Gal F, IsCentralPoint
      (D.u σ * (GaloisH1.onPoints (T.R.πG ≫ T.R.dG) (U σ))⁻¹)) ∧
    (∀ σ : Gal F, ∃ y : WidePoints T.R.CG,
      LiftedConjugation (T.R.πG ≫ T.R.dG) (center L.group) (wideMap T.R.t t)
        (diagonal T.R.CG (U σ)) y ∧
      X * y = diagonal T.R.CG (U σ) * action T.R.CG σ X * wideMap T.R.tsc (w σ)) ∧
    ∃ h : (1, w, t) ∈ T.R.ambient.cycles, T.R.ambient.classOf ⟨(1, w, t), h⟩ = z

/-- Evaluation of the endoscopic pair character on the original adelic group. -/
def InnerMatches (T : EndoscopicTorus L) (D : TwistedInnerForm θ L) (ψ : T.R.K)
    (ω : Character G) : Prop :=
  ∀ g z, T.HasInnerAb D g z → ψ (T.R.ambientToClasses z) = ω g

/-- Identify the common terms of the complexes for `T^θ` and `I_q`. -/
structure Alignment (T : EndoscopicTorus L) (X : SpecialData D) where
  contains : X.point ∈ T.incl.range
  cover : T.R.CG ≅ X.R.CG
  overGroup : cover.hom ≫ X.R.πG ≫ X.R.dG = T.R.πG ≫ T.R.dG
  torus : T.R.T.toGrp ≅ X.R.T.toGrp
  overTorus : torus.hom ≫ X.R.t = T.R.t
  sc : T.R.Tsc.toGrp ≅ X.R.Tsc.toGrp
  overSc : sc.hom ≫ X.R.tsc = T.R.tsc ≫ cover.hom
  square : T.R.r ≫ torus.hom = sc.hom ≫ X.R.r
  quotient : T.R.V.toGrp ≅ X.R.V.toGrp
  overQuotient : T.R.v ≫ quotient.hom = torus.hom ≫ X.R.v

namespace Alignment

set_option maxHeartbeats 1800000

variable {T : EndoscopicTorus L} {X : SpecialData D} (a : T.Alignment X)

theorem commutes : (T.R.r ≫ T.R.v) ≫ a.quotient.hom = a.sc.hom ≫ X.R.r ≫ X.R.v := by
  rw [Category.assoc, a.overQuotient, ← Category.assoc, a.square, Category.assoc]

/-- Add the leftmost term from the simply connected cover of `I_q`. -/
def inclusion : T.R.tori.classes.Map X.R.tori.classes where
  a := 1
  b := classMap a.sc.hom
  c := classMap a.quotient.hom
  actA := by intros; simp
  actB := classMap_action _
  actC := classMap_action _
  squareF x := by
    rw [T.trivial_classes x, map_one, map_one]
    exact (map_one _).symm
  squareG x := by
    exact classMap_square a.commutes x

def toSpecial : T.R.ClassH0 →* X.R.ClassH0 := a.inclusion.onH0

/-- Compatibility of the ambient edge with the two presentations. -/
def Compatible : Prop :=
  (∀ g, ∃ z, T.HasInnerAb D g z) ∧
  ∀ g z t, T.HasInnerAb D g z → X.R.HasInnerAb D g t →
    a.toSpecial (T.R.ambientToClasses z) = X.R.ambientToClasses t

/-- The character comparison on the full adelic class group. -/
def Restricts (χ : X.R.K) (ψ : T.R.K) : Prop := ∀ z, χ (a.toSpecial z) = ψ z

theorem restrict_exists (h : Continuous a.toSpecial) (χ : X.R.K) :
    ∃! ψ, a.Restricts χ ψ := by
  let f : T.R.ClassH0 →ₜ* X.R.ClassH0 := ⟨a.toSpecial,h⟩
  exact ⟨PontryaginDual.map f χ,fun _ => rfl,fun _ hψ => PontryaginDual.ext fun x => (hψ x).symm⟩

theorem restrict_injective (h : Function.Surjective a.toSpecial) {χ χ' : X.R.K} {ψ : T.R.K}
    (hχ : a.Restricts χ ψ) (hχ' : a.Restricts χ' ψ) : χ = χ' := by
  apply PontryaginDual.ext
  intro t
  obtain ⟨z,rfl⟩ := h t
  exact (hχ z).trans (hχ' z).symm

theorem matches_iff (hG : IsConnectedReductive G) (hb : SpecialBracketStatement.{u})
    (h : a.Compatible) {χ : X.R.K} {ψ : T.R.K} (hχ : a.Restricts χ ψ) (ω : Character G) :
    X.R.InnerMatches D χ ω ↔ T.InnerMatches D ψ ω := by
  obtain ⟨b,hb⟩ := (hb hG D X.R X.special).1
  constructor
  · intro hm g z hz
    have ht := (hb g (b g)).mpr rfl
    exact (hχ _).symm.trans ((congrArg χ (h.2 g z (b g) hz ht)).trans (hm g _ ht))
  · intro hm g t ht
    obtain ⟨z,hz⟩ := h.1 g
    exact (congrArg χ (h.2 g z t hz ht).symm).trans ((hχ _).trans (hm g _ hz))

variable {κ : T.DualPoint} (P : T.PreTorus κ)

/-- The factorization of `Ssc → Tsc` through the pre-endoscopic torus. -/
structure Lift where
  j : X.R.Ssc.toGrp ⟶ P.A.toGrp
  square : X.R.f ≫ a.sc.inv = j ≫ P.i ≫ T.j

variable {a P} (b : a.Lift P)

namespace Lift

/-- The map from the special point complex to the pre-endoscopic complex. -/
def projection : X.R.tori.classes.Map (preClasses P) where
  a := classMap b.j
  b := classMap a.sc.inv
  c := classMap a.quotient.inv
  actA := classMap_action _
  actB := classMap_action _
  actC := classMap_action _
  squareF x := by
    change classMap a.sc.inv (classMap X.R.f x) = classMap (P.i ≫ T.j) (classMap b.j x)
    rw [classMap_comp, classMap_comp, b.square]
  squareG x := by
    exact classMap_square (Adelic.inverse_square a.sc a.quotient a.commutes) x

def toEndoscopic : X.R.ClassH0 →* (preClasses P).H0 := b.projection.onH0

theorem factor (x : T.R.ClassH0) : b.toEndoscopic (a.toSpecial x) = toPre P x := by
  induction x using QuotientGroup.induction_on with
  | _ z =>
    apply congrArg (preClasses P).classOf
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply funext
      intro i
      exact map_one (classMap b.j)
    · apply funext
      intro i
      exact classMap_inverse a.sc (z.val.2.1 i)
    · exact classMap_inverse a.quotient z.val.2.2

end Lift
end Alignment
end EndoscopicTorus

/-- The two arrows in Labesse IV.3 from the complex for the fixed torus, via
that for the special point, to the pre-endoscopic complex. -/
def EndoscopicRestrictionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (X : SpecialData D), X.Elliptic →
    (∀ T : EndoscopicTorus L, T.Elliptic → X.point ∈ T.incl.range →
      (∃ Y : SpecialData D, Y.point = X.point ∧ Nonempty (T.Alignment Y)) ∧
      ∀ a : T.Alignment X, Continuous a.toSpecial ∧ Function.Surjective a.toSpecial ∧
        a.Compatible) ∧
    ∀ (A : EllipticEndoscopy L) (a : A.E.torus.Alignment X) (χ : X.R.K),
      a.Restricts χ A.E.character → Nonempty (a.Lift A.D.torus)

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L)

def Matches (D : TwistedInnerForm θ L) (ω : Character G) : Prop :=
  A.E.torus.InnerMatches D A.E.character ω

set_option maxHeartbeats 1400000 in
theorem factor_character {X : SpecialData D} (a : A.E.torus.Alignment X)
    (hs : Function.Surjective a.toSpecial) (b : a.Lift A.D.torus)
    {χ : X.R.K} (hχ : a.Restricts χ A.E.character) (x : X.R.ClassH0) :
    A.D.character (b.toEndoscopic x) = χ x := by
  obtain ⟨z,rfl⟩ := hs x
  exact (congrArg A.D.character (b.factor z)).trans ((A.D.descends z).trans (hχ z).symm)

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
