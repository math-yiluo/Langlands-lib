import Langlands.Stabilization.TwistedElliptic.AdelicAbelianization

/-! # Adelic transporters to a special point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- The condition `x uσ σ(x)⁻¹ ∈ bσ I₁` with the central cochain giving
the prescribed descent of the special point. -/
def Admissible (x : WidePoints P.H) : Prop :=
  ∃ b : Gal F → Geom L.group, IsLocallyConstant b ∧ D.Descent q b ∧
    (∀ σ, b σ ∈ L.centerJ q) ∧
    ∀ σ, (P.constantPoint (b σ))⁻¹ * P.discrepancy D x σ ∈ (wideMap P.i).range

/-- `A(𝔸,δ*,L)` in the connected enlargement of IV.2. -/
abbrev Space := {a : LeftQuotient (wideMap P.i).range //
  ∀ x : WidePoints P.H, Quotient.mk _ x = a → P.Admissible D x}

/-- Graph of the two maps `x ↦ (δₓ, [x])`. The second coordinate is still
in relative abelianized cohomology, before passing to the cokernel. -/
def HasImage (a : P.Space D) (v : AdelicGroupPoints F G × R.ClassH0) : Prop :=
  ∃ x : WidePoints P.H, Quotient.mk _ x = a.val ∧
    P.IsTransporter D v.1 x ∧ ∃ B : P.Factorization D x, B.Represents v.2

def image (a : P.Space D) : AdelicGroupPoints F G × R.ClassH0 :=
  Classical.epsilon (P.HasImage D a)

def endpoint (a : P.Space D) : AdelicGroupPoints F G := (P.image D a).1

def classOf (a : P.Space D) : R.ClassH0 := (P.image D a).2

/-- Descent to the quotient and existence of the two maps. -/
def Descent : Prop :=
  (∀ x : WidePoints P.H, P.Admissible D x ↔
    ∃ a : P.Space D, Quotient.mk _ x = a.val) ∧
  (∀ (δ : AdelicGroupPoints F G) (x : WidePoints P.H),
    P.IsTransporter D δ x → P.Admissible D x) ∧
  ∀ a : P.Space D, (∃! v, P.HasImage D a v) ∧
    ∀ x : WidePoints P.H, Quotient.mk _ x = a.val →
      (∀ δ, P.IsTransporter D δ x ↔ δ = P.endpoint D a) ∧
      ∃ B : P.Factorization D x, B.Represents (P.classOf D a)

theorem obs_iff (h : P.Descent D) (δ : AdelicGroupPoints F G) (z : R.ClassH0) :
    z ∈ P.Obs D δ ↔ ∃ a : P.Space D, P.endpoint D a = δ ∧ P.classOf D a = z := by
  constructor
  · rintro ⟨x, hx, B, hB⟩
    obtain ⟨a, ha⟩ := (h.1 x).mp (h.2.1 δ x hx)
    have hv : P.HasImage D a (δ, z) := ⟨x, ha, hx, B, hB⟩
    have hu := (h.2.2 a).1
    have e : P.image D a = (δ, z) := hu.unique (Classical.epsilon_spec hu.exists) hv
    exact ⟨a, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro ⟨a, rfl, rfl⟩
    have hv : P.HasImage D a (P.image D a) := Classical.epsilon_spec (h.2.2 a).1.exists
    obtain ⟨x, _, hx, hB⟩ := hv
    exact ⟨x, hx, hB⟩

theorem locallyEverywhere_iff (h : P.Descent D) (hq : D.IsSpecialPoint q)
    (δ : AdelicGroupPoints F G) :
    P.LocallyEverywhere D δ ↔ ∃ a : P.Space D, P.endpoint D a = δ := by
  constructor
  · rintro ⟨_, x, hx⟩
    obtain ⟨a, ha⟩ := (h.1 x).mp (h.2.1 δ x hx)
    exact ⟨a, (((h.2.2 a).2 x ha).1 δ |>.mp hx).symm⟩
  · rintro ⟨a, rfl⟩
    have hv : P.HasImage D a (P.image D a) := Classical.epsilon_spec (h.2.2 a).1.exists
    obtain ⟨x, _, hx, _⟩ := hv
    exact ⟨hq, x, hx⟩

/-- The geometric adelic test scheme over the algebraic closure. -/
abbrev wideTest (F : Type u) [Field F] [NumberField F] :=
  (algSpec (CommRingCat.of (AlgebraicClosure F))).obj
    (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F)))

/-- Apply the geometric isomorphism `ψ` to a local section over the test scheme. -/
def psi {U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
    (y : (Over.map (toAlgebraicClosure F)).obj U ⟶ G.X) :
    (Over.map (toAlgebraicClosure F)).obj U ⟶ L.group.X :=
  baseChangePointsEquiv (toAlgebraicClosure F) L.group U
    ((baseChangePointsEquiv (toAlgebraicClosure F) G U).symm y ≫ D.groupIso.hom.hom.hom)

/-- Pull the coset of `x` back by `y ↦ w ψ(y)` over the geometric adeles.
The original coset need only have representatives fppf locally. -/
def Corresponds {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
    (w : Geom L.group) (c : AdelicCoset i) (x : WidePoints P.H) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))) (u : U ⟶ wideTest F)
    (y : (Over.map (toAlgebraicClosure F)).obj U ⟶ G.X),
    let v := (Over.map (toAlgebraicClosure F)).map u ≫
      (Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)).hom
    y ∈ c.sections _ (v ≫ AdelicPair.scalarExtension F) ↔
      (v ≫ P.constantPoint w) * (psi D y ≫ P.j.hom.hom) * (v ≫ x)⁻¹ ∈
        (SubgroupFunctor.range P.i).carrier _

/-- For a rational prenorm, comparison with the adelic homogeneous space,
including the rational base point and equality of endpoints. -/
def RationalComparison (hG : IsConnectedReductive G) (p : rationalPoints G)
    (w : Geom L.group) : Prop :=
  (∃ a : P.Space D, Quotient.mk _ (P.constantPoint w) = a.val ∧
    P.endpoint D a = adelicPoint p ∧ P.classOf D a = 1) ∧
  ∃ e : AdelicCoset (stableι hG θ p) ≃ P.Space D,
    (∀ c x, Quotient.mk _ x = (e c).val ↔ P.Corresponds D w c x) ∧
    ∀ c δ, c.HasEndpoint θ p δ ↔ P.endpoint D (e c) = δ

end Enlargement

/-- Descent of the special space in V.3 and the change of base point at a
rational prenorm. -/
def SpecialSpaceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    P.Descent D ∧ ∀ (p : rationalPoints G) (w : Geom L.group),
      IsQuasiSemisimple θ p → D.translate w (geometricPoint p) = q →
      (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
      P.RationalComparison D hG p w

end Langlands.Stabilization.TwistedElliptic
