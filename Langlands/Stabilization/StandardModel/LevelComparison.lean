import Langlands.Stabilization.StandardModel.LevelSums
import Langlands.Stabilization.StandardModel.CriticalCoefficients
import Langlands.Stabilization.StandardModel.TwistedBalance

/-! # Component expansions at a fixed Hecke level -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Global Global.HeckeData HeckeSpectrum Endoscopy.Generic Coefficient FibreComparison

universe u v w i r k p q t o

namespace LevelComparison

/-- Regular terms of one test before the normalizer sum is regrouped. -/
structure RegularAt {F : Type} [Field F] [NumberField F] {Z : HeckeStage F}
    [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi Z V K)
    {U : Finset (FinitePlace F)} (J : HeckeJoint Z U) (A : Set J.pairs) (f : Z.Level U)
    {I : Type} [Fintype I] {n : ℕ} {G : Subgroup (ComplexGL n)} {S : I → Set (ComplexGL n)}
    (D : ∀ x, WeylFibre G (S x)) (l κ : ℕ) (sign : I → ℂ) (op : ∀ x, (D x).W → ℂ) where
  W : Type
  M : Type
  [fw : Fintype W]
  [nw : Nonempty W]
  [fm : Fintype M]
  [nm : Nonempty M]
  diag : WeylRegrouping.Diagram D W M
  lifts : WeylRegrouping.Lifts.{u,v} W
  count : Fintype.card lifts.L = l
  d : W → ℕ
  r₀ : W → ℂ
  ε : W → M → ℂ
  a : W → M → ℂ
  proper : LevelSums.ProperAt H J A f lifts d r₀ ε a
  matchesAt : WeylRegrouping.Matches D diag κ d r₀ ε a sign op

attribute [instance] RegularAt.fw RegularAt.nw RegularAt.fm RegularAt.nm

/-- Datum and parameter pairs for the same test. `b` is evaluated before
translation. Only values on the chosen elliptic representatives are used. -/
structure EllipticAt {E : Type i} (U : Finset E) (iota value : E → ℂ)
    {I : Type} [Group I] {n : ℕ} (G : Subgroup (ComplexGL n)) (R : I → Finset (ComplexGL n))
    (σ : Sigma) (l κ : ℕ) (z : ComplexGL n) (m : I) (sign : I → ℂ)
    (endo : I → ComplexGL n → ℂ) where
  L : Type u
  [fl : Fintype L]
  count : Fintype.card L = l
  Y : Type v
  [fy : Fintype Y]
  B : Y → EndoscopicRegrouping.Orbit.{w} I
  e : EndoscopicRegrouping.Classes R B
  original : ∀ y, I ⧸ (B y).stab → I
  ε : Y → ℂ
  a : Y → ℂ
  b : I → ComplexGL n → ℂ
  stable : LevelSums.StableAt U iota value L B σ κ ε a
  matchesAt : EndoscopicRegrouping.Matches G R B e z m original ε a sign b
  translate : ∀ x s, s ∈ R x → b (m * x) (z * s) = endo x s

attribute [instance] EllipticAt.fl EllipticAt.fy

/-- The two ordinary expansions after removing the discrete trace and
restoring the prediction only at the ordinary identity datum. -/
def Ordinary : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F}
    [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi Z V K)
    [Fintype K] [∀ j, Fintype (RegularClass (H.family.levi j))]
    {U : Finset (FinitePlace F)} (J : HeckeJoint Z U) (A : Set J.pairs) (fU : Z.Level U)
    {W : Type p} [Group W] {L : MatrixLGroup W} {P : Type q} [Group P]
    {ψ : ParameterImage L P} {σ : Symmetries F Z.G} {a : FinitePlace F}
    (X : ComponentForms ψ Z.D σ a) (T : Fibres X) (f : Z.D.symmetric σ)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{p,q,0}) (h : SigmaStatement)
    {O : Type o} [Group O] (H₀ : Subgroup O)
    {E : Type i} (U' : Finset E) (iota value : E → ℂ) (e₀ : E) (s m : ℂ),
    e₀ ∈ U' → iota e₀ = 1 → value e₀ = s →
    let I := (X.terms hs ha).S
    let sign := fun x : I => (((X.terms hs ha).sign x : ℤ) : ℂ)
    let c := (classicalConstant H₀ ψ.Components : ℝ)
    RegularAt.{u,v,r,k} H J A fU (I := I) T.weyl H₀.index 1 sign (fun x j => T.op x j f) →
    EllipticAt.{u,v,w,i} U' iota (LevelSums.replace value e₀ m) (I := I) X.barred.group
      T.reps h.constants H₀.index 1 (X.barred.proj ψ.distinguished).val ψ.s sign
      (fun x y => T.endo x y f) →
    H.remainder J A fU = (c : ℂ) * ∑ x : I, sign x * spectral (T.weyl x) (fun j => T.op x j f) ∧
    (∑ e ∈ U', iota e * value e) - s + m = (c : ℂ) * ∑ x : I, sign x *
      endoscopic h.constants X.barred.group (T.reps x) (fun y => T.endo x y f)

/-- In the twisted case the untwisted component group is trivial. The
common sign is retained, since the twisted fibre need not have a base point. -/
structure TwistedValues {F : Type} [Field F] [NumberField F] (Z : HeckeStage F)
    {W : Type p} [Group W] {L : TwistedMatrixLGroup W} {R : Type q} [Group R]
    {ψ : ParameterImage L.toMatrixLGroup R} (T : TwistedBarred L ψ) where
  weyl : WeylFibre T.group T.fibre
  reps : Finset (ComplexGL T.m)
  elliptic : EllReps T.group T.fibre reps
  sign : ℤˣ
  op : Z.D.space → weyl.W → ℂ
  endo : Z.D.space → ComplexGL T.m → ℂ
  value : Z.D.space → ℂ
  regular_value : ∀ f j, (weyl.action j - 1).det ≠ 0 → op f j = value f
  elliptic_value : ∀ f s, s ∈ reps → endo f s = value f

/-- One ambient lift, determinant and datum factor two, and a vanishing
ambient discrete term at the chosen levels. -/
def Twisted : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{t}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {κ : Type k} (H : HeckeLevi Z V κ)
    [Fintype κ] [∀ j, Fintype (RegularClass (H.family.levi j))]
    {W : Type p} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)
    (C : ℝ → Z.U.ClassParts Z.D) (h : SigmaStatement) {R : Type q} [Group R]
    {ψ : ParameterImage L.toMatrixLGroup R} (T : TwistedBarred L ψ) (D : TwistedValues Z T),
    let sign := fun _ : Unit => ((D.sign : ℤ) : ℂ)
    (∀ f : Z.D.space, ∃ (U : Finset (FinitePlace F)) (fU : Z.Level U) (d : HeckeJoint Z U),
      includeLevel fU = f ∧
      let A₀ := d.fibre (id ∘ classOf) (P.t φ) (P.c φ)
      H.Comparison.{r,k,0,i} d id (P.t φ) (P.c φ) (C (P.t φ)) (fun g => ∑' j : A₀, H.main d g j.val) ∧
      (∑' j : A₀, H.main d fU j.val) = 0 ∧
      Nonempty (RegularAt.{u,v,r,k} H d A₀ fU (I := Unit) (S := fun _ => T.fibre)
        (fun _ => D.weyl) 1 2 sign (fun _ => D.op f))) →
    (∀ (f : Z.D.space) (Y : J.system.Fam), J.system.Matches f Y.val →
      Nonempty (EllipticAt.{u,v,w,i} (B.support J.datum J.ell J.σ Y) B.iota
        (fun e => TwistedBalance.predicted J φ M e (J.system.member e Y))
        T.group (fun _ : Unit => D.reps) h.constants 1 2
        (T.proj (twistedInclusion L ψ ψ.distinguished)).val 1 sign (fun _ => D.endo f))) →
    ∃ X : TwistedBalance.Expansion J φ M C h T,
      X.scale = (1 / 2 : ℂ) * ((D.sign : ℤ) : ℂ) ∧ X.value = D.value

end LevelComparison

/-- The ordinary and twisted instances of the two regroupings. -/
def LevelComparisonStatement : Prop :=
  LevelSumsStatement.{u,v,w,k,r,i} → WeylRegroupingStatement.{u,v} →
  EndoscopicRegroupingStatement.{u,v,w} →
  LevelComparison.Ordinary.{u,v,w,i,r,k,p,q,o} ∧ LevelComparison.Twisted.{u,v,w,i,r,k,p,q,t}

end Langlands.Stabilization.StandardModel
