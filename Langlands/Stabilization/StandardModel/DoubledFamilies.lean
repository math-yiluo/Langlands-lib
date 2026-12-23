import Langlands.Stabilization.StandardModel.EllipticFamilies

/-! # The doubled pairs with a companion member of the same family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered Coefficient CriticalBalance MokComponents

universe u i w r t l k

namespace DoubledFamilies

variable {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (H : PlaceExpansion.{0,0,0,0,t,l,k} C) (Cv : ComponentTerms.{0,0})
    (memberV : Q.Fam → Cv.H) (levi : Cv.H → ℂ)

/-- The extra term at the companion member in the trivial component. -/
def extra (Y : Q.Fam) : ℂ := (1 / 8 : ℂ) * (levi (memberV Y) - Cv.op 1 (memberV Y))

/-- The augmented side includes the companion as the `none` piece. -/
def Arthur : Prop :=
  ∃ A : ArthurSummed.DoubledPair.{0,0,0,0,i,i,0,0,t,l,k}, A.C = C ∧ A.Cv = Cv ∧
    HEq A.L (Q.spectralWith (extra Q Cv memberV levi)) ∧ HEq A.place H ∧
    HEq A.memberV memberV ∧ HEq A.levi levi ∧ HEq A.companion (none : Option Q.Gs)

/-- Both unitary component identifications and both members are retained. -/
def Mok (loc : Case1 1 1 ≃* C.S) (locV : Case2 1 ≃* Cv.S) : Prop :=
  ∃ A : MokSummed.DoubledPair.{0,0,i,i,0,0,t,l,k},
    (⟨A.C, A.loc⟩ : Σ D : ComponentTerms.{0,0}, Case1 1 1 ≃* D.S) = ⟨C, loc⟩ ∧
    (⟨A.Cv, A.locV⟩ : Σ D : ComponentTerms.{0,0}, Case2 1 ≃* D.S) = ⟨Cv, locV⟩ ∧
    HEq A.Q Q ∧ HEq A.P H ∧ HEq A.memberV memberV ∧ HEq A.leviTerm levi

end DoubledFamilies

open DoubledFamilies

/-- Realization of the two doubled pairs with the actual main and companion tests. -/
def DoubledFamiliesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{w,r,0})
    (h : SigmaStatement) (g d : J.simple) (D : GlobalData F (J.datum g.val))
    (D' : GlobalData F (J.datum d.val)) {R : Type r} [Group R] {R' : Type r} [Group R']
    {ψ : ParameterImage (datumLGroup (J.datum g.val)) R}
    {ψ' : ParameterImage (datumLGroup (J.datum d.val)) R'} {p p' : FinitePlace F}
    (X : ComponentForms ψ (B.Y g.val).D (J.σ g.val) p)
    (X' : ComponentForms ψ' (B.Y d.val).D (J.σ d.val) p')
    (U : Finset J.simple) (he : Function.Surjective (J.system.member g.val))
    (H : PlaceExpansion.{0,0,0,0,t,l,k} (X.terms hs ha)) (levi : J.system.Test d.val → ℂ),
    let Q := FamilyTraces.families J (P.t φ) (P.c φ) U hs ha g.val he X
    let Cv := X'.terms hs ha
    let memberV := J.system.member d.val
    g.val ≠ d.val → EllipticFamilies.Weights J φ M hs ha h g D X →
    EllipticFamilies.Weights J φ M hs ha h d D' X' →
    HasBarredWeight D ψ X.barred h (1 / 8) → HasBarredWeight D' ψ' X'.barred h (-1 / 8) →
    (∃! x, x ∈ ψ.ellipticSet X.barred) → ψ'.ellipticSet X'.barred = Set.univ →
    Subsingleton ψ'.Components → Cv.Generic → Function.Surjective memberV →
    (∀ f, X'.endo hs 1 f = levi f) → Identities J φ M hs ha h g X U he →
    Away J φ M {g.val, d.val} → FamilyPlace.Ready (Q.spectralWith (extra Q Cv memberV levi)) H →
    Arthur Q H Cv memberV levi ∧
    ((∀ e, Q.iota e = 1 / 2) → ∀ (loc : Case1 1 1 ≃* ψ.Components) (locV : Case2 1 ≃* ψ'.Components),
      ψ.ellipticSet X.barred = ↑((ell1 1 1).map loc.toEquiv.toEmbedding) →
      Mok Q H Cv memberV levi loc locV)

end Langlands.Stabilization.StandardModel
