import Langlands.Stabilization.TwistedElliptic.EllipticIndex
import Langlands.Stabilization.TwistedElliptic.ConeFiniteness

/-! # Three inputs for the finiteness of `H¹ab(𝔸_F/F,G)`

Two arithmetic statements about a single torus and one statement about the
torus resolution, together with the reduction of the finiteness of
`R.AmbientClassH1` to them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic CoeffComplex

universe u

/-- For a torus `T` over a number field `F`, the group
`H¹(F, T(𝔸_F̄)/T(F̄))` is finite. -/
def TorusClassH1FiniteStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → Finite (H1 (classAction T))

/-- For a torus `T` over a number field `F` and `n > 0`, the `n`-torsion of
`H²(F, T(𝔸_F̄)/T(F̄))` is finite. -/
def TorusClassH2TorsionFiniteStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → ∀ n : ℕ, 0 < n → Finite {x : H2 (classAction T) // x ^ n = 1}

/-- In a torus resolution over a field of characteristic zero, the homomorphism
`r : Tsc → T` has a quasi-section, i.e. some `g : T → Tsc` with `r ≫ g` equal to the
`n`-th power map of `Tsc` for some `n > 0`. -/
def ResolutionQuasiSectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] (i : I ⟶ G) (R : TorusResolution i),
    ∃ n : ℕ, 0 < n ∧ ∃ g : R.T.toGrp ⟶ R.Tsc.toGrp,
      (R.r ≫ g).hom.hom = (𝟙 R.Tsc.toGrp.X) ^ n

/-- The three inputs for the finiteness of `H¹ab(𝔸_F/F,G)`. -/
def AmbientClassInputs : Prop :=
  TorusClassH1FiniteStatement.{u} ∧ TorusClassH2TorsionFiniteStatement.{u} ∧
    ResolutionQuasiSectionStatement.{u}

/-- A quasi-section of `r` inverts `r` on adelic classes up to the `n`-th power. -/
theorem classMap_quasiSection {F : Type u} [Field F] [NumberField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (r : U.toGrp ⟶ T.toGrp)
    (g : T.toGrp ⟶ U.toGrp) (n : ℕ) (h : (r ≫ g).hom.hom = (𝟙 U.toGrp.X) ^ n)
    (x : Classes U) : classMap g (classMap r x) = x ^ n := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change proj U (x ≫ (r ≫ g).hom.hom) = proj U x ^ n
    rw [h, MonObj.comp_pow, Category.comp_id, ← map_pow]

/-- The three inputs give finiteness of `H¹ab(𝔸_F/F,G)` for every torus resolution. -/
theorem finite_ambientClassH1_of_inputs (h : AmbientClassInputs.{u})
    {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] (i : I ⟶ G) (R : TorusResolution i) :
    Finite R.AmbientClassH1 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨n, hn, g, hg⟩ := h3 i R
  have : Subsingleton R.shiftedAmbient.C := inferInstanceAs (Subsingleton PUnit)
  exact R.shiftedAmbient.finite_H0_of_quasiSection (classMap g) (classMap_action g)
    (classMap_quasiSection R.r g n hg) (h1 R.T R.maxT.1) (h2 R.Tsc R.maxTsc.1 n hn)

end Langlands.Stabilization.TwistedElliptic
