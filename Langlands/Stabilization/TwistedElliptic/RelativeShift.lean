import Langlands.Stabilization.TwistedElliptic.ShiftedComparison
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction
import Langlands.Stabilization.TwistedElliptic.EllipticIndexInputs

/-! # Extending relative transport to the shifted stable and ambient complexes -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace TorusResolution

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G}

/-- The additional data on `T` needed to shift the relative transport.
The correction `Z` extends the first relative homotopy along `r`. -/
structure RelativeLift (R S : TorusResolution i) where
  φ : R.tori.classes.Transport S.tori.classes
  t : Classes R.T →* Classes S.T
  Z : Gal F → Classes R.T →* Classes S.Ssc
  lcZ : ∀ y, IsLocallyConstant fun σ => Z σ y
  bijA : Function.Bijective φ.a
  bijB : Function.Bijective φ.b
  bijC : Function.Bijective φ.c
  bijT : Function.Bijective t
  squareR : ∀ x, t (classMap R.r x) = classMap S.r (φ.b x)
  squareV : ∀ y, φ.c (classMap R.v y) = classMap S.v (t y)
  squareU : ∀ σ x, Z σ (classMap R.r x) = φ.U σ x
  actT : ∀ σ y, classAction S.T σ (t y) = t (classAction R.T σ y) *
    classMap S.r (classMap S.f (Z σ y) * (show Classes S.Tsc from φ.V σ (classMap R.v y)))
  actZ : ∀ σ τ y, classAction S.Ssc σ (Z τ y) =
    Z (σ * τ) y / ((show Classes S.Ssc from φ.W σ τ (classMap R.v y)) *
      Z σ (classAction R.T τ y))

namespace RelativeLift

variable {R S : TorusResolution i} (L : R.RelativeLift S)

/-- The relative correction on `V`, with the coefficient groups unfolded. -/
abbrev Y (σ : Gal F) : Classes R.V →* Classes S.Tsc := L.φ.V σ

private theorem actY (σ τ : Gal F) (z : Classes R.V) :
    classAction S.Tsc σ (L.Y τ z) = classMap S.f (L.φ.W σ τ z) * L.Y (σ * τ) z /
      L.Y σ (classAction R.V τ z) :=
  L.φ.actV σ τ z

private theorem stable_square (x : Classes R.Ssc) :
    L.t (classMap (R.f ≫ R.r) x) = classMap (S.f ≫ S.r) (L.φ.a x) := by
  rw [← classMap_comp R.f R.r, ← classMap_comp S.f S.r, L.squareR]
  exact congrArg (classMap S.r) (L.φ.squareF x)

private theorem stable_actA (σ : Gal F) (x : Classes R.Ssc) :
    classAction S.Ssc σ (L.φ.a x) =
      (show Classes S.Ssc from L.φ.a (classAction R.Ssc σ x)) * L.Z σ (classMap (R.f ≫ R.r) x) := by
  rw [← classMap_comp R.f R.r, L.squareU]
  exact L.φ.actA σ x

private theorem stable_actB (σ : Gal F) (y : Classes R.T) :
    classAction S.T σ (L.t y) = L.t (classAction R.T σ y) *
      classMap (S.f ≫ S.r) (L.Z σ y) * classMap S.r (L.Y σ (classMap R.v y)) := by
  rw [L.actT, map_mul, classMap_comp, mul_assoc]
  rfl

private theorem stable_actC (σ : Gal F) (z : Classes R.V) :
    classAction S.V σ (L.φ.c z) = (show Classes S.V from L.φ.c (classAction R.V σ z)) *
      classMap S.v (classMap S.r (L.Y σ z)) := by
  rw [classMap_comp]
  exact L.φ.actC σ z

private theorem stable_actV (σ τ : Gal F) (z : Classes R.V) :
    classAction S.T σ (classMap S.r (L.Y τ z)) =
      classMap (S.f ≫ S.r) (L.φ.W σ τ z) * classMap S.r (L.Y (σ * τ) z) /
        classMap S.r (L.Y σ (classAction R.V τ z)) := by
  rw [← classMap_action S.r, L.actY, map_div, map_mul, classMap_comp]

set_option maxHeartbeats 2400000 in
/-- Move the middle coefficient from `Tsc` to `T` and postcompose
the correction on `V` by `r`. -/
def stable : R.shiftedStable.classes.Transport S.shiftedStable.classes where
  a := L.φ.a
  b := L.t
  c := L.φ.c
  squareF := L.stable_square
  squareG := L.squareV
  U := L.Z
  V σ := (classMap S.r).comp (L.Y σ)
  W := L.φ.W
  lcU := L.lcZ
  lcV z := (L.φ.lcV z).comp (classMap S.r)
  lcW := L.φ.lcW
  actA := L.stable_actA
  actB := L.stable_actB
  actC := L.stable_actC
  actU := L.actZ
  actV := L.stable_actV
  actW := L.φ.actW

/-- The two relative corrections combine to a single homotopy on `T`. -/
def ambientU (σ : Gal F) : Classes R.T →* Classes S.Tsc :=
  (classMap S.f).comp (L.Z σ) * (L.Y σ).comp (classMap R.v)

theorem ambientU_apply (σ : Gal F) (y : Classes R.T) :
    L.ambientU σ y = classMap S.f (L.Z σ y) * L.Y σ (classMap R.v y) := rfl

theorem actAmbientU (σ τ : Gal F) (y : Classes R.T) :
    classAction S.Tsc σ (L.ambientU τ y) =
      L.ambientU (σ * τ) y / L.ambientU σ (classAction R.T τ y) := by
  simp only [ambientU_apply, map_mul, ← classMap_action S.f, L.actZ, L.actY, map_div,
    classMap_action R.v]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- Retain `Tsc` in the first position and use `T` in the second. -/
def ambient : R.shiftedAmbient.Transport S.shiftedAmbient where
  a := L.φ.b
  b := L.t
  c := 1
  squareF := L.squareR
  squareG _ := rfl
  U := L.ambientU
  V _ := 1
  W _ _ := 1
  lcU y := ((L.lcZ y).comp (classMap S.f)).mul (L.φ.lcV (classMap R.v y))
  lcV _ := IsLocallyConstant.const _
  lcW _ := IsLocallyConstant.const _
  actA σ x := by
    change classAction S.Tsc σ (L.φ.b x) =
      (show Classes S.Tsc from L.φ.b (classAction R.Tsc σ x)) * L.ambientU σ (classMap R.r x)
    rw [ambientU_apply, L.squareU, classMap_comp, ← mul_assoc]
    exact L.φ.actB σ x
  actB σ y := by
    rw [MonoidHom.one_apply, mul_one]
    exact L.actT σ y
  actC _ _ := Subsingleton.elim (α := PUnit.{u+1}) _ _
  actU σ τ y := by
    rw [MonoidHom.one_apply, one_mul]
    exact L.actAmbientU σ τ y
  actV _ _ _ := by simp only [MonoidHom.one_apply, map_one, mul_one, div_one]
  actW _ _ _ _ := by simp only [MonoidHom.one_apply, map_one, mul_one, div_one]

/-- The relative correction on the last coefficient witnesses commutativity
of the shifted square up to a total boundary. -/
def comparison : R.ShiftedComparison S where
  stable := L.stable
  ambient := L.ambient
  Y := L.Y
  lcY := L.φ.lcV
  bijStableA := L.bijA
  bijStableB := L.bijT
  bijStableC := L.bijC
  bijAmbientA := L.bijB
  bijAmbientB := L.bijT
  squareA := L.φ.squareF
  squareB _ := rfl
  squareU := L.ambientU_apply
  squareV _ _ := rfl
  squareW σ τ z := by
    change classMap S.f (L.φ.W σ τ z) =
      classAction S.Tsc σ (L.Y τ z) * L.Y σ (classAction R.V τ z) / L.Y (σ * τ) z
    rw [L.actY, div_mul_cancel, mul_div_cancel_right]

theorem d_eq (L : R.RelativeLift S) : R.d = S.d := L.comparison.d_eq

end RelativeLift

end TorusResolution

open GroupScheme Centralizer

/-- For a quasi-semisimple rational point, the relative complex can be
transported between resolutions with compatible data on the ambient torus. -/
def RelativeLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ R S : TorusResolution (stableι hG θ p), Nonempty (R.RelativeLift S)

/-- The relative lift supplies the isomorphism of the degree-one cokernels. -/
theorem resolutionIndex_of_relativeLift (h : RelativeLiftStatement.{u}) :
    ResolutionIndexStatement.{u} := by
  intro F _ _ G hG θ p hp R S
  exact (h hG θ p hp R S).some.d_eq

end Langlands.Stabilization.TwistedElliptic
