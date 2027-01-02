import Langlands.TraceFormula.Ordinary.LeviDescent
import Langlands.TraceFormula.TwistedParabolic.Character
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight

/-! # Semistandard indices and weights in the twisted spectral expansion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.TraceFormula.TwistedParabolic

namespace Langlands.TraceFormula.TwistedDiscrete.SpectralOuter

/-- The determinant of `u - 1` on `A / (A ∩ B)`. A failure to preserve the
flag returns zero, so it cannot produce a regular element. -/
def displacementDet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Submodule ℝ E) (u : Module.End ℝ E) : ℝ :=
  if h : A ≤ A.comap (u - 1) then
    let v := (u - 1).restrict h
    let C := B.comap A.subtype
    if k : C ≤ C.comap v then ProperLevi.quotientDet C v k else 0
  else 0

variable {F : Type} [Field F] {S : Ordinary.LeviSystem F} [IsAffineHom S.G.X.hom]
  [Mono S.i.hom.hom.left] {ν : cocharacterLattice S.T} {θ : S.G ≅ S.G}
  (b : BasedAction S.i ν θ)

/-- Real span of the cocharacters of the minimal split torus centralizing `M`. -/
def heights (M : S.Levi) : Submodule ℝ (V S.T) :=
  Submodule.span ℝ {x | ∃ ζ : cocharacterLattice S.T,
    M.val ≤ Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ S.i) ∧ x = 1 ⊗ₜ[ℤ] ζ}

/-- Underlying Levis of the twisted parabolic subsets containing the based
minimal Levi subset. A Levi is counted once, regardless of its parabolic. -/
abbrev Levi (_b : BasedAction S.i ν θ) :=
  {L : S.Levi // ∃ p : SemistandardSpectralParabolicFiber S.i L,
    Preserves θ p.val.parabolic ∧ Preserves θ L.val}

/-- The order of the subgroup of `W₀ᴸ` normalizing the fixed split directions. -/
def fixedWeylOrder (L : S.Levi) : ℕ :=
  Nat.card {w : semistandardLeviRelativeWeylSubgroup S.i L //
    b.fixedTorus.map (relativeWeylRealAction S.i w.val).toLinearMap = b.fixedTorus}

/-- The action of the rational representative `n_w δ` on minimal heights. -/
def twistedAction (w : relativeWeylGroup S.i) : Module.End ℝ (V S.T) :=
  (relativeWeylRealAction S.i w).toLinearMap.comp (cocharacterMapReal b.torus.hom)

/-- Displacement of the twist on ordinary relative heights modulo their fixed part. -/
def movingDet (L : S.Levi) : ℝ :=
  displacementDet (heights L) (heights S.ambient ⊔ b.fixedTorus)
    (cocharacterMapReal b.torus.hom)

/-- Displacement on the ordinary quotient `𝔞_M / 𝔞_L`. -/
def regularDet (L M : S.Levi) (w : relativeWeylGroup S.i) : ℝ :=
  displacementDet (heights M) (heights L) (twistedAction b w)

/-- Rational lifts in `L` carrying `M` to itself after the twist, with the
nonvanishing determinant condition on the relative quotient. -/
def representatives (L M : S.Levi) : Set (relativeWeylGroup S.i) :=
  {w | (∃ n : normalizerPoints S.i, (n : rationalPoints S.G) ∈ L.val.rationalPoints ∧
    (QuotientGroup.mk n : relativeWeylGroup S.i) = w ∧
    Preserves (θ ≪≫ S.G.innerIso (n : rationalPoints S.G)) M.val) ∧
    regularDet b L M w ≠ 0}

/-- Left quotient by the target Levi Weyl subgroup. -/
def regularRel (L M : S.Levi) : Setoid (representatives b L M) :=
  (QuotientGroup.rightRel (semistandardLeviRelativeWeylSubgroup S.i M)).comap Subtype.val

/-- Regular twisted Weyl classes in the chosen outer Levi. -/
abbrev Regular (L M : S.Levi) := Quotient (regularRel b L M)

/-- The three finite indices, with the middle one ranging over all ordinary
semistandard Levis in `L`. -/
abbrev Index := Σ L : Levi b, Σ M : {M : S.Levi // M ≤ L.val}, Regular b L.val M.val

instance regularFintype (L M : S.Levi) : Fintype (Regular b L M) := by
  haveI := S.reductive.finite_relativeWeylGroup S.i S.maximal
  exact Fintype.ofFinite _

instance indexFintype : Fintype (Index b) := by
  unfold Index
  infer_instance

/-- Both Weyl ratios and both absolute inverse determinants. -/
def coefficient (L M : S.Levi) (w : Regular b L M) : ℂ :=
  ((fixedWeylOrder b L : ℂ) / fixedWeylOrder b S.ambient) * (↑|movingDet b L| : ℂ)⁻¹ *
    S.weight L M * (↑|regularDet b L M w.out.val| : ℂ)⁻¹

/-- Validity of the two quotient actions, independence of the regular
determinant and cancellation of the outer Weyl order in the identity case. -/
def WeightStatement : Prop :=
  ∀ (F : Type) [Field F] (S : Ordinary.LeviSystem F) [IsAffineHom S.G.X.hom]
    [Mono S.i.hom.hom.left] (ν : cocharacterLattice S.T), IsGenericCocharacter S.i ν →
    ∀ (θ : S.G ≅ S.G) (b : BasedAction S.i ν θ),
    (∃ d : ℕ, 0 < d ∧ cocharacterMapReal b.torus.hom ^ d = 1) →
    (∀ L : S.Levi, 0 < fixedWeylOrder b L) ∧
    (∀ L : Levi b, (heights L.val).map (cocharacterMapReal b.torus.hom) = heights L.val ∧
      (heights S.ambient).map (cocharacterMapReal b.torus.hom) = heights S.ambient ∧
      movingDet b L.val ≠ 0 ∧
      ∀ (M : S.Levi), M ≤ L.val →
        heights L.val ≤ heights M ∧
        (∀ w : representatives b L.val M,
          (heights M).map (twistedAction b w.val) = heights M ∧
          (heights L.val).map (twistedAction b w.val) = heights L.val) ∧
        ∀ w w' : representatives b L.val M, (regularRel b L.val M).r w w' →
          regularDet b L.val M w.val = regularDet b L.val M w'.val) ∧
    (b.torus = Iso.refl S.T →
      (∀ L : S.Levi, fixedWeylOrder b L = S.weylOrder L ∧ movingDet b L = 1) ∧
      ∀ (L M : S.Levi) (w : Regular b L M), coefficient b L M w =
        S.weight S.ambient M * (↑|regularDet b L M w.out.val| : ℂ)⁻¹)

end Langlands.TraceFormula.TwistedDiscrete.SpectralOuter
