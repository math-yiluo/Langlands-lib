import Langlands.Stabilization.Spectral.CorootRadial
import Langlands.Global.ArthurTruncation
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # The radial equation after relative truncation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- Relative truncation sends the normalized constant-term section to the
normalized profile of the truncation and transports the radial equation
pointwise to the norm-one Levi times the compact subgroup. -/
def TruncatedRadialStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓓 : InductionData F G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (S : Finset (characterLattice T)), S ⊆ simpleFinset ν 𝓓.hG hi →
    let fam := StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
    let Q := fam.finsetIndex S
    ∀ (hP : IsIwasawaCompact (fam.p Q) 𝓓.K) (Tp : V T)
      {n d : ℕ} {X : Fin n → smoothModel F 𝓓.d}
      {v : Module.Basis (Fin d) ℝ (fam.relativeSimpleRoots Q → ℝ)},
      CorootHeightEquation X fam Q hP v →
      ∀ {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
        {x : Lp ℂ 2 (canonicalMeasure F G)} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G},
        RepresentsEigenrow 𝓓 X U x s f →
        let Λ := relativeTruncation 𝓓.hG hi D hK hρ S Tp
        let z := fun y : normOneSubgroup F (fam.M Q) × 𝓓.K =>
          AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q) y.1.val * y.2.val
        let ψ := fam.constantTerm Q (evaluate F G f.val)
        let u := fun b => heightSection fam Q hP ψ (corootHeight fam Q b)
        let φ := fun b y => Real.sqrt (fam.relativeSplitCoordinateDensity Q b).toReal •
          Λ (evaluate F G f.val) (fam.relativeSplitAdelicPoint Q b * z y)
        let Kinf := 𝓓.K.comap (ofInfinite F G).toMonoidHom
        ∃ ha : ∀ b, fam.IsAutomorphicOn 𝓓.hsmooth Kinf 𝓓.rho Q (u b),
          ∀ b y, Λ (u b) (z y) = φ b y ∧
            Λ (sliceEllipticAction 𝓓.hsmooth 𝓓.hcalc (normOneTangent 𝓓.hsmooth 𝓓.hG ∘ X)
              (ha b).2.1) (z y) = (s : ℂ) * φ b y +
                ∑ j, deriv (deriv (fun t : ℝ => φ (b + t • v j) y)) 0

end Langlands.Stabilization.Spectral
