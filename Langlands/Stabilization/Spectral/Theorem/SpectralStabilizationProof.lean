import Langlands.Stabilization.Spectral.Theorem.SpectralStabilization
import Langlands.Stabilization.Spectral.Theorem.OrbitalCoefficientsProof
import Langlands.Stabilization.Spectral.Theorem.PropagationProof
import Langlands.Stabilization.Spectral.SharpRemovalProof
import Langlands.Stabilization.Spectral.AdelicSpectralIdentityProof

/-! # Proof of the global spectral induction step -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp Descent

universe v w v' w' u r t z

namespace Formula

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {E : AdelicEndoscopicFamily.{v,w,v',w',u} S} {d : I → ℂ} {N : AdelicSpectralNorms D}
  {P : AdelicDiscreteModel D} {X : Formula.{v,w,v',w',u,r} E d}

/-- Compare the two regroupings of the full difference. -/
theorem Induction.difference (h : X.Induction) (ht : TripletDescentStatement.{0,u,u,u,u})
    (hE : E.Inputs N) (he : E.Exhausts false) (V) (hr : ram ⊆ V)
    (g : D.Test) (hg : IsUnitOff K.L V g.val) :
    (X.geometry V hr).difference g = S.trace d g - E.distribution g := by
  have hred := adelicTraceReduction ht E N hE X.intervals h.geometric he (S.trace d) V hr g hg
    (X.expansion V hr g hg) (h.weighted V hr g hg) (Or.inr (h.spectral V hr g hg))
  exact (X.regroup V hr g hg).symm.trans (hred.1.trans hred.2)

/-- X.8.1(3) followed by the multiplier argument on the restricted set. -/
theorem ExceptionalInputs.restricted (Y : ExceptionalInputs.{v,w,v',w',u,r,t,z} X N)
    (h : X.Induction) (ht : TripletDescentStatement.{0,u,u,u,u})
    (hd : S.IsSemiFinite N d) (hE : E.Inputs N) (he : E.Exhausts false)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (V) (hr : ram ⊆ V) :
    RestrictedAt Y.A S d E.coefficients ν V (X.allowed Y.A V hr) := by
  obtain ⟨hb, hb', _⟩ := adelicDiscreteDecomposition E N hE
  have hz (g : D.Test) (hg : g ∈ Y.tests) : S.trace (d - E.coefficients) g = 0 := by
    obtain ⟨U, hu, hunit, hoff⟩ := Y.orbital hg
    rw [S.trace_sub hd hb, hb', ← h.difference ht hE he U hu g hunit]
    exact finsum_eq_zero_of_forall_eq_zero fun O => (X.geometry U hu).term_zero O g (hoff O)
  have hν := (adelicMultiplierSeparation S N _ (S.isSemiFinite_sub hd hb) Y.tests
    (fun f _ => (adelicTestTypes D K).2.1 f) (fun f _ => (adelicTestTypes D K).1 f) Y.peaks hz).1
  intro p hp hm f hf g hg
  rw [← sub_eq_zero, ← S.traceAt_sub hd.finite_at_types hb.finite_at_types]
  exact hν g (Y.contains ⟨V, hr, p, hp, hm, f, hf, hg⟩) ν

/-- Eliminate the local condition at each infinitesimal character, and
recover the coefficients by trace determination on large levels. -/
theorem ExceptionalInputs.coefficients (Y : ExceptionalInputs.{v,w,v',w',u,r,t,z} X N)
    (h : X.Induction) (ht : TripletDescentStatement.{0,u,u,u,u})
    (hP : P.Realizes K S N d) (hE : E.Inputs N) (he : E.Exhausts false) : d = E.coefficients := by
  obtain ⟨U, hu⟩ := Y.large
  have hb := (adelicDiscreteDecomposition E N hE).1
  have hdet := (adelicTraceDetermination S N d E.coefficients hP.1 hb).1
  funext i
  let ν := S.infinitesimal i
  have hν : S.infinitesimalPart d ν = S.infinitesimalPart E.coefficients ν := by
    apply (hdet ν).mp
    apply (eventually_ge_atTop (ram ∪ U)).mono
    intro V hV
    have hr : ram ⊆ V := Finset.subset_union_left.trans hV
    have hs : U ⊆ V := Finset.subset_union_right.trans hV
    have hv : Y.A.Large (places V) := Y.A.large_mono (Finset.disjSum_mono Finset.Subset.rfl hs) hu
    let C := Y.atChar ν
    let _ := C.add
    let _ := C.module
    obtain ⟨W, hw, hc⟩ := C.cover V hr hv
    have hallowed := Y.restricted h ht hP.1 hE he ν V hr
    have hrest := propagation C.family C.tests N d hP.1 hE C.compares hr hv _ W hc hallowed
    exact (sharpRemoval C.family C.tests P N d hP hE C.compares hr hv W hw hrest).2
      (Y.density V hr hv)
  simpa [AdelicSpectrum.infinitesimalPart, ν] using congrFun hν i

end Formula

theorem spectralStabilization : SpectralStabilizationStatement.{v,w,v',w',u,r,t,z} := by
  intro ht F _ _ G _ _ _ D K ram I S E P N d X hP hE he h hs
  have hspec := adelicSpectralIdentity E P N d hP hE he
  have hc : d = E.coefficients := by
    rcases hs with ⟨hn, hp⟩ | Y
    · have ha := (adelicDiscreteDecomposition E N hE).1
      apply ((adelicTraceDetermination S N d E.coefficients hP.1 ha).2.2 hp).mp
      apply (eventually_ge_atTop ram).mono
      intro V hr g hg
      rw [(adelicDiscreteDecomposition E N hE).2.1, ← sub_eq_zero, ← h.difference ht hE he V hr g hg]
      exact finsum_eq_zero_of_forall_eq_zero fun O =>
        (X.geometry V hr).term_zero O g (by simp [hn V hr])
    · exact (Classical.choice Y).coefficients h ht hP hE he
  have htr := (congrArg S.trace hc).trans (adelicDiscreteDecomposition E N hE).2.1
  have hid := hspec.2.1.mpr hc
  refine ⟨htr, hid, hspec.2.2.2.1.mpr (hspec.2.2.1.mpr hid), hc, ?_⟩
  intro V hr g hg
  rw [X.regroup V hr g hg, h.difference ht hE he V hr g hg, htr, sub_self]
  exact ⟨rfl, rfl⟩

end Langlands.Stabilization.Spectral.Theorem
