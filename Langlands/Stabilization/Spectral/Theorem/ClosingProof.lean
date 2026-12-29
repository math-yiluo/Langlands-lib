import Langlands.Stabilization.Spectral.Theorem.Closing
import Langlands.Stabilization.Spectral.Theorem.SpectralStabilizationProof

/-! # Geometric recovery and the induction by dimension -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
open scoped Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global AdelicTwist.Stability Descent

universe v w v' w' u r t z

theorem closing : ClosingStatement.{v,w,v',w',u,r,t,z} := by
  intro ht F _ _
  have step (C : Situation.{v,w,v',w',u,r} F) (h : Situation.Inputs.{v,w,v',w',u,r,t,z} C) :
      C.GlobalIdentities := by
    obtain ⟨hp, he, hall, hi, X, hx, hind, hsep⟩ := h
    obtain ⟨htr, hid, htest, _, hz⟩ := spectralStabilization ht C.P C.N C.d X hp he hall hind hsep
    refine ⟨htr, hid, htest, ?_⟩
    intro V hr
    apply (orbitalCoefficients.{r,t} (C.geometry V hr)).2.2 (hi V hr)
    intro g hg
    rw [← hx]
    exact (hz V hr g hg).2
  refine ⟨step, ?_⟩
  intro family h
  have all (C : Situation.{v,w,v',w',u,r} F) (hc : C ∈ family) : C.GlobalIdentities := by
    induction C using (measure (fun B : Situation.{v,w,v',w',u,r} F => B.D.dim)).wf.induction with
    | h C ih => exact step C (h C hc (fun B hb hlt => ih B hlt hb))
  refine ⟨all, ?_⟩
  intro V S hcover
  have hs : S.VI54Statement := by
    intro j
    obtain ⟨C, hc, hr, hj⟩ := hcover j
    let Holds := fun a : Σ R : GeometricCoefficients.System.{r} F (places V), R.I =>
      ∀ O, a.1.AE a.2 O = (a.1.input a.2).invariant O
    change Holds ⟨S, j⟩
    rw [← hj]
    exact ((all C hc).2.2.2 V hr).2
  exact ⟨hs, fun _ i O _ => hs i O⟩

end Langlands.Stabilization.Spectral.Theorem
