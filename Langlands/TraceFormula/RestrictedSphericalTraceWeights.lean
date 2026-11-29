import Langlands.BaseChange.UnitTwistedTrace
import Langlands.TraceFormula.RestrictedTraceSphericalPadding

/-! # Spherical weights of a restricted product of local twisted traces -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Langlands.TraceFormula

open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange RestrictedPadding

universe uι uA uG uV

/-- Uniform spherical weights for a restricted product of local twisted traces.

Let `G p` be a family of Hausdorff, locally compact, totally disconnected topological
groups with Haar measures `μ p`, compact open subgroups `U p`, admissible representations
`ρ p` and endomorphisms `T p` of their spaces. Let a relation `Q` between functions on a
set `A` with coordinates `coord p : A → G p` and complex numbers satisfy, for every finite
set of indices containing a finite set `Ebad` and every family `fs` of Schwartz–Bruhat
functions on it, `Q` of the restricted test function of `fs` and of `c` times the product
of the twisted traces `tr (ρ p (fs p) ∘ T p)`. Outside `Ebad` let `U p` have measure one,
let its fixed vectors in `ρ p` form a line and let `T p` fix them.

Fix a finite set `B` outside which `U p` has measure one and the corner Hecke algebra of
`U p` acts on the `U p`-fixed vectors of `ρ p` through scalars `χ p h`. Then for every
finite set `S` disjoint from `B`, every family `fs` on `B` and all corner elements `h p`,
`Q` holds for the restricted test function with `fs` on `B` and `h p` on `S`, and the
number `c`, times the twisted traces of the indicators of `U p` over `Ebad \ B`, times
the twisted traces of `fs` over `B`, times the product of the `χ p (h p)` over `S`. -/
def RestrictedSphericalTraceWeightsStatement : Prop :=
  ∀ (ι : Type uι) [DecidableEq ι] (A : Type uA)
    (G : ι → Type uG) [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
    [∀ p, IsTopologicalGroup (G p)] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
    [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
    [∀ p, TotallyDisconnectedSpace (G p)]
    (V : ι → Type uV) [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
    (ρ : ∀ p, Representation ℂ (G p) (V p)) (hρ : ∀ p, IsAdmissible (ρ p))
    (U : ∀ p, OpenSubgroup (G p)) (hU : ∀ p, IsCompact (U p : Set (G p)))
    (T : ∀ p, Module.End ℂ (V p))
    (coord : ∀ p, A → G p) (w : A → ℂ) (Q : (A → ℂ) → ℂ → Prop) (Ebad : Finset ι) (c : ℂ),
    (∀ p, p ∉ Ebad → μ p (U p : Set (G p)) = 1 ∧
      Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1 ∧
      ∀ x ∈ fixedVectors (ρ p) (U p).toSubgroup, T p x = x) →
    (∀ places : Finset ι, Ebad ⊆ places → ∀ fs : ∀ p : places, SchwartzBruhat (G p.1),
      Q (restrictedTest coord (fun p => (U p : Set (G p)))
          (fun p (t : SchwartzBruhat (G p)) x => t x) w places fs)
        (c * ∏ p : places, twistedDistribution (μ p.1) (ρ p.1) (hρ p.1) (T p.1) (fs p))) →
    ∀ (B : Finset ι), (∀ p, p ∉ B → μ p (U p : Set (G p)) = 1) →
    ∀ (χ : ∀ p, HeckeAlgebra.Corner (μ p) (U p) (hU p) → ℂ),
    (∀ p, p ∉ B → ∀ h v, cornerAction (μ p) (ρ p) (hρ p).1 (U p) (hU p) h v = χ p h • v) →
    ∀ (S : Finset ι), Disjoint B S → ∀ (fs : ∀ p : B, SchwartzBruhat (G p.1))
      (h : ∀ p, HeckeAlgebra.Corner (μ p) (U p) (hU p)),
      let test p (h : HeckeAlgebra.Corner (μ p) (U p) (hU p)) : SchwartzBruhat (G p) :=
        HeckeAlgebra.Corner.toHeckeAlgebra (μ p) (U p) (hU p) h
      Q (restrictedTest coord (fun p => (U p : Set (G p)))
          (fun p (t : SchwartzBruhat (G p)) x => t x) w (B ∪ S)
          (padFamily (fun p => test p (h p)) B (B ∪ S) fs))
        (c * (∏ p ∈ Ebad \ B, twistedDistribution (μ p) (ρ p) (hρ p) (T p)
              (TestFunction.subgroupIndicator (U p) (hU p))) *
          (∏ p : B, twistedDistribution (μ p.1) (ρ p.1) (hρ p.1) (T p.1) (fs p)) *
          ∏ p ∈ S, χ p (h p))

/-- The unit traces are one outside the exceptional set, and a corner element has twisted
trace its scalar times the unit trace; then apply the abstract padding. -/
theorem restrictedSphericalTraceWeights :
    RestrictedSphericalTraceWeightsStatement.{uι, uA, uG, uV} := by
  intro ι _ A G _ _ _ _ _ _ _ _ V _ _ μ _ ρ hρ U hU T coord w Q Ebad c hgood hQ B hB χ hχ S hBS
    fs h test
  have hreal (p : ι) (hp : μ p (U p : Set (G p)) = 1) : (μ p).real (U p : Set (G p)) = 1 := by
    rw [measureReal_def, hp, ENNReal.toReal_one]
  refine restrictedTraceSphericalPadding ι A G (fun p => SchwartzBruhat (G p)) coord
    (fun p => (U p : Set (G p))) (fun p (t : SchwartzBruhat (G p)) x => t x) w
    (fun p => TestFunction.subgroupIndicator (U p) (hU p)) (fun p x => rfl) Q
    (fun p t => twistedDistribution (μ p) (ρ p) (hρ p) (T p) t) Ebad c hQ B
    (fun p => twistedDistribution (μ p) (ρ p) (hρ p) (T p)
      (TestFunction.subgroupIndicator (U p) (hU p))) (fun p => rfl) ?_
    (fun p => HeckeAlgebra.Corner (μ p) (U p) (hU p)) test χ ?_ S hBS fs h
  · intro p hp
    obtain ⟨hμ, hfin, hT⟩ := hgood p hp
    rw [(unitTwistedTrace (G p) (V p) (μ p) (ρ p) (hρ p) (U p) (hU p) (T p)).1 hT, hreal p hμ, hfin]
    norm_num
  · intro p hp k
    have key := (unitTwistedTrace (G p) (V p) (μ p) (ρ p) (hρ p) (U p) (hU p) (T p)).2 k (χ p k)
      (hχ p hp k)
    rw [hreal p (hB p hp), Complex.ofReal_one, inv_one, mul_one] at key
    exact key

end Langlands.TraceFormula
