import Langlands.Stabilization.StandardModel.CentralTorus

/-! # A connected reductive group with all tori in one central torus -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ProjectionDeterminants

open Endoscopy.Parameter Coefficient SigmaRecursion EigenvalueGroup MvPolynomial
  CentralQuotientReduction

variable {n : ℕ} {G T : Subgroup (ComplexGL n)}

theorem dense (ha : Algebraic G) (hc : neutral G = G) {S : Set (ComplexGL n)} (hs : IsClosed S)
    (h : ∀ g ∈ G, (∀ i, eval (matrixCoords g) (equation n i) ≠ 0) → g ∈ S) :
    (G : Set (ComplexGL n)) ⊆ S := by
  have hp : PreconnectedSpace G := hc ▸ NeutralBaire.preconnected G
  have hl : LocallyCompactSpace G := hc ▸ NeutralBaire.locally_compact ha
  let U (i : Tests) := {x : G | eval (matrixCoords x.val) (equation n i) ≠ 0}
  have ho (i) : IsOpen (U i) :=
    isOpen_ne_fun (NeutralBaire.continuous (equation n i)) continuous_const
  have hd (i) : Dense (U i) := PolynomialDensity.dense_eval G _ ⟨1,nonzero n i⟩
  have hm : (⋂ i, U i) ⊆ Subtype.val ⁻¹' S :=
    fun x hx => h x.val x.property (Set.mem_iInter.mp hx)
  intro x hx
  exact closure_minimal hm (hs.preimage continuous_subtype_val)
    (dense_iInter_of_isOpen ho hd (⟨x,hx⟩ : G))

theorem unipotent_of_no_tori (ha : Algebraic G) (hc : neutral G = G)
    (hn : ∀ U : Subgroup (ComplexGL n), U ≤ G → TorusChart U → U = ⊥) :
    UnipotentTangent.Unipotent G := by
  let k := Module.finrank ℂ (LoweringMatrices.V n)
  let S := {x : ComplexGL n | (x.val-1)^k = 0}
  have hs : IsClosed S := isClosed_eq ((Units.continuous_val.sub continuous_const).pow k)
    continuous_const
  have hm : (G : Set (ComplexGL n)) ⊆ S := by
    apply dense ha hc hs
    intro g hg ht
    obtain ⟨U,hu,⟨c⟩,t,hm,u,_,he,_,rfl⟩ := CyclicCoordinates.decompose ha hg ht
    rw [hn U hu c, Subgroup.mem_bot] at hm
    rw [hm,one_mul]
    exact UnipotentTangent.uniform he
  exact fun _ hx => ⟨k,hm hx⟩

theorem unipotent_neutral (ha : Algebraic G) {x : ComplexGL n} (hx : x ∈ G)
    (hn : IsNilpotent (x.val-1)) : x ∈ neutral G := by
  have hc := UnipotentTangent.covered hn
  have he : generated x = ⊥ := by
    apply bot_unique
    rw [generated,Subgroup.closure_le]
    intro a h
    obtain ⟨u,hu⟩ := hc a.val h
    exact (Units.ext hu : u.val = a) ▸ u.property
  have hi := covered_inv x
  rw [he] at hi
  let L : ExponentialPolynomials.Logarithms ⊥ :=
    ⟨fun _ => 0,fun _ _ => (add_zero _).symm,fun a => by
      have e : a.val = 1 := a.property
      rw [e,Units.val_one,Complex.exp_zero]⟩
  exact MatrixInterpolation.mem_neutral L ha hx hc hi

theorem criterion (hr : Reductive G) (hc : neutral G = G) (c : TorusChart T)
    (ht : ∀ U : Subgroup (ComplexGL n), U ≤ G → TorusChart U → U ≤ T)
    (hz : ∀ t ∈ T, ∀ g ∈ G, t*g = g*t) : G ≤ T := by
  have hk := algebraic hr.1
  have hu : UnipotentTangent.Unipotent (neutral (kernel G)) := by
    apply unipotent_of_no_tori hk.neutral (neutral_idem _)
    intro U hU b
    have h := hU.trans (neutral_le_self _)
    have h' : U ≤ G := fun _ hx => (h hx).1
    exact no_torus b h (fun u hmem => hz u (ht U h' b hmem))
  have he : neutral (kernel G) = ⊥ := by
    refine hr.2 _ (fun _ h => (neutral_le_self _ h).1) hk.neutral (neutral_idem _)
      (fun g hg _ h => LoweringMatrices.normal_neutral (normal g hg) h) hu
  apply dense hr.1 hc (FiniteComponentLift.closed c.closed)
  intro g hg h
  obtain ⟨U,hU,⟨b⟩,t,ht',u,hg',hn,_,rfl⟩ := CyclicCoordinates.decompose hr.1 hg h
  have hm := unipotent_neutral hk (mem_of_unipotent hg' hn) hn
  rw [he, Subgroup.mem_bot] at hm
  rw [hm,mul_one]
  exact ht U hU b ht'

end Langlands.Stabilization.StandardModel.ProjectionDeterminants
