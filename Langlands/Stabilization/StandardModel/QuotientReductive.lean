import Langlands.Stabilization.StandardModel.QuotientComponents

/-! Reductivity of algebraic matrix quotients by central kernels. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.QuotientComponents

open Endoscopy.Parameter Coefficient SigmaRecursion CentralQuotientReduction
  WeylCoordinates ProjectionDeterminants LaurentImage

variable {n m : ℕ} {G T : Subgroup (ComplexGL n)} {H U : Subgroup (ComplexGL m)}
  {q : G →* H}

theorem torsion_unipotent {x : ComplexGL n} (hf : IsOfFinOrder x)
    (hu : IsNilpotent (x.val-1)) : x = 1 := by
  have h := hf.finite_powers
  rw [hf.powers_eq_zpowers] at h
  have : Finite (Subgroup.zpowers x) := h.to_subtype
  have hm := unipotent_neutral (reductive_of_finite (Subgroup.zpowers x)).1
    (Subgroup.mem_zpowers x) hu
  rwa [neutral_of_finite,Subgroup.mem_bot] at hm

theorem torus (hq : CentralQuotient q) (hU : UnipotentTangent.Unipotent U)
    (c : TorusChart T) (ht : T ≤ preimage q U) : T ≤ preimage q ⊥ := by
  let i := Subgroup.inclusion (ht.trans le)
  let f := (H.subtype.comp q).comp (i.comp c.coord.toMonoidHom)
  have he (r j) : (fun z => (f z).val r j) ∈ functions c.rank := by
    obtain ⟨p,hp⟩ := hq.2.2 r j
    have e (z) : MvPolynomial.eval (matrixCoords (c.coord z).val) p = (f z).val r j :=
      hp (i (c.coord z))
    rw [← funext e]
    exact eval_mem p _ (entries c)
  have htors (z) (hz : IsOfFinOrder z) : f z = 1 := by
    apply torsion_unipotent (f.isOfFinOrder hz)
    exact hU (f z) ((mem (i (c.coord z))).mp (ht (c.coord z).property))
  have eq (z) : f z = 1 := by
    apply Units.ext
    ext r j
    have h : (fun _ : Points c.rank => (1 : ComplexGL m).val r j) ∈ functions c.rank := by
      have h0 : (fun _ : Points c.rank => (1 : ComplexGL m).val r j) =
          (1 : ComplexGL m).val r j • torusCharacter 0 := by ext; simp [torusCharacter]
      rw [h0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    exact sub_eq_zero.mp (RegularTorsion.torsion (Submodule.sub_mem _ (he r j) h)
      (fun w hw => by simp [htors w hw]) z)
  intro t h
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,h⟩
  have hm : (i (c.coord z)).val ∈ preimage q ⊥ :=
    (mem _).mpr (Subgroup.mem_bot.mpr (eq z))
  rw [hz] at hm
  exact hm

theorem central (hq : CentralQuotient q) {x} (hx : x ∈ preimage q ⊥) (y) (hy : y ∈ G) :
    x*y = y*x := by
  obtain ⟨x,hx,rfl⟩ := hx
  have h : x ∈ q.ker := MonoidHom.mem_ker.mpr (Subtype.ext (Subgroup.mem_bot.mp hx))
  exact congrArg (fun z : G => z.val) (Subgroup.mem_center_iff.mp (hq.2.1 h) ⟨y,hy⟩).symm

theorem reductive (hr : Reductive G) (hb : Algebraic H) (hq : CentralQuotient q) :
    Reductive H := by
  refine ⟨hb,?_⟩
  intro U hU ha hc hn hu
  let P := preimage q U
  have hp : Algebraic P := algebraic hr.1 hq ha
  have pn (g) (hg : g ∈ G) : ∀ x ∈ P, g*x*g⁻¹ ∈ P := by
    rintro _ ⟨x,hx,rfl⟩
    let a : G := ⟨g,hg⟩
    apply (mem (a*x*a⁻¹)).mpr
    rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
    exact hn _ (q a).property _ hx
  let D := P ⊓ kernel G
  have hd : Algebraic D := by
    intro x hx
    exact ⟨hp x (fun p h => hx p (fun y hy => h y hy.1)),
      ProjectionDeterminants.algebraic hr.1 x (fun p h => hx p (fun y hy => h y hy.2))⟩
  have he : neutral D = ⊥ := by
    refine hr.2 _ (fun _ h => (neutral_le_self D h).2.1) hd.neutral (neutral_idem D)
      (fun g hg _ h => LoweringMatrices.normal_neutral
        (fun x (hx : x ∈ D) => ⟨pn g hg x hx.1,normal g hg x hx.2⟩) h) ?_
    apply unipotent_of_no_tori hd.neutral (neutral_idem D)
    intro T ht c
    have hl := ht.trans (neutral_le_self D)
    exact no_torus c (hl.trans inf_le_right) (fun _ h =>
      central hq (torus hq hu c (hl.trans inf_le_left) h))
  have hk := algebraic hr.1 hq (reductive_of_finite (⊥ : Subgroup (ComplexGL m))).1
  have hi : neutral P ≤ preimage q ⊥ := by
    apply ProjectionDeterminants.dense hp.neutral (neutral_idem P) (FiniteComponentLift.closed hk)
    intro g hg h
    obtain ⟨T,ht,⟨c⟩,t,hT,u,hP,hun,_,rfl⟩ := CyclicCoordinates.decompose hp.neutral hg h
    have h' := neutral_le_self P hP
    have hm := unipotent_neutral hd ⟨h',mem_of_unipotent (le h') hun⟩ hun
    rw [he,Subgroup.mem_bot] at hm
    rw [hm,mul_one]
    exact torus hq hu c (ht.trans (neutral_le_self P)) hT
  apply bot_unique
  intro u h
  have ht : u ∈ neutral U := hc.symm ▸ h
  obtain ⟨x,hx,rfl⟩ := ht
  rw [← image hp ha (quotient hq hU)] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact (mem (Subgroup.inclusion le y)).mp (hi ⟨y,hy,rfl⟩)

end Langlands.Stabilization.StandardModel.QuotientComponents
