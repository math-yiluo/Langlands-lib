import Langlands.Stabilization.Spectral.Theorem.Ordinary
import Langlands.Stabilization.Conventions.TrivialTwistSpectralProof
import Langlands.Stabilization.Coefficient.ComparisonProof
import Langlands.Endoscopy.Data.StandardOutKernelProof

/-! # Proof of the ordinary specialization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula TraceFormula.TwistedDiscrete
  Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data Coefficient

universe v w v' w' u

private theorem trace_ordinary {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
    (π : AdelicOmegaRep.{0,v} D) (hπ : π.twist = ContinuousLinearEquiv.refl ℂ _) (f : D.Test) :
    π.character f = ordinaryCharacter π f := by
  let L := (π.integrated f).toLinearMap
  have hfin : IsNoetherian ℂ L.range := (π.integrals f).choose_spec.1
  let g : L.range →ₗ[ℂ] π.core := Submodule.inclusion
    (show L.range ≤ π.core from le_iSup (fun k : D.Test => (π.integrated k).toLinearMap.range) f)
  have ht : (π.twistedOperator f).val = g.comp (L.rangeRestrict.comp π.core.subtype) := by
    change (π.intoCore f).comp (π.twist.toLinearEquiv.toLinearMap.comp π.core.subtype) = _
    rw [hπ]
    rfl
  unfold AdelicOmegaRep.character ordinaryCharacter
  rw [FiniteRankEnd.trace_eq_of_factorization _ _ _ ht,
    FiniteRankEnd.trace_eq_of_factorization _ L.rangeRestrict L.range.subtype rfl]
  rfl

open Multiplicative Representation

private theorem free_ext {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    {a b : X} (h : ∀ χ : Multiplicative X →* ℂˣ, χ (ofAdd a) = χ (ofAdd b)) : a = b := by
  let B := Module.Free.chooseBasis ℤ X
  apply B.repr.injective
  ext i
  let l := B.coord i
  let χ : Multiplicative X →* ℂˣ :=
    { toFun := fun x => Units.mk0 (Real.exp (l x.toAdd) : ℂ) (by simp)
      map_one' := by apply Units.ext; simp
      map_mul' := by intro x y; apply Units.ext; simp [Real.exp_add] }
  have he : (Real.exp (l a) : ℂ) = (Real.exp (l b) : ℂ) := congrArg Units.val (h χ)
  have hl := Real.exp_injective (Complex.ofReal_injective he)
  change l a = l b
  exact_mod_cast hl

private theorem lattice_identity {W : Type} [Group W] [TopologicalSpace W]
    {F : Type} [Field F] [NumberField F]
    {L : MatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L.untwisted a}
    (C : GlobalData F D) : C.θ = 1 := by
  have hs : Function.Surjective C.G.splitMap :=
    (Submodule.torsion ℤ (Coinvariants C.G.ρ)).mkQ_surjective.comp (Coinvariants.mk_surjective C.G.ρ)
  have hfree (X : Type) [AddCommGroup X] [Module.Finite ℤ X] :
      Module.Free ℤ (X ⧸ Submodule.torsion ℤ X) := inferInstance
  have : Module.Free ℤ C.G.splitLattice :=
    @hfree (Coinvariants C.G.ρ) _ (Coinvariants.instFinite C.G.ρ)
  apply LinearEquiv.ext
  intro x
  obtain ⟨m, rfl⟩ := hs x
  rw [C.descends]
  apply free_ext
  intro χ
  let z := C.G.eval.symm (χ.comp C.G.splitMap.toAddMonoidHom.toMultiplicative)
  obtain ⟨y, hy, he⟩ := C.twist z
  have e : y = z := by
    apply Subtype.ext
    change y.val = 1 * z.val * (1 : ComplexGL L.untwisted.n)⁻¹ at hy
    simpa using hy
  have hm := he m
  rw [e, show C.G.eval z = _ from C.G.eval.apply_symm_apply _] at hm
  exact hm.symm

/-- The connected centralizer argument for the untwisted group does not use
global triviality of the representative cocycle. -/
private theorem centre_le {W : Type} [Group W] [TopologicalSpace W]
    {L : MatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L.untwisted a)
    (hr : L.IsReductiveModel) : center L ≤ D.dual := by
  intro g hg
  let s : ComplexGL L.n := D.s
  have hs : s ∈ L.dual := by
    have h : s * (1 : ComplexGL L.n)⁻¹ ∈ L.dual := D.s_mem
    simpa using h
  obtain ⟨Q, mu, t, ht, hmu, htQ, he⟩ :=
    StandardOutKernel.exists_elliptic_replacement hr.1 hs D.semisimple
  obtain ⟨H, hH, hle, htH⟩ :=
    StandardOutKernel.exists_compact_subgroup_of_elliptic hr.1 Q mu hmu ht htQ
  have hset : {x | x ∈ L.dual ∧ t * x = x * t} =
      {x | x ∈ L.dual ∧ s * x = x * s} := by
    ext x
    exact and_congr_right fun _ => (he x).symm
  have hmem : g ∈ D.dual ↔ g ∈ connectedComponentIn {x | x ∈ L.dual ∧ t * x = x * t} 1 := by
    rw [hset]
    exact D.mem_dual_iff
  apply hmem.mpr
  apply hr.mem_connectedCentralizer_of_compact H hH hle htH hg.1
  intro x hx
  have hxL : x ∈ L.dual := (connectedComponentIn_subset _ _ hx).1
  exact (Subgroup.mem_centralizer_iff.mp hg.2 x hxL).symm

private theorem weight_ordinary
    {W : Type} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (C : GlobalData F D) (hL : ∃ R : MatrixLGroup W, L = R.untwisted)
    (hr : L.toMatrixLGroup.IsReductiveModel) (hc : HasDiagonalCartan D.dual) :
    mwCoefficient C = arthurCoefficient C ∧ mwCoefficient C = kottwitzCoefficient C := by
  obtain ⟨R, rfl⟩ := hL
  have hcen := centre_le D hr
  have ho : D.outKernel ≤ D.dual := by
    rw [outKernel_eq _ _ D hr]
    exact sup_le le_rfl (inf_le_left.trans hcen)
  have hq : centralDefect D = 1 := Subgroup.relIndex_eq_one.mpr (ho.trans le_sup_left)
  have hcentral : componentOrder (centralQuotient D) = 1 := by
    rw [(automorphismIndices C hr hc).2.2.2.1]
    exact Subgroup.relIndex_eq_one.mpr (ho.trans le_sup_left)
  obtain ⟨e, he⟩ := (fixedCoordinates C).1
  have hfix : fixedG R.untwisted ≤ center R := by
    intro z hz
    have eq : (C.G.eval.symm (e ⟨z, hz⟩).val).val = z := he ⟨z, hz⟩
    exact Set.mem_of_eq_of_mem eq.symm (C.G.eval.symm (e ⟨z, hz⟩).val).property
  have hover : overlap D = kappaG R.untwisted := by
    have hn : neutral (fixedG R.untwisted) ≤ center R := by
      rintro z ⟨x, _, rfl⟩
      exact hfix x.property
    have hh : neutral (fixedG R.untwisted) ≤ centreH D := by
      intro x hx
      refine ⟨hcen (hn hx), Subgroup.mem_centralizer_iff.mpr fun z hz => ?_⟩
      exact Subgroup.mem_centralizer_iff.mp (hn hx).2 z (D.dual_le hz)
    rw [overlap, inf_eq_left.mpr hh, kappaG]
    apply (inf_eq_left.mpr _).symm
    intro z _
    change z ∈ Subgroup.centralizer ({1} : Set (ComplexGL R.untwisted.n))
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    exact (one_mul z).trans (mul_one z).symm
  have hsur := ((arthurDeterminant C).2.2.2.2.2.2 (.inl (lattice_identity C))).1
  obtain ⟨_, _, _, _, _, _, _, hks, hiff, _⟩ := mwArthurCoefficient C hr hc
  have hm := hiff.mpr ⟨hsur, hq⟩
  have hk : (componentOrder (kappaG R.untwisted) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fixedCoordinates C).2.2.2.2.2.2.2.2.ne'
  refine ⟨hm, hm.trans ?_⟩
  apply mul_left_cancel₀ hk
  have horder := congrArg (fun U : Subgroup (ComplexGL R.untwisted.n) => componentOrder U) hover
  rw [← hks, hq, ksCoefficient, ksAmbient, hcentral, horder, kottwitzCoefficient]
  push_cast
  ring

theorem ordinary : OrdinaryStatement.{v,w,v',w',u} := by
  intro F _ _ G _ _ _ D K ram I S E hθ hω hπ hL _ hr hc
  have ht := fun i => trace_ordinary (S.rep i) (hπ i)
  have hw (j : E.J) : E.weight j = (arthurCoefficient (E.globalData j) : ℂ) ∧
      E.weight j = (kottwitzCoefficient (E.globalData j) : ℂ) := by
    obtain ⟨h₁, h₂⟩ := weight_ordinary (E.globalData j) hL hr (hc j)
    exact ⟨congrArg Rat.cast h₁, congrArg Rat.cast h₂⟩
  refine ⟨ht, hw, ?_, ?_⟩
  · intro d
    have hs : S.trace d = ordinaryTrace S d := by
      funext f
      unfold AdelicSpectrum.trace AdelicSpectrum.traceAt ordinaryTrace
      exact tsum_congr fun ν => tsum_congr fun i => congrArg (_ * ·) (ht i f)
    have he : E.distribution = ordinaryDistribution E := by
      funext f
      exact tsum_congr fun j => congrArg (· * _) (hw j).2
    rw [hs, he]
  · intro P hU
    have hθ' : P.B.θ = MulEquiv.refl _ := by
      ext x : 1
      rw [P.theta x, hθ, AdelicGroupAutomorphism.adelicAut_one_apply]
      rfl
    have hB := Conventions.trivialTwistSpectral.{0,0,0} P.induction.hG P.B
      hθ' (P.omega.trans hω) P.origin hU
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1⟩

end Langlands.Stabilization.Spectral.Theorem
