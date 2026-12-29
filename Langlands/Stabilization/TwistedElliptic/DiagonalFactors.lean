import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.CriterionProduct
import Langlands.Stabilization.TwistedElliptic.AlignedFactorization

/-! # Diagonal factorizations at the translated rational base point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic Global Centralizer RationalGeometric GaloisH1
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {w : Geom L.group} {y : WidePoints P.H}

namespace Enlargement.Factorization

/-- All geometric adelic factors come from points over the algebraic closure. -/
structure Diagonal (O : P.Factorization D y) : Prop where
  X : O.X ∈ (diagonal R.CG).range
  t : O.t ∈ (diagonal P.T.toGrp).range
  k : ∀ σ, O.k σ ∈ (diagonal R.CI).range
  s : ∀ σ, O.s σ ∈ (diagonal P.S.toGrp).range

/-- A constant transporter admits a factorization with diagonal factors. -/
theorem exists_diagonal {δ : AdelicGroupPoints F G} (hx : P.IsTransporter D δ (P.constantPoint w)) :
    ∃ O : P.Factorization D (P.constantPoint w), O.Diagonal := by
  classical
  obtain ⟨-, b, c, hb, -, hbJ, h⟩ := hx
  let r := fun σ => (b σ)⁻¹ * D.translatedCochain w σ
  have hr (σ) : r σ ∈ L.I q := by
    apply P.mem_I_of_widePoint (y := c σ)
    dsimp only [r]
    rw [map_mul, map_inv, ← RationalGeometric.discrepancy, h]
    exact (inv_mul_cancel_left _ _).symm
  have hl : IsLocallyConstant r := hb.inv.mul (D.translatedCochain_isLocallyConstant w)
  have key : ∀ g : Geom L.group, ∃ (k : Geom R.CI) (s : Geom P.S.toGrp), g ∈ L.I q →
      P.constantPoint g = wideMap P.stableCover (diagonal R.CI k) *
        wideMap P.stableTorus (diagonal P.S.toGrp s) := by
    intro g
    by_cases hg : g ∈ L.I q
    · obtain ⟨k, s, e⟩ := stable_factor P hg
      exact ⟨k, s, fun _ => e⟩
    · exact ⟨1, 1, fun h => absurd h hg⟩
  choose k s hks using key
  choose U z hz hU using geometricCoverFactorization R
  obtain ⟨X, t, hX⟩ := ambient_factor P w
  let O : P.Factorization D (P.constantPoint w) := {
    U := fun σ => U (D.u σ)
    z := fun σ => z (D.u σ)
    U_cont := D.u_cont.comp U
    z_cont := D.u_cont.comp z
    central := fun σ => hz (D.u σ)
    twist_eq := fun σ => hU (D.u σ)
    X := diagonal R.CG X
    t := diagonal P.T.toGrp t
    point_eq := hX
    b := b
    k := fun σ => diagonal R.CI (k (r σ))
    s := fun σ => diagonal P.S.toGrp (s (r σ))
    b_cont := hb
    k_cont := hl.comp (fun g => diagonal R.CI (k g))
    s_cont := hl.comp (fun g => diagonal P.S.toGrp (s g))
    centerJ := hbJ
    discrepancy_eq := fun σ => by
      rw [RationalGeometric.discrepancy, mul_assoc, ← hks _ (hr σ), ← map_mul]
      simp [r] }
  exact ⟨O, ⟨⟨X, rfl⟩, ⟨t, rfl⟩, fun σ => ⟨k (r σ), rfl⟩, fun σ => ⟨s (r σ), rfl⟩⟩⟩

namespace Diagonal

private theorem mapped (f : G ⟶ H) {x : WidePoints G} (hx : x ∈ (diagonal G).range) :
    wideMap f x ∈ (diagonal H).range := by
  obtain ⟨g, rfl⟩ := hx
  rw [wideMap_diagonal]
  exact ⟨_, rfl⟩

private theorem acted (σ : Gal F) {x : WidePoints G} (hx : x ∈ (diagonal G).range) :
    action G σ x ∈ (diagonal G).range := by
  obtain ⟨g, rfl⟩ := hx
  rw [action_diagonal_smul]
  exact ⟨_, rfl⟩

theorem ambient_inner {x : WidePoints P.H} (hx : x ∈ (diagonal P.H).range) :
    ∃ l : WidePoints R.CG, l ∈ (diagonal R.CG).range ∧
      x * (wideMap P.ambientCover l)⁻¹ ∈ (center P.H).carrier (geomAdelicSpec F) ∧
      ∀ g, (P.toAdelicPair.ambient_action liftedConjugation).act x (Subgroup.mem_top _) g =
        l * g * l⁻¹ := by
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨l, hl⟩ := geometric_lift (π := P.ambientCover) (x := v) (Z := center P.H)
    (P.local_ambient_lift v)
  have h : diagonal P.H v * (wideMap P.ambientCover (diagonal R.CG l))⁻¹ ∈
      (center P.H).carrier (geomAdelicSpec F) := by
    rw [wideMap_diagonal, ← map_inv, ← map_mul]
    exact (center P.H).comp_mem _ hl
  refine ⟨_, ⟨l, rfl⟩, h, fun g => ?_⟩
  apply (P.toAdelicPair.ambient_action liftedConjugation).of_rel
  have he := TransporterConcrete.lifted_neutral P.ambientCover (center P.H) h
    (TransporterConcrete.lifted_inner _ _ (diagonal R.CG l) g)
  rwa [inv_mul_cancel_right] at he

variable {O : P.Factorization D y} (h : O.Diagonal)

include h in
theorem stable_inner (σ : Gal F) : ∃ l : WidePoints R.CI, l ∈ (diagonal R.CI).range ∧
    wideMap P.stableTorus (O.s σ) * (wideMap P.stableCover l)⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) ∧
    ∀ g, O.stableTwist σ g = l * action R.CI σ g * l⁻¹ := by
  obtain ⟨v, hv⟩ := h.s σ
  obtain ⟨l, hl⟩ := geometric_lift (π := P.stableCover) (x := v ≫ P.stableTorus.hom.hom)
    (Z := (SubgroupFunctor.range P.i).centralizer)
    (P.local_stable_lift (TransporterConcrete.stableTorus_mem P v))
  have hh : wideMap P.stableTorus (O.s σ) * (wideMap P.stableCover (diagonal R.CI l))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) := by
    rw [← hv, wideMap_diagonal, wideMap_diagonal, ← map_inv, ← map_mul]
    exact (SubgroupFunctor.range P.i).centralizer.comp_mem _ hl
  refine ⟨_, ⟨l, rfl⟩, hh, fun g => ?_⟩
  apply (P.toAdelicPair.stable_action liftedConjugation).of_rel (P.toAdelicPair.torus_mem (O.s σ))
  have he := TransporterConcrete.lifted_neutral P.stableCover (SubgroupFunctor.range P.i).centralizer hh
    (TransporterConcrete.lifted_inner _ _ (diagonal R.CI l) (action R.CI σ g))
  rwa [inv_mul_cancel_right] at he

include h in
theorem residual_diag (σ : Gal F) : O.residual σ ∈ (diagonal P.H).range := by
  have hd (a : Geom L.group) : P.constantPoint a ∈ (diagonal P.H).range := mapped P.j ⟨a, rfl⟩
  exact mul_mem (mul_mem (hd _) (mapped P.stableTorus (h.s σ))) (inv_mem (hd _))

include h in
theorem quotient : proj R.V (wideMap P.v O.t) = 1 :=
  TransporterConcrete.proj_diagonal_C R _ (mapped P.v h.t)

include h in
theorem stable_defect {d : Gal F × Gal F → WidePoints R.Ssc.toGrp}
    (hd : O.StableEquation d) (σ τ : Gal F) :
    ∃ n : Geom R.Ssc.toGrp, O.k σ * O.stableTwist σ (O.k τ) *
      wideMap R.s (diagonal R.Ssc.toGrp n) = O.k (σ * τ) := by
  obtain ⟨u, hu, he⟩ := hd σ τ
  have eu : O.stableTwist σ (O.k τ) = u :=
    (P.toAdelicPair.stable_action liftedConjugation).of_rel (P.toAdelicPair.torus_mem (O.s σ)) hu
  rw [← eu] at he
  have hm : O.stableTwist σ (O.k τ) ∈ (diagonal R.CI).range := by
    obtain ⟨l, hl, -, e⟩ := h.stable_inner σ
    rw [e]
    exact mul_mem (mul_mem hl (acted σ (h.k τ))) (inv_mem hl)
  have hd' : d (σ, τ) ∈ (diagonal R.Ssc.toGrp).range := by
    apply diagonal_of_map R.maxSsc.2.1
    apply (mul_mem_cancel_left (mul_mem (h.k σ) hm)).mp
    rw [he]
    exact h.k _
  obtain ⟨n, hn⟩ := hd'
  exact ⟨n, by rw [hn, he]⟩

include h in
theorem ambient_defect {b : Gal F → WidePoints R.Tsc.toGrp}
    (hb : O.AmbientEquation b) (σ : Gal F) :
    ∃ n : Geom R.Tsc.toGrp, wideMap R.lift (O.k σ) * O.ambientTwist σ O.X *
      wideMap R.tsc (diagonal R.Tsc.toGrp n) = O.X * O.toralTwist σ := by
  obtain ⟨u, v, hu, hv, he⟩ := hb σ
  have eu : O.toralTwist σ = u :=
    (P.toAdelicPair.ambient_action liftedConjugation).of_rel (Subgroup.mem_top _) hu
  have ev : O.ambientTwist σ O.X = v :=
    (P.toAdelicPair.ambient_action liftedConjugation).of_rel (Subgroup.mem_top _) hv
  have hact {x : WidePoints P.H} (hx : x ∈ (diagonal P.H).range) {a : WidePoints R.CG}
      (ha : a ∈ (diagonal R.CG).range) :
      (P.toAdelicPair.ambient_action liftedConjugation).act x (Subgroup.mem_top _) a ∈
        (diagonal R.CG).range := by
    obtain ⟨l, hl, -, e⟩ := ambient_inner (P := P) hx
    rw [e]
    exact mul_mem (mul_mem hl ha) (inv_mem hl)
  have hm : v ∈ (diagonal R.CG).range := ev ▸ hact (h.residual_diag σ) (acted σ h.X)
  have hn : u ∈ (diagonal R.CG).range := eu ▸ hact (mapped P.t h.t) ⟨O.U σ, rfl⟩
  have hb' : b σ ∈ (diagonal R.Tsc.toGrp).range := by
    apply diagonal_of_map R.maxTsc.2.1
    apply (mul_mem_cancel_left (mul_mem (mapped R.lift (h.k σ)) hm)).mp
    rw [← he]
    exact mul_mem h.X hn
  obtain ⟨n, en⟩ := hb'
  exact ⟨n, by rw [en, eu, ev, he]⟩

end Diagonal
end Enlargement.Factorization

/-- Translating the rational base point by any stable group element preserves
its coset. A diagonal factorization of the translate represents the trivial class. -/
theorem RationalPrenormData.diagonal_factors {hG : IsConnectedReductive G}
    {p : rationalPoints G} (hd : RationalPrenormData hG D q p w) (P : Enlargement M R)
    (k : Geom M.I) : ∃ O : P.Factorization D (P.constantPoint (onPoints M.i k * w)),
      O.Diagonal ∧ O.Represents 1 := by
  have hq : D.IsSpecialPoint q := by
    obtain ⟨A, he, hs, _⟩ := hd.2.1
    exact ⟨A, he, hs⟩
  obtain ⟨hD, hR⟩ := specialSpaceStatement hG D P hq
  obtain ⟨a, ha, -, hc⟩ := (hR p w hd.2.2.1 hd.1 hd.2.1).1
  have hk : P.constantPoint (onPoints M.i k) ∈ (wideMap P.i).range := by
    change diagonal L.group (onPoints M.i k) ∈
      ((SubgroupFunctor.range P.i).comap P.j).carrier (geomAdelicSpec F)
    rw [P.restrict]
    exact ⟨diagonal M.I k, wideMap_diagonal M.i k⟩
  have he : Quotient.mk _ (P.constantPoint (onPoints M.i k * w)) = a.val := by
    rw [← ha, map_mul]
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rwa [mul_inv_cancel_right]
  obtain ⟨ht, -, -⟩ := (hD.2.2 a).2 _ he
  have hx := (ht _).mpr rfl
  obtain ⟨O, ho⟩ := Enlargement.Factorization.exists_diagonal hx
  obtain ⟨u, hu⟩ := (transporterClassStatement D P _ _ hq hx).2
  obtain ⟨-, C, hC⟩ := (hD.2.2 a).2 _ he
  exact ⟨O, ho, ((hu O).1 _).mpr (hc.symm.trans (((hu C).1 _).mp hC))⟩

end Langlands.Stabilization.TwistedElliptic
