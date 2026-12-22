import Langlands.Stabilization.TwistedElliptic.GeometricCharacter
import Langlands.GroupScheme.Reductive.Pinning
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Norms of roots and the two endoscopic coroot systems -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.LocalDuality

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace GeometricRoot

variable {S U : CommGroupScheme (Spec (CommRingCat.of F))}

abbrev geometric (S : CommGroupScheme (Spec (CommRingCat.of F))) :=
  (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj S

abbrev Ch (S : CommGroupScheme (Spec (CommRingCat.of F))) := characterLattice (geometric S)

/-- The base-changed map of commutative group schemes. -/
abbrev geomTorusMap (f : S.toGrp ⟶ U.toGrp) : geometric S ⟶ geometric U :=
  (CommGroupScheme.baseChange (toAlgebraicClosure F)).map (Additive.ofMul f)

abbrev Pairs (S : CommGroupScheme (Spec (CommRingCat.of F))) := Set (Ch S × Adelic.X S)

/-- Read both members of each pair from an actual absolute root datum. -/
def pairs {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (i : S.toGrp ⟶ G) : Pairs S :=
  letI := hG.isAffineHom
  letI : IsAffineHom (overClosure G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (toAlgebraicClosure F))
    infer_instance
  {p | ∃ (J : Type u) (_ : Finite J) (P : RootDatum J (Ch S) (Adelic.X S)),
    IsRootDatumOf (T := geometric S) ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) P ∧
    ∃ a, (P.root a, P.coroot a) = p}

/-- A finite reduced datum on the full geometric character and cocharacter
lattices, with exactly the given pairs. -/
def Reduced (R : Pairs S) : Prop :=
  ∃ (J : Type u) (_ : Finite J) (P : RootDatum J (Ch S) (Adelic.X S)),
    P.IsReduced ∧ P.toLinearMap = latticePairing (geometric S) ∧
    Set.range (fun a => (P.root a, P.coroot a)) = R

/-- Galois stability on both lattices at once. -/
def Stable (R : Pairs S) : Prop :=
  ∀ σ : Gal F, ∀ p ∈ R,
    (characterLattice.galoisRepresentation F (AlgebraicClosure F) S σ p.1,
      Adelic.latticeAction S σ p.2) ∈ R

end GeometricRoot

namespace EndoscopicTorus

open GeometricRoot

variable (T : EndoscopicTorus L)

/-- An absolute root with its coroot lifted to the simply connected cover. -/
structure Root where
  α : Ch T.R.T
  dual : Adelic.X T.R.Tsc
  actual : (α, dual ≫ geomTorusMap T.R.r) ∈ pairs L.quasiSplit.isConnectedReductive T.R.t

namespace Root

variable {T} (a : T.Root)

/-- Restrict to the fixed torus in the simply connected cover. -/
def restricted : Ch T.Usc := geomTorusMap T.j ≫ geomTorusMap T.R.r ≫ a.α

/-- Types 2 and 3 of Labesse II.2. -/
def Short : Prop := ∃ b : T.Root, a.restricted + a.restricted = b.restricted

def Long : Prop := ∃ b : T.Root, b.restricted + b.restricted = a.restricted

open Classical in
def sign : ℂˣ := if a.Long then -1 else 1

open Classical in
def scale : ℕ := if a.Short then 2 else 1

/-- Orbit size of the root, without any finite-order condition on the action on the centre. -/
def period : ℕ := Function.minimalPeriod (fun x : Ch T.R.T => geomTorusMap T.twistT.inv ≫ x) a.α

def rootSum : Ch T.R.T :=
  ∑ i ∈ Finset.range a.period, (fun x : Ch T.R.T => geomTorusMap T.twistT.inv ≫ x)^[i] a.α

def corootSum : Adelic.X T.R.Tsc :=
  ∑ i ∈ Finset.range a.period, (fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[i] a.dual

def projected : Adelic.X T.coinv := a.dual ≫ geomTorusMap T.R.r ≫ geomTorusMap T.norm

/-- Factor both orbit sums through their respective tori. -/
def Norms (p : Ch T.coinv × Adelic.X T.Usc) : Prop :=
  geomTorusMap T.norm ≫ p.1 = a.rootSum ∧ p.2 ≫ geomTorusMap T.j = a.corootSum

end Root

/-- A root with the two descended orbit sums. -/
structure OrbitRoot extends Root T where
  normRoot : Ch T.coinv
  normCoroot : Adelic.X T.Usc
  norms : toRoot.Norms (normRoot, normCoroot)

abbrev DualPoint := fixedDual (Adelic.latticeAction T.Usc)

namespace OrbitRoot

variable {T} (a : T.OrbitRoot)

def value (κ : T.DualPoint) := κ.val (ofAdd a.normCoroot)

def endoPair : Ch T.coinv × Adelic.X T.coinv :=
  (a.toRoot.scale • a.normRoot, a.toRoot.projected)

def prePair : Ch T.Usc × Adelic.X T.Usc :=
  (a.toRoot.restricted, a.toRoot.scale • a.normCoroot)

def preSelects (κ : T.DualPoint) : Prop :=
  (¬ a.toRoot.Short ∧ a.value κ = 1) ∨ (a.toRoot.Short ∧ a.value κ = -1)

end OrbitRoot

variable (κ : T.DualPoint)

/-- The endoscopic roots paired with the projected coroots. -/
def endoPairs : Pairs T.coinv :=
  {p | ∃ a : T.OrbitRoot, a.value κ = a.toRoot.sign ∧ a.endoPair = p}

/-- The restricted roots of the pre-endoscopic system, pulled back to `Usc`. -/
def prePairs : Pairs T.Usc :=
  {p | ∃ a : T.OrbitRoot, a.preSelects κ ∧ a.prePair = p}

/-- Labesse's description of the generators of the pre-endoscopic coroot lattice. -/
def preCoroots : Set (Adelic.X T.Usc) :=
  {x | ∃ a : T.OrbitRoot, (a.value κ = 1 ∧ a.normCoroot = x) ∨
    (a.value κ = -1 ∧ (a.toRoot.Short ∨ a.toRoot.Long) ∧ a.normCoroot + a.normCoroot = x)}

def preLattice : Submodule ℤ (Adelic.X T.Usc) := Submodule.span ℤ (T.preCoroots κ)

/-- Every generator is killed, including the doubled generators. -/
theorem preCoroot_value {x : Adelic.X T.Usc} (hx : x ∈ T.preCoroots κ) : κ.val (ofAdd x) = 1 := by
  obtain ⟨a, ha⟩ := hx
  rcases ha with ⟨h,rfl⟩ | ⟨h,_,rfl⟩
  · exact h
  · change κ.val (ofAdd a.normCoroot * ofAdd a.normCoroot) = 1
    change κ.val (ofAdd a.normCoroot) = -1 at h
    rw [map_mul, h, neg_mul_neg, one_mul]

theorem preLattice_value {x : Adelic.X T.Usc} (hx : x ∈ T.preLattice κ) : κ.val (ofAdd x) = 1 := by
  let f := (MonoidHom.toAdditiveRight κ.val).toIntLinearMap
  have h : T.preLattice κ ≤ LinearMap.ker f :=
    Submodule.span_le.mpr fun _ hy => (LinearMap.mem_ker.mpr
      (congrArg Additive.ofMul (T.preCoroot_value κ hy)))
  exact congrArg Additive.toMul (LinearMap.mem_ker.mp (h hx))

/-- Geometry of the root orbits and the two normalization factors of II.4.1. -/
def OrbitProperties : Prop :=
  (∀ p ∈ pairs L.quasiSplit.isConnectedReductive T.R.t,
    ∃! a : T.Root, (a.α, a.dual ≫ geomTorusMap T.R.r) = p) ∧
  (∀ a : T.Root, 0 < a.period ∧ ¬ (a.Short ∧ a.Long) ∧ ∃! p, a.Norms p) ∧
  ∀ a : T.OrbitRoot,
    latticePairing (geometric T.Usc) a.prePair.1 a.prePair.2 = 2 ∧
    latticePairing (geometric T.coinv) a.endoPair.1 a.endoPair.2 = 2

/-- The reduced systems of II.4.2 and their descent. -/
def SystemProperties : Prop :=
  Reduced (T.endoPairs κ) ∧ Stable (T.endoPairs κ) ∧
  Reduced (T.prePairs κ) ∧ Stable (T.prePairs κ) ∧
  Prod.snd '' T.prePairs κ = T.preCoroots κ

theorem prePair_mem {p : Ch T.Usc × Adelic.X T.Usc} (hp : p ∈ T.prePairs κ) :
    p.2 ∈ T.preCoroots κ := by
  obtain ⟨a,ha,rfl⟩ := hp
  refine ⟨a, ?_⟩
  rcases ha with ⟨hn,hv⟩ | ⟨hs,hv⟩
  · exact .inl ⟨hv, by simp [OrbitRoot.prePair, Root.scale, hn]⟩
  · exact .inr ⟨hv, .inl hs, by simp [OrbitRoot.prePair, Root.scale, hs, two_smul]⟩

theorem prePair_value {p : Ch T.Usc × Adelic.X T.Usc}
    (hp : p ∈ T.prePairs κ) : κ.val (ofAdd p.2) = 1 :=
  T.preCoroot_value κ (T.prePair_mem κ hp)

private theorem span_stable {A B : Type u} [AddCommGroup B] (S : Set (A × B)) (C : Set B)
    (f : A → A) (g : B →ₗ[ℤ] B) (he : Prod.snd '' S = C)
    (hs : ∀ p ∈ S, (f p.1, g p.2) ∈ S) {x : B} (hx : x ∈ Submodule.span ℤ C) :
    g x ∈ Submodule.span ℤ C := by
  suffices hle : Submodule.span ℤ C ≤ (Submodule.span ℤ C).comap g from hle hx
  apply Submodule.span_le.mpr
  rw [← he]
  rintro _ ⟨p,hp,rfl⟩
  exact Submodule.subset_span ⟨_, hs p hp, rfl⟩

theorem preLattice_stable (h : T.SystemProperties κ) (σ : Gal F) {x : Adelic.X T.Usc}
    (hx : x ∈ T.preLattice κ) : Adelic.latticeAction T.Usc σ x ∈ T.preLattice κ :=
  span_stable (T.prePairs κ) (T.preCoroots κ)
    (characterLattice.galoisRepresentation F (AlgebraicClosure F) T.Usc σ)
    (Adelic.latticeAction T.Usc σ) h.2.2.2.2 (h.2.2.2.1 σ) hx

end EndoscopicTorus

/-- Labesse II.4.1–2 for the admissible torus of a twisted space. -/
def EndoscopicRootsStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F} (T : EndoscopicTorus L),
    T.OrbitProperties ∧ ∀ κ : T.DualPoint, T.SystemProperties κ

end Langlands.Stabilization.TwistedElliptic
