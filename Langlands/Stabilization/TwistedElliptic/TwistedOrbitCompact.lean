import Langlands.Stabilization.TwistedElliptic.TwistedOrbitComponent
import Langlands.GroupScheme.Lie.BaseChange

/-! # Passing from a family of valued fields to a single geometric orbit -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.OrbitInertia
open GroupScheme GroupScheme.Lie
universe u

variable {K : Type u} [Field K] {J : Type u} {E : J → Type u} [∀ j, Field (E j)]
  [∀ j, Algebra K (E j)] {U : Type u} [Field U] [Algebra K U]

section
variable {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

private def assemble (g : ∀ j, AffinePoints G (E j)) : AffinePoints G (∀ j, E j) :=
  (pointCoordinates G).symm (AlgHom.pi fun j => pointCoordinates G (g j))

private theorem eval_assemble (g : ∀ j, AffinePoints G (E j)) (j : J) :
    affineMap G (Pi.evalAlgHom K E j) (assemble g) = g j := by
  apply (pointCoordinates G).injective
  rw [pointCoordinates_naturality, assemble, Equiv.apply_symm_apply]
  rfl

private theorem eval_ext {x y : AffinePoints G (∀ j, E j)}
    (h : ∀ j, affineMap G (Pi.evalAlgHom K E j) x = affineMap G (Pi.evalAlgHom K E j) y) :
    x = y := by
  apply (pointCoordinates G).injective
  apply AlgHom.ext
  intro a
  funext j
  have he := congrArg (pointCoordinates G) (h j)
  rw [pointCoordinates_naturality, pointCoordinates_naturality] at he
  exact DFunLike.congr_fun he a

private theorem descendNeutral [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (i : H ⟶ G) [IsClosedImmersion i.hom.hom.left] (π : (∀ j, E j) →ₐ[K] U)
    (x : AffinePoints G (∀ j, E j))
    (hf : ∀ j, affineMap G (Pi.evalAlgHom K E j) x ∈ fullPts i (E j))
    (hn : affineMap G π x ∈ neutralPts i U) :
    ∃ j, affineMap G (Pi.evalAlgHom K E j) x ∈ neutralPts i (E j) := by
  by_contra! ha
  obtain ⟨s, hs⟩ := awayEquations i
  apply (hs _ (neutral_le i hn)).mpr _ hn
  intro a ha'
  have hz : pointCoordinates G x a = 0 := by
    funext j
    have h := (hs _ (hf j)).mp (ha j) a ha'
    rw [pointCoordinates_naturality, AlgHom.comp_apply] at h
    exact h
  rw [pointCoordinates_naturality, AlgHom.comp_apply, hz, map_zero]
end

variable {F : Type u} [Field F] [Algebra F K] [∀ j, Algebra F (E j)]
  [∀ j, IsScalarTower F K (E j)] [Algebra F U] [IsScalarTower F K U]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "G'" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "orig" => affineBaseChangeEquiv F K G

private theorem orig_eval (x : AffinePoints G' (∀ j, E j))
    (a : coordinateAlgebra G) (j : J) :
    pointCoordinates G (orig (∀ j, E j) x) a j =
      pointCoordinates G (orig (E j) (affineMap G' (Pi.evalAlgHom K E j) x)) a := by
  rw [affineBaseChangeEquiv_naturality, pointCoordinates_naturality]
  rfl

private theorem orig_map (π : (∀ j, E j) →ₐ[K] U) (x : AffinePoints G' (∀ j, E j))
    (a : coordinateAlgebra G) :
    pointCoordinates G (orig U (affineMap G' π x)) a =
      π (pointCoordinates G (orig (∀ j, E j) x) a) := by
  rw [affineBaseChangeEquiv_naturality, pointCoordinates_naturality]
  rfl

private theorem map_assembled [IsAffineHom (G').X.hom] (π : (∀ j, E j) →ₐ[K] U)
    (t : ∀ j, E j →ₐ[F] E j) (T : U →ₐ[K] U)
    (ht : ∀ x, T (π x) = π (fun j => t j (x j)))
    (g y : ∀ j, AffinePoints G' (E j))
    (hy : ∀ j, orig (E j) (y j) = affineMap G (t j) (orig (E j) (g j))) :
    affineMap G' π (assemble y) = affineMap G' T (affineMap G' π (assemble g)) := by
  apply (orig U).injective
  apply (pointCoordinates G).injective
  apply AlgHom.ext
  intro a
  rw [orig_map, affineBaseChangeEquiv_naturality, pointCoordinates_naturality, AlgHom.comp_apply,
    orig_map]
  change _ = T (π _)
  rw [ht]
  apply congrArg π
  funext j
  rw [orig_eval, eval_assemble, hy, pointCoordinates_naturality, AlgHom.comp_apply,
    orig_eval, eval_assemble]

private theorem integralPoint (V : ValuationSubring U) [Algebra K V] [IsScalarTower K V U]
    (p : AffinePoints G' U) (h : ∀ a, pointCoordinates G (orig U p) a ∈ V) :
    ∃ b : AffinePoints G' V, affineMap G' (IsScalarTower.toAlgHom K V U) b = p := by
  let : Algebra F V := ((algebraMap K V).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom K V U
  let f := pointCoordinates G (orig U p)
  let b : coordinateAlgebra G →ₐ[F] V :=
    { f.toRingHom.codRestrict V h with commutes' := fun k => Subtype.ext (show
        f (algebraMap F (coordinateAlgebra G) k) = (j.restrictScalars F) (algebraMap F V k) by
          rw [f.commutes, AlgHom.commutes]) }
  refine ⟨(orig V).symm ((pointCoordinates G).symm b), ?_⟩
  apply (orig U).injective
  rw [affineBaseChangeEquiv_naturality, MulEquiv.apply_symm_apply]
  apply (pointCoordinates G).injective
  rw [pointCoordinates_naturality, Equiv.apply_symm_apply]
  rfl

variable [IsAlgClosed K] [∀ j, IsAlgClosed (E j)]
  {H : GroupScheme (Spec (CommRingCat.of K))} [Smooth H.X.hom] [IsAffineHom H.X.hom]

/-- In any such family the inertial differences cannot all avoid the identity component. -/
theorem existsNeutral
    [hA : IsAffineHom (G').X.hom] [hft : LocallyOfFiniteType (G').X.hom]
    [hd : IsDomain (coordinateAlgebra G')]
    (i : H ⟶ G') [IsClosedImmersion i.hom.hom.left]
    (θ : G' ≅ G') (q : AffinePoints G' K) (hcl : ClosedClass θ q)
    (hi : ∀ {L : Type u} [Field L] [Algebra K L] (d : AffinePoints G' L),
      orb θ q d = affineMap G' (Algebra.ofId K L) q → d ∈ fullPts i L)
    (l : Ultrafilter J) (V : ∀ j, ValuationSubring (E j)) (t : ∀ j, E j →ₐ[F] E j)
    (ht : ∀ j, Inertial (V j) (t j).toRingHom)
    (hk : ∀ k : K, ∀ᶠ j in l, algebraMap K (E j) k ∈ V j)
    (hfix : ∀ k : K, ∀ᶠ j in l, t j (algebraMap K (E j) k) = algebraMap K (E j) k)
    (g y : ∀ j, AffinePoints G' (E j))
    (hy : ∀ j, orig (E j) (y j) = affineMap G (t j) (orig (E j) (g j)))
    (hp : ∀ a, ∀ᶠ j in l, pointCoordinates G (orig (E j) (orb θ q (g j))) a ∈ V j)
    (hc : ∀ j, orb θ q (g j * (y j)⁻¹) = affineMap G' (Algebra.ofId K (E j)) q) :
    ∃ j, g j * (y j)⁻¹ ∈ neutralPts i (E j) := by
  obtain ⟨L, hL, hL', p, W, T, hz, hw, hT, hin⟩ := valuedFields l V _ ht
  let : Algebra K L := (p.comp (algebraMap K (∀ j, E j))).toAlgebra
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let π : (∀ j, E j) →ₐ[K] L := { p with commutes' := fun _ => rfl }
  let : Algebra K W := ((algebraMap K L).codRestrict W
    (fun k => (hw (algebraMap K (∀ j, E j) k)).mpr (hk k))).toAlgebra
  have : IsScalarTower K W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hTK (k : K) : T (algebraMap K L k) = algebraMap K L k := by
    change T (p (algebraMap K (∀ j, E j) k)) = p (algebraMap K (∀ j, E j) k)
    rw [hT, ← sub_eq_zero, ← map_sub, hz]
    filter_upwards [hfix k] with j hj
    exact sub_eq_zero.mpr hj
  let τ : L →ₐ[K] L := { T with commutes' := hTK }
  let x := assemble g
  let c := x * (assemble y)⁻¹
  have he (j : J) : affineMap G' (Pi.evalAlgHom K E j) c = g j * (y j)⁻¹ := by
    dsimp only [c, x]
    rw [map_mul, map_inv, eval_assemble, eval_assemble]
  have hq : orb θ q c = affineMap G' (Algebra.ofId K (∀ j, E j)) q := by
    apply eval_ext
    intro j
    rw [map_orb, he, hc, ← affineMap_comp]
    rfl
  have hπ : orb θ q (affineMap G' π c) = affineMap G' (Algebra.ofId K L) q := by
    rw [← map_orb, hq, ← affineMap_comp,
      show π.comp (Algebra.ofId K (∀ j, E j)) = Algebra.ofId K L from AlgHom.ext π.commutes]
  have hp' : ∀ a, pointCoordinates G (orig L (orb θ q (affineMap G' π x))) a ∈ W := by
    intro a
    rw [← map_orb, orig_map]
    apply (hw _).mpr
    filter_upwards [hp a] with j hj
    rw [orig_eval, map_orb, show affineMap G' (Pi.evalAlgHom K E j) x = g j from eval_assemble g j]
    exact hj
  obtain ⟨b, hb⟩ := integralPoint W _ hp'
  have hn : affineMap G' π c ∈ neutralPts i L := by
    have hfull := hi _ hπ
    dsimp only [c] at hfull ⊢
    rw [map_mul, map_inv, map_assembled π t τ hT g y hy] at hfull ⊢
    exact inertiaNeutral (G := G') i W θ q hcl (fun d => hi d) τ hin b _ hb hfull
  obtain ⟨j, hj⟩ := descendNeutral i π c (fun j => by rw [he]; exact hi _ (hc j)) hn
  exact ⟨j, he j ▸ hj⟩


/-- A finite set of coefficients required to be integral and fixed, and a
finite set of regular functions required to be integral on the orbit point. -/
theorem finiteTests
    [IsAffineHom (G').X.hom] [LocallyOfFiniteType (G').X.hom] [IsDomain (coordinateAlgebra G')]
    (i : H ⟶ G') [IsClosedImmersion i.hom.hom.left]
    (θ : G' ≅ G') (q : AffinePoints G' K) (hcl : ClosedClass θ q)
    (hi : ∀ {L : Type u} [Field L] [Algebra K L] (d : AffinePoints G' L),
      orb θ q d = affineMap G' (Algebra.ofId K L) q → d ∈ fullPts i L) :
    ∃ D : Finset K, ∃ S : Finset (coordinateAlgebra G),
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
        (V : ValuationSubring L) (t : L →ₐ[F] L), Inertial V t.toRingHom →
        (∀ k ∈ D, algebraMap K L k ∈ V) → (∀ k ∈ D, t (algebraMap K L k) = algebraMap K L k) →
        ∀ (g y : AffinePoints G' L), orig L y = affineMap G t (orig L g) →
        (∀ a ∈ S, pointCoordinates G (orig L (orb θ q g)) a ∈ V) →
        orb θ q (g * y⁻¹) = affineMap G' (Algebra.ofId K L) q → g * y⁻¹ ∈ neutralPts i L := by
  classical
  by_contra! h
  let I := Finset K × Finset (coordinateAlgebra G)
  choose L hL hLc a b hT V t ht hk hfix g y hy hp hc hn using fun j : I => h j.1 j.2
  let l := Ultrafilter.of (atTop : Filter I)
  have hD (k : K) : ∀ᶠ (j : I) in l, k ∈ j.1 := by
    apply (eventually_ge_atTop (α := I) ({k}, ∅)).filter_mono (Ultrafilter.of_le _) |>.mono
    exact fun j hj => hj.1 (Finset.mem_singleton_self k)
  have hS (s : coordinateAlgebra G) : ∀ᶠ (j : I) in l, s ∈ j.2 := by
    apply (eventually_ge_atTop (α := I) (∅, {s})).filter_mono (Ultrafilter.of_le _) |>.mono
    exact fun j hj => hj.2 (Finset.mem_singleton_self s)
  let : ∀ j, Field (L j) := hL
  let : ∀ j, IsAlgClosed (L j) := hLc
  let : ∀ j, Algebra F (L j) := a
  let : ∀ j, Algebra K (L j) := b
  let : ∀ j, IsScalarTower F K (L j) := hT
  obtain ⟨j, hj⟩ := existsNeutral (F := F) (K := K) (G := G) (E := L) i θ q hcl hi l V t ht
    (fun k => (hD k).mono fun j hj => hk j k hj)
    (fun k => (hD k).mono fun j hj => hfix j k hj) g y hy
    (fun s => (hS s).mono fun j hj => hp j s hj) hc
  exact hn j hj

end Langlands.Stabilization.TwistedElliptic.OrbitInertia
