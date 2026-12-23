import Mathlib

/-!
# Noncommutative condensed sets

Source: https://mathoverflow.net/questions/443059
Credit: @thomaskuijv

Ignoring set-theoretic issues, condensed sets are sheaves on the category CHaus of compact
Hausdorff spaces. Gelfand duality, S ↦ C(S, ℂ), is an equivalence between CHausᵒᵖ and the
category C*comm₁ of commutative unital C*-algebras, so a condensed set can be regarded as a
product-preserving functor X from C*comm₁ to sets that satisfies the gluing axiom. Question 1 of
the post asks whether the gluing axiom translates to the following condition: given a
monomorphism A → B of C*comm₁, with i₀, i₁ the two canonical maps B → B ⊗_A B, there is a
bijection between X(A) and {f ∈ X(B) | X(i₀)(f) = X(i₁)(f)}.

We state that the answer is yes. For every functor X from commutative unital C*-algebras to
types, the presheaf S ↦ X(C(S, ℂ)) on compact Hausdorff spaces is a condensed set if and only if
X preserves finite products and, for every monomorphism f : A → B and every pushout of f along
itself with legs i₀, i₁ : B → P, the map X(f) is injective and its image is exactly the set of
those b in X(B) with X(i₀) b = X(i₁) b.

Only Question 1 is formalized. Question 0 of the post (whether condensed sets may be called
cosheaves on C*comm₁) is a question of terminology, and Question 2, the main question (whether
the informal notion of a noncommutative condensed set, a product-preserving functor on all unital
C*-algebras satisfying the gluing axiom, is related to known notions of noncommutative geometry,
and what properties a notion of noncommutative space should have), is open-ended. Neither is a
precise mathematical statement.

Conventions:
* `CommCStarAlg` is the category C*comm₁ of commutative unital C*-algebras. Its objects are types
  in the lowest universe (set-theoretic size issues are ignored, as in the post) carrying a
  `CommCStarAlgebra` structure: a complex, commutative, unital, complete normed star-algebra
  satisfying the C*-identity. Its morphisms are the unital star-algebra homomorphisms over ℂ
  (these are automatically continuous). The zero algebra C(∅, ℂ) is an object; it corresponds to
  the empty space under Gelfand duality.
* `gelfand` is the Gelfand functor CHausᵒᵖ ⥤ C*comm₁ sending S to C(S, ℂ), a continuous map
  acting by precomposition. The functor X on commutative unital C*-algebras is viewed as a
  presheaf on compact Hausdorff spaces by composing with `gelfand`.
* A condensed set is a sheaf for the coherent Grothendieck topology on `CompHaus`; this is
  Mathlib's definition (`Condensed A` is `Sheaf (coherentTopology CompHaus) A`). The values of
  X are taken in an arbitrary universe of types.
* Product-preserving means preserving finite products (`PreservesFiniteProducts`); under Gelfand
  duality these correspond to finite disjoint unions of compact Hausdorff spaces.
* A monomorphism is a categorical monomorphism (`Mono`) in `CommCStarAlg`.
* B ⊗_A B, with its two canonical maps i₀ and i₁, is read as a pushout of f along itself in
  `CommCStarAlg` (for commutative C*-algebras this is the C*-completion of the algebraic
  amalgamated tensor product, namely C(T ×_S T) when f is dual to T → S). The condition is
  required for every pushout square `IsPushout f f i₀ i₁`, so no construction is singled out.
* The bijection is the canonical map a ↦ X(f) a, which lands in the equalizer set because the
  square commutes. That it is a bijection onto {b | X(i₀) b = X(i₁) b} is stated as: X(f) is
  injective and its range is exactly that set.
-/

namespace OMA.S_mo_443059

open CategoryTheory Limits Opposite

universe u

/-- Commutative unital C*-algebras over ℂ, with carriers in the lowest universe. -/
structure CommCStarAlg : Type 1 where
  /-- The underlying type. -/
  carrier : Type
  /-- The commutative unital C*-algebra structure. -/
  [str : CommCStarAlgebra carrier]

instance (A : CommCStarAlg) : CommCStarAlgebra A.carrier := A.str

/-- The morphisms are the unital star-algebra homomorphisms over ℂ. -/
instance : Category CommCStarAlg where
  Hom A B := A.carrier →⋆ₐ[ℂ] B.carrier
  id A := StarAlgHom.id ℂ A.carrier
  comp f g := g.comp f
  id_comp f := StarAlgHom.comp_id f
  comp_id f := StarAlgHom.id_comp f
  assoc f g h := (StarAlgHom.comp_assoc h g f).symm

/-- The Gelfand functor: a compact Hausdorff space `S` goes to `C(S, ℂ)`, and a continuous map
acts by precomposition. -/
noncomputable def gelfand : CompHaus.{0}ᵒᵖ ⥤ CommCStarAlg where
  obj S := ⟨C(S.unop, ℂ)⟩
  map f := ContinuousMap.compStarAlgHom' ℂ ℂ (ConcreteCategory.hom f.unop)
  map_id _ := StarAlgHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  map_comp _ _ := StarAlgHom.ext fun _ => ContinuousMap.ext fun _ => rfl

/-- Question 1 has a positive answer: condensed sets are exactly the finite-product-preserving
functors on commutative unital C*-algebras that satisfy the translated gluing axiom for
monomorphisms and their pushouts. -/
theorem main : ∀ (X : CommCStarAlg ⥤ Type u),
    Presheaf.IsSheaf (coherentTopology CompHaus.{0}) (gelfand ⋙ X) ↔
      (PreservesFiniteProducts X ∧
        ∀ (A B P : CommCStarAlg) (f : A ⟶ B) (i₀ i₁ : B ⟶ P), Mono f → IsPushout f f i₀ i₁ →
          Function.Injective (X.map f) ∧
            Set.range (X.map f) = {b : X.obj B | X.map i₀ b = X.map i₁ b}) := by
  sorry

end OMA.S_mo_443059
