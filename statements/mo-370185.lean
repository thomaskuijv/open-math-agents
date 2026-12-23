import Mathlib

/-!
# Forcing, constructibility, and random functions

Source: https://mathoverflow.net/questions/370185
Credit: @thomaskuijv

The post asks two questions. This file states the second one: is the filter of finite
restrictions of a random function generic for Cohen forcing over a countable transitive model?

Let M be a countable transitive model of ZFC and let P be the forcing poset of finite partial
functions from ω to {0,1}, ordered by reverse inclusion (Cohen forcing). Choose a random
function f from ω to {0,1}: for each natural number n a fair coin is flipped to decide f(n),
independently. Let G be the set of all restrictions of f to a finite domain. Then G is a filter
on P, but it might not be generic. Will G be P-generic over M with positive probability?

The post adds that the answer might depend on M: perhaps yes for the minimal model used by
Cohen, and no for some other model. The statement below gives the answer: no, whatever M is.
For every such M, the minimal model included, the probability that G is P-generic over M is 0
(the Cohen generic reals over M form a comeager set of measure 0). The first question of the
post, whether M[G] can always be described with the definable power set operation, is not
formalized here.

Conventions.
* `Cond` is the poset P. A condition is a finite partial function from ℕ to Bool (false and true
  play the roles of 0 and 1), given by its graph: a finite set of pairs (n, b) containing at
  most one pair for each n. A condition q extends (is stronger than) p iff the graph of p is
  contained in the graph of q.
* `IsDense D`: every condition has an extension in D. `IsFilter G`: G is nonempty, closed under
  weakening, and any two members of G have a common extension in G. `IsGenericOver 𝓜 G`: G is a
  filter that meets every dense set of conditions belonging to the family 𝓜.
* `restrictions f` is the set G of the post: the conditions whose graph is contained in the
  graph of f.
* The model M enters only through 𝓜, the family of those sets of conditions that are elements of
  M (conditions are hereditarily finite sets, coded in the usual way). Models of ZFC are not
  formalized. Instead, the only property of 𝓜 that is assumed is that it contains every
  primitive recursive set of conditions (`IsPrimrecSet`: membership is decided by a primitive
  recursive function reading the condition as a list of pairs, in any order and with
  repetitions allowed). Every transitive model M of ZFC has this property: M contains ω and all
  hereditarily finite sets, P is an element of M, and a primitive recursive set D of conditions
  is defined over the hereditarily finite sets by a Δ₁ formula, which is absolute for transitive
  models of ZFC, so D is an element of M by Separation in M. Hence the theorem applies to every
  countable transitive model M of ZFC. Countability is not used, so it is not assumed.
* Probability is the product measure `MeasureTheory.Measure.infinitePi` of independent fair
  coins (the uniform distribution on Bool in each coordinate) on the space ℕ → Bool of the
  functions f. The theorem says that the set of f for which G is P-generic over M has measure 0,
  so G is generic with probability 0, not with positive probability. A measure in Mathlib is
  also an outer measure on all sets, so no measurability of this set is assumed: it is a null
  set.
-/

namespace OMA.S_mo_370185

/-- A condition of Cohen forcing: the graph of a finite partial function from ℕ to Bool. -/
structure Cond where
  /-- The graph of the condition. -/
  graph : Finset (ℕ × Bool)
  /-- At most one value for each argument. -/
  functional : ∀ (n : ℕ) (b c : Bool), (n, b) ∈ graph → (n, c) ∈ graph → b = c

/-- `D` is dense: every condition has an extension in `D`. -/
def IsDense (D : Set Cond) : Prop :=
  ∀ p : Cond, ∃ q ∈ D, p.graph ⊆ q.graph

/-- `G` is a filter: nonempty, closed under weakening, and any two members of `G` have a common
extension in `G`. -/
def IsFilter (G : Set Cond) : Prop :=
  G.Nonempty ∧ (∀ p q : Cond, q ∈ G → p.graph ⊆ q.graph → p ∈ G) ∧
    ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, p.graph ⊆ r.graph ∧ q.graph ⊆ r.graph

/-- `G` is generic over the model whose sets of conditions are the members of `𝓜`: a filter
meeting every dense set of conditions in `𝓜`. -/
def IsGenericOver (𝓜 : Set (Set Cond)) (G : Set Cond) : Prop :=
  IsFilter G ∧ ∀ D ∈ 𝓜, IsDense D → ∃ p ∈ D, p ∈ G

/-- The set of all restrictions of `f` to a finite domain. -/
def restrictions (f : ℕ → Bool) : Set Cond :=
  {p | ∀ x ∈ p.graph, f x.1 = x.2}

/-- `D` is a primitive recursive set of conditions: a primitive recursive function decides
membership in `D` from any list of pairs listing the graph of the condition. -/
def IsPrimrecSet (D : Set Cond) : Prop :=
  ∃ c : List (ℕ × Bool) → Bool, Primrec c ∧
    ∀ (l : List (ℕ × Bool)) (p : Cond), l.toFinset = p.graph → (c l = true ↔ p ∈ D)

/-- For every family `𝓜` of sets of conditions containing all primitive recursive ones (as the
family of sets of conditions belonging to a transitive model of ZFC does), the filter of finite
restrictions of a random function is generic over `𝓜` with probability 0. -/
theorem main :
    ∀ 𝓜 : Set (Set Cond), (∀ D : Set Cond, IsPrimrecSet D → D ∈ 𝓜) →
      MeasureTheory.Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
        {f : ℕ → Bool | IsGenericOver 𝓜 (restrictions f)} = 0 := by
  sorry

end OMA.S_mo_370185
