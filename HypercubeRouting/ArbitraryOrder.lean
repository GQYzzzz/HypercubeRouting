import HypercubeRouting.ShortestPath

/-!
# Bit-fixing routing in arbitrary coordinate order

A shuffled coordinate list is an input to the algorithm. The results hold for
every permutation, hence for every outcome of a random shuffle, without a
probability model or a random-number generator. More generally, it suffices to
include every initially mismatching coordinate. Repeated and matching coordinates
are harmless because the algorithm skips bits that already match the target.
-/

namespace HypercubeRouting

/-- Run bit-fixing in the supplied order, skipping already matching coordinates. -/
def bitFixingRouteInOrder {d : Nat} (s t : Vertex d) (order : List (Fin d)) :
    List (Vertex d) :=
  routeAux s t order

/-- Edge count of a route generated using a supplied coordinate order. -/
def routeLengthInOrder {d : Nat} (s t : Vertex d) (order : List (Fin d)) : Nat :=
  (bitFixingRouteInOrder s t order).length - 1

/-- The original deterministic algorithm is the increasing-order instance. -/
@[simp] theorem bitFixingRouteInOrder_finRange {d : Nat} (s t : Vertex d) :
    bitFixingRouteInOrder s t (List.finRange d) = bitFixingRoute s t := rfl

/-- Every supplied order starts at the source, even if it omits some coordinates. -/
@[simp] theorem bitFixingRouteInOrder_head? {d : Nat} (s t : Vertex d)
    (order : List (Fin d)) :
    (bitFixingRouteInOrder s t order).head? = some s :=
  routeAux_head? s t order

/-- Every supplied order generates legal edges; coverage is not needed for validity. -/
theorem bitFixingRouteInOrder_valid {d : Nat} (s t : Vertex d)
    (order : List (Fin d)) :
    (bitFixingRouteInOrder s t order).IsChain (hypercube d).Adj :=
  routeAux_isChain s t order

/-- Covering all initial mismatches suffices to reach the target, in any order. -/
theorem bitFixingRouteInOrder_reaches_target {d : Nat} (s t : Vertex d)
    (order : List (Fin d)) (covers : ∀ i : Fin d, s i ≠ t i → i ∈ order) :
    (bitFixingRouteInOrder s t order).getLast? = some t :=
  routeAux_getLast?_eq_target s t order covers

/-- Any covering order takes exactly one edge per initial mismatch. -/
theorem routeLengthInOrder_eq_hammingDistance {d : Nat} (s t : Vertex d)
    (order : List (Fin d)) (covers : ∀ i : Fin d, s i ≠ t i → i ∈ order) :
    routeLengthInOrder s t order = hammingDistance s t := by
  unfold routeLengthInOrder bitFixingRouteInOrder
  rw [routeAux_length s t order covers]
  omega

/-- Any covering order is optimal among all walks with the same endpoints. -/
theorem bitFixingRouteInOrder_shortest {d : Nat} (s t : Vertex d)
    (order : List (Fin d)) (covers : ∀ i : Fin d, s i ≠ t i → i ∈ order)
    (p : (hypercube d).Walk s t) : routeLengthInOrder s t order ≤ p.length := by
  rw [routeLengthInOrder_eq_hammingDistance s t order covers]
  exact hammingDistance_le_walk_length p

/-- Different covering orders can change the route, but cannot change its length. -/
theorem routeLengthInOrder_eq_of_covers {d : Nat} (s t : Vertex d)
    (order₁ order₂ : List (Fin d))
    (h₁ : ∀ i : Fin d, s i ≠ t i → i ∈ order₁)
    (h₂ : ∀ i : Fin d, s i ≠ t i → i ∈ order₂) :
    routeLengthInOrder s t order₁ = routeLengthInOrder s t order₂ := by
  rw [routeLengthInOrder_eq_hammingDistance s t order₁ h₁,
    routeLengthInOrder_eq_hammingDistance s t order₂ h₂]

/-- Every shuffle of all coordinates satisfies the mismatch-coverage requirement. -/
theorem covers_of_perm_finRange {d : Nat} (s t : Vertex d) (order : List (Fin d))
    (horder : order.Perm (List.finRange d)) :
    ∀ i : Fin d, s i ≠ t i → i ∈ order := by
  intro i _
  exact horder.mem_iff.mpr (List.mem_finRange i)

/-- Arbitrary-order routing: every permutation gives a valid, correct, shortest route.
This applies to every realized random shuffle, regardless of its distribution. -/
theorem bitFixingRouteInOrder_correct_of_perm {d : Nat} (s t : Vertex d)
    (order : List (Fin d)) (horder : order.Perm (List.finRange d)) :
    (bitFixingRouteInOrder s t order).head? = some s ∧
    (bitFixingRouteInOrder s t order).IsChain (hypercube d).Adj ∧
    (bitFixingRouteInOrder s t order).getLast? = some t ∧
    routeLengthInOrder s t order = hammingDistance s t ∧
    (∀ p : (hypercube d).Walk s t, routeLengthInOrder s t order ≤ p.length) := by
  have covers := covers_of_perm_finRange s t order horder
  exact ⟨bitFixingRouteInOrder_head? s t order,
    bitFixingRouteInOrder_valid s t order,
    bitFixingRouteInOrder_reaches_target s t order covers,
    routeLengthInOrder_eq_hammingDistance s t order covers,
    bitFixingRouteInOrder_shortest s t order covers⟩

/-! Computable examples: coordinates are indexed left to right from zero. -/

-- A non-increasing order gives 0101 → 0111 → 1111 → 1011.
example : (bitFixingRouteInOrder (d := 4) ![false, true, false, true]
    ![true, false, true, true] [2, 0, 3, 1]).map (fun v => List.ofFn v) =
    [[false, true, false, true], [false, true, true, true],
     [true, true, true, true], [true, false, true, true]] := by decide

-- Revisiting a corrected coordinate does not add an edge.
example : routeLengthInOrder (d := 4) ![false, true, false, true]
    ![true, false, true, true] [2, 2, 0, 3, 1, 0] = 3 := by decide

-- Omitting a mismatch can prevent arrival: coverage is a necessary restriction.
example : (bitFixingRouteInOrder (d := 2) ![false, false] ![true, true] [0]).map
    (fun v => List.ofFn v) = [[false, false], [true, false]] := by decide

end HypercubeRouting
