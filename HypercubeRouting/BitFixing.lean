import HypercubeRouting.Hypercube

/-! Single-coordinate updates and deterministic bit-fixing routes. -/

namespace HypercubeRouting

/-- Set coordinate `i` to its target value, leaving every other coordinate unchanged. -/
def fixBit {d : Nat} (u t : Vertex d) (i : Fin d) : Vertex d :=
  fun j => if j = i then t i else u j

/-- The selected coordinate agrees with the target. -/
@[simp] theorem fixBit_apply_same {d : Nat} (u t : Vertex d) (i : Fin d) :
    fixBit u t i i = t i := by
  simp [fixBit]

/-- Every other coordinate retains its original value. -/
theorem fixBit_apply_ne {d : Nat} (u t : Vertex d) (i j : Fin d) (h : j ≠ i) :
    fixBit u t i j = u j := by
  simp [fixBit, h]

/-- Updating an already matching coordinate leaves the vertex unchanged. -/
theorem fixBit_eq_self {d : Nat} (u t : Vertex d) (i : Fin d) (h : u i = t i) :
    fixBit u t i = u := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa using h.symm
  · exact fixBit_apply_ne u t i j hj

/-- Fixing a mismatching coordinate traverses one hypercube edge. -/
theorem adjacent_fixBit {d : Nat} (u t : Vertex d) (i : Fin d) (h : u i ≠ t i) :
    Adjacent u (fixBit u t i) := by
  classical
  have hdiff : (Finset.univ.filter (fun j : Fin d => u j ≠ fixBit u t i j)) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [h]
    · simp [fixBit, hj]
  simpa [Adjacent, hammingDistance, fixBit] using
    (congrArg Finset.card hdiff).trans (Finset.card_singleton i)

set_option backward.isDefEq.respectTransparency false in
/-- Fixing a mismatching coordinate removes exactly one mismatch with the target. -/
theorem hammingDistance_fixBit {d : Nat} (u t : Vertex d) (i : Fin d)
    (h : u i ≠ t i) :
    hammingDistance u t = hammingDistance (fixBit u t i) t + 1 := by
  classical
  have hdiff :
      (Finset.univ.filter (fun j : Fin d => fixBit u t i j ≠ t j)) =
        (Finset.univ.filter (fun j : Fin d => u j ≠ t j)).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and]
      rw [fixBit_apply_ne u t i j hj]
      simp [hj]
  have hi : i ∈ (Finset.univ.filter (fun j : Fin d => u j ≠ t j)) := by
    simp [h]
  exact (Finset.card_erase_add_one hi).symm.trans
    (congrArg (fun s : Finset (Fin d) => s.card + 1) hdiff.symm)

/-- Process the given coordinates in order. The result includes the current vertex;
matching coordinates are skipped without inserting duplicate vertices. -/
def routeAux {d : Nat} (u t : Vertex d) : List (Fin d) → List (Vertex d)
  | [] => [u]
  | i :: rest =>
      if (u i : Bool) == (t i : Bool) then
        routeAux u t rest
      else
        u :: routeAux (fixBit u t i) t rest

/-- Route from `s` toward `t` by processing all coordinates in increasing order.
The list includes both endpoints, counting them once when they coincide. -/
def bitFixingRoute {d : Nat} (s t : Vertex d) : List (Vertex d) :=
  routeAux s t (List.finRange d)

/-- The number of edges in the generated route, rather than its vertex count. -/
def routeLength {d : Nat} (s t : Vertex d) : Nat :=
  (bitFixingRoute s t).length - 1

end HypercubeRouting
