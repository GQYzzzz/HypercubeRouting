import HypercubeRouting.Correctness

/-! Route length and shortest-path optimality of bit-fixing routing. -/

namespace HypercubeRouting

set_option backward.isDefEq.respectTransparency false in
/-- Every mismatch across two endpoints occurs in at least one of two intermediate legs. -/
theorem hammingDistance_triangle {d : Nat} (u v w : Vertex d) :
    hammingDistance u w ≤ hammingDistance u v + hammingDistance v w := by
  classical
  let a := Finset.univ.filter (fun i : Fin d => u i ≠ v i)
  let b := Finset.univ.filter (fun i : Fin d => v i ≠ w i)
  let c := Finset.univ.filter (fun i : Fin d => u i ≠ w i)
  have hsub : c ⊆ a ∪ b := by
    intro i hi
    have hne : u i ≠ w i := (Finset.mem_filter.mp hi).2
    by_cases huv : u i = v i
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ i, ?_⟩
      intro hvw
      exact hne (huv.trans hvw)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, huv⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le a b)

/-- If all mismatches are scheduled, the route has one more vertex than the initial distance. -/
theorem routeAux_length {d : Nat} (u t : Vertex d) (coords : List (Fin d))
    (covers : ∀ j : Fin d, u j ≠ t j → j ∈ coords) :
    (routeAux u t coords).length = hammingDistance u t + 1 := by
  induction coords generalizing u with
  | nil =>
      have hut : u = t := by
        funext j
        by_contra h
        have hj := covers j h
        simp at hj
      subst u
      simp [routeAux]
  | cons i rest ih =>
      simp only [routeAux]
      split
      · rename_i h
        have heq : u i = t i := by simpa using h
        apply ih u
        intro j hj
        have hji : j ≠ i := by
          intro hji
          subst j
          exact hj heq
        exact (List.mem_cons.mp (covers j hj)).resolve_left hji
      · rename_i h
        have hne : u i ≠ t i := by
          intro heq
          apply h
          simp [heq]
        have remaining : ∀ j : Fin d, fixBit u t i j ≠ t j → j ∈ rest := by
          intro j hj
          have hji : j ≠ i := by
            intro hji
            subst j
            exact hj (fixBit_apply_same u t i)
          have hdiff : u j ≠ t j := by
            rw [fixBit_apply_ne u t i j hji] at hj
            exact hj
          exact (List.mem_cons.mp (covers j hdiff)).resolve_left hji
        have hlen := ih (fixBit u t i) remaining
        have hdist := hammingDistance_fixBit u t i hne
        simp only [List.length_cons]
        omega

/-- The generated route uses exactly one edge per initial mismatch. -/
theorem routeLength_eq_hammingDistance {d : Nat} (s t : Vertex d) :
    routeLength s t = hammingDistance s t := by
  have hlen := routeAux_length s t (List.finRange d) (fun j _ => List.mem_finRange j)
  unfold routeLength bitFixingRoute
  rw [hlen]
  omega

/-- Every hypercube walk has at least as many edges as its endpoints' Hamming distance. -/
theorem hammingDistance_le_walk_length {d : Nat} {s t : Vertex d}
    (p : (hypercube d).Walk s t) : hammingDistance s t ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
      have hedge : hammingDistance u v = 1 := h
      have htri := hammingDistance_triangle u v w
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Shortest-Path Optimality: no walk with the same endpoints is shorter than the route. -/
theorem bitFixingRoute_shortest {d : Nat} (s t : Vertex d)
    (p : (hypercube d).Walk s t) : routeLength s t ≤ p.length := by
  rw [routeLength_eq_hammingDistance]
  exact hammingDistance_le_walk_length p

end HypercubeRouting
