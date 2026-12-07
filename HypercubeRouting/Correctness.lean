import HypercubeRouting.PathValidity

/-! Destination correctness of bit-fixing routing. -/

namespace HypercubeRouting

/-- If every remaining mismatch is scheduled, the auxiliary route ends at the target. -/
theorem routeAux_getLast?_eq_target {d : Nat} (u t : Vertex d)
    (coords : List (Fin d))
    (covers : ∀ j : Fin d, u j ≠ t j → j ∈ coords) :
    (routeAux u t coords).getLast? = some t := by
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
      · have remaining : ∀ j : Fin d, fixBit u t i j ≠ t j → j ∈ rest := by
          intro j hj
          have hji : j ≠ i := by
            intro hji
            subst j
            exact hj (fixBit_apply_same u t i)
          have hdiff : u j ≠ t j := by
            rw [fixBit_apply_ne u t i j hji] at hj
            exact hj
          exact (List.mem_cons.mp (covers j hdiff)).resolve_left hji
        have hlast := ih (fixBit u t i) remaining
        have hmem : t ∈ (routeAux (fixBit u t i) t rest).getLast? := by
          rw [hlast]
          simp
        have hcons := List.mem_getLast?_cons (y := u) hmem
        simpa only [Option.mem_def] using hcons

/-- Destination Correctness: the generated route's final vertex is the target. -/
theorem bitFixingRoute_reaches_target {d : Nat} (s t : Vertex d) :
    (bitFixingRoute s t).getLast? = some t := by
  apply routeAux_getLast?_eq_target s t (List.finRange d)
  intro j _
  exact List.mem_finRange j

end HypercubeRouting
