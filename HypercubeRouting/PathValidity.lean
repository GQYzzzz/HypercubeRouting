import HypercubeRouting.BitFixing

/-! The generated route starts at its source and follows hypercube edges. -/

namespace HypercubeRouting

/-- Processing any coordinate list retains the current vertex as the route's head. -/
@[simp] theorem routeAux_head? {d : Nat} (u t : Vertex d) (coords : List (Fin d)) :
    (routeAux u t coords).head? = some u := by
  induction coords generalizing u with
  | nil => simp [routeAux]
  | cons i rest ih =>
      simp only [routeAux]
      split
      · exact ih u
      · rfl

/-- The auxiliary route always contains at least its starting vertex. -/
theorem routeAux_ne_nil {d : Nat} (u t : Vertex d) (coords : List (Fin d)) :
    routeAux u t coords ≠ [] := by
  intro h
  have hh := routeAux_head? u t coords
  rw [h] at hh
  cases hh

/-- Every consecutive pair in an auxiliary route is adjacent. -/
theorem routeAux_isChain {d : Nat} (u t : Vertex d) (coords : List (Fin d)) :
    (routeAux u t coords).IsChain Adjacent := by
  induction coords generalizing u with
  | nil => simp [routeAux]
  | cons i rest ih =>
      simp only [routeAux]
      split
      · exact ih u
      · rename_i h
        have hne : u i ≠ t i := by
          intro heq
          apply h
          simp [heq]
        apply List.IsChain.cons (ih (fixBit u t i))
        intro v hv
        have hv' : fixBit u t i = v := by
          simpa only [routeAux_head?, Option.mem_some_iff] using hv
        subst v
        exact adjacent_fixBit u t i hne

/-- The full route begins at the source. -/
@[simp] theorem bitFixingRoute_head? {d : Nat} (s t : Vertex d) :
    (bitFixingRoute s t).head? = some s := by
  exact routeAux_head? s t (List.finRange d)

/-- The full route is nonempty, including when its endpoints coincide. -/
theorem bitFixingRoute_ne_nil {d : Nat} (s t : Vertex d) :
    bitFixingRoute s t ≠ [] := by
  exact routeAux_ne_nil s t (List.finRange d)

/-- Path Validity: every consecutive pair of generated vertices is a hypercube edge. -/
theorem bitFixingRoute_valid {d : Nat} (s t : Vertex d) :
    (bitFixingRoute s t).IsChain (hypercube d).Adj := by
  exact routeAux_isChain s t (List.finRange d)

end HypercubeRouting
