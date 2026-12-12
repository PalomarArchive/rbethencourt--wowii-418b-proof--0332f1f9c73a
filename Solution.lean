module

public import WOWII418b

@[expose] public section

/-!
# Proved Solution: Written on the Wall II, Conjecture 418b

This module connects `WOWII418b.conjecture418b` to its kernel-verified proof in `WOWII418b.Proof`.
-/

open SimpleGraph

theorem WOWII418b.conjecture418b {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    WOWII418b.indepDominationNumber G ≤
      (G.induce (↑Aᶜ : Set α)).indepNum +
        (WOWII418b.internalEdges G (N A)).card * WOWII418b.pathCoverNumber G :=
  WOWII418b.conjecture418b_proof G h hn
