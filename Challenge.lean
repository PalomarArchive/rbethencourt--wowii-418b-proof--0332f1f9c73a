module

public import WOWII418b.Defs

@[expose] public section

/-!
# Advertised Statement: Written on the Wall II, Conjecture 418b

For every finite simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \, p(G),$$
where $i(G)$ is the independent domination number, $\alpha(H)$ is the independence number of $H$,
$A$ is the set of vertices of minimum degree, $N(A)$ is the open neighbourhood of $A$,
and $p(G)$ is the path covering number of $G$.

*Source:* E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 418b),
and Google DeepMind `formal-conjectures` (`FormalConjectures.WrittenOnTheWallII.GraphConjecture418b`).
-/

open SimpleGraph

theorem WOWII418b.conjecture418b {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    WOWII418b.indepDominationNumber G ≤
      (G.induce (↑Aᶜ : Set α)).indepNum +
        (WOWII418b.internalEdges G (N A)).card * WOWII418b.pathCoverNumber G := by
  sorry
