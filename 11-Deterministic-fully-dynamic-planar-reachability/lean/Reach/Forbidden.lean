module
public import Reach.RimCells

@[expose] public section

/-! Explicit branch-set witnesses for the two forbidden patterns. -/
namespace Reach.Wagner
variable {V : Type} {G : Rel V} {a b : V} {i : PredV V}

def Apart (i j : PredV V) := ∀ u, i u → j u → False
def Piece (G : Rel V) (a b : V) (i : PredV V) :=
  connected G i ∧ ∀ x, i x → ¬two a b x

theorem Piece.first (q : Piece G a b i) : Apart (one a) i :=
  fun _ h t => q.2 _ t (.inl h)

theorem Piece.second (q : Piece G a b i) : Apart (one b) i :=
  fun _ h t => q.2 _ t (.inr h)

theorem fact5 (z : Fin 5) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega

theorem forbid5 (s : both G) (ok : allowed G) (ab : G a b) (n : a ≠ b)
    {i j k : PredV V}
    (pi : Piece G a b i)
    (pj : Piece G a b j)
    (pk : Piece G a b k)
    (dij : Apart i j)
    (dik : Apart i k)
    (djk : Apart j k)
    (eai : Touch G (one a) i)
    (eaj : Touch G (one a) j)
    (eak : Touch G (one a) k)
    (ebi : Touch G (one b) i)
    (ebj : Touch G (one b) j)
    (ebk : Touch G (one b) k)
    (eij : Touch G i j)
    (eik : Touch G i k)
    (ejk : Touch G j k)
    : False := by
  apply ok.1
  let g : Fin 5 → PredV V := fun r =>
    if r = 0 then (one a) else if r = 1 then (one b) else if r = 2 then i else if r = 3 then j else k
  have eab : Touch G (one a) (one b) := ⟨a,b,rfl,rfl,ab⟩
  have dab : Apart (one a) (one b) := fun _ u v => n (u.symm.trans v)
  have dai := pi.first
  have dbi := pi.second
  have daj := pj.first
  have dbj := pj.second
  have dak := pk.first
  have dbk := pk.second
  refine ⟨g,?_,?_,?_⟩
  · intro x
    rcases fact5 x with rfl|rfl|rfl|rfl|rfl
    · exact (singleton G a)
    · exact (singleton G b)
    · exact pi.1
    · exact pj.1
    · exact pk.1
  · intro x y u n1 n2
    rcases fact5 x with rfl|rfl|rfl|rfl|rfl <;> rcases fact5 y with rfl|rfl|rfl|rfl|rfl
    · exact rfl
    · exact (dab u n1 n2).elim
    · exact (dai u n1 n2).elim
    · exact (daj u n1 n2).elim
    · exact (dak u n1 n2).elim
    · exact (dab u n2 n1).elim
    · exact rfl
    · exact (dbi u n1 n2).elim
    · exact (dbj u n1 n2).elim
    · exact (dbk u n1 n2).elim
    · exact (dai u n2 n1).elim
    · exact (dbi u n2 n1).elim
    · exact rfl
    · exact (dij u n1 n2).elim
    · exact (dik u n1 n2).elim
    · exact (daj u n2 n1).elim
    · exact (dbj u n2 n1).elim
    · exact (dij u n2 n1).elim
    · exact rfl
    · exact (djk u n1 n2).elim
    · exact (dak u n2 n1).elim
    · exact (dbk u n2 n1).elim
    · exact (dik u n2 n1).elim
    · exact (djk u n2 n1).elim
    · exact rfl
  · intro x y h
    rcases fact5 x with rfl|rfl|rfl|rfl|rfl <;> rcases fact5 y with rfl|rfl|rfl|rfl|rfl
    · exact (show ¬ K5 0 0 by decide) h |>.elim
    · exact eab
    · exact eai
    · exact eaj
    · exact eak
    · exact (eab.rev s)
    · exact (show ¬ K5 1 1 by decide) h |>.elim
    · exact ebi
    · exact ebj
    · exact ebk
    · exact (eai.rev s)
    · exact (ebi.rev s)
    · exact (show ¬ K5 2 2 by decide) h |>.elim
    · exact eij
    · exact eik
    · exact (eaj.rev s)
    · exact (ebj.rev s)
    · exact (eij.rev s)
    · exact (show ¬ K5 3 3 by decide) h |>.elim
    · exact ejk
    · exact (eak.rev s)
    · exact (ebk.rev s)
    · exact (eik.rev s)
    · exact (ejk.rev s)
    · exact (show ¬ K5 4 4 by decide) h |>.elim

theorem fact6 (z : Fin 6) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega

theorem forbid6 (s : both G) (ok : allowed G) (ab : G a b) (n : a ≠ b)
    {i j k l : PredV V}
    (pi : Piece G a b i)
    (pj : Piece G a b j)
    (pk : Piece G a b k)
    (pl : Piece G a b l)
    (dij : Apart i j)
    (dik : Apart i k)
    (dil : Apart i l)
    (djk : Apart j k)
    (djl : Apart j l)
    (dkl : Apart k l)
    (eai : Touch G (one a) i)
    (eak : Touch G (one a) k)
    (ebj : Touch G (one b) j)
    (ebl : Touch G (one b) l)
    (eij : Touch G i j)
    (eil : Touch G i l)
    (ejk : Touch G j k)
    (ekl : Touch G k l)
    : False := by
  apply ok.2
  let g : Fin 6 → PredV V := fun r =>
    if r = 0 then (one a) else if r = 1 then j else if r = 2 then l else if r = 3 then (one b) else if r = 4 then i else k
  have eab : Touch G (one a) (one b) := ⟨a,b,rfl,rfl,ab⟩
  have dab : Apart (one a) (one b) := fun _ u v => n (u.symm.trans v)
  have dai := pi.first
  have dbi := pi.second
  have daj := pj.first
  have dbj := pj.second
  have dak := pk.first
  have dbk := pk.second
  have dal := pl.first
  have dbl := pl.second
  refine ⟨g,?_,?_,?_⟩
  · intro x
    rcases fact6 x with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (singleton G a)
    · exact pj.1
    · exact pl.1
    · exact (singleton G b)
    · exact pi.1
    · exact pk.1
  · intro x y u n1 n2
    rcases fact6 x with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases fact6 y with rfl|rfl|rfl|rfl|rfl|rfl
    · exact rfl
    · exact (daj u n1 n2).elim
    · exact (dal u n1 n2).elim
    · exact (dab u n1 n2).elim
    · exact (dai u n1 n2).elim
    · exact (dak u n1 n2).elim
    · exact (daj u n2 n1).elim
    · exact rfl
    · exact (djl u n1 n2).elim
    · exact (dbj u n2 n1).elim
    · exact (dij u n2 n1).elim
    · exact (djk u n1 n2).elim
    · exact (dal u n2 n1).elim
    · exact (djl u n2 n1).elim
    · exact rfl
    · exact (dbl u n2 n1).elim
    · exact (dil u n2 n1).elim
    · exact (dkl u n2 n1).elim
    · exact (dab u n2 n1).elim
    · exact (dbj u n1 n2).elim
    · exact (dbl u n1 n2).elim
    · exact rfl
    · exact (dbi u n1 n2).elim
    · exact (dbk u n1 n2).elim
    · exact (dai u n2 n1).elim
    · exact (dij u n1 n2).elim
    · exact (dil u n1 n2).elim
    · exact (dbi u n2 n1).elim
    · exact rfl
    · exact (dik u n1 n2).elim
    · exact (dak u n2 n1).elim
    · exact (djk u n2 n1).elim
    · exact (dkl u n1 n2).elim
    · exact (dbk u n2 n1).elim
    · exact (dik u n2 n1).elim
    · exact rfl
  · intro x y h
    rcases fact6 x with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases fact6 y with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (show ¬ K33 0 0 by decide) h |>.elim
    · exact (show ¬ K33 0 1 by decide) h |>.elim
    · exact (show ¬ K33 0 2 by decide) h |>.elim
    · exact eab
    · exact eai
    · exact eak
    · exact (show ¬ K33 1 0 by decide) h |>.elim
    · exact (show ¬ K33 1 1 by decide) h |>.elim
    · exact (show ¬ K33 1 2 by decide) h |>.elim
    · exact (ebj.rev s)
    · exact (eij.rev s)
    · exact ejk
    · exact (show ¬ K33 2 0 by decide) h |>.elim
    · exact (show ¬ K33 2 1 by decide) h |>.elim
    · exact (show ¬ K33 2 2 by decide) h |>.elim
    · exact (ebl.rev s)
    · exact (eil.rev s)
    · exact (ekl.rev s)
    · exact (eab.rev s)
    · exact ebj
    · exact ebl
    · exact (show ¬ K33 3 3 by decide) h |>.elim
    · exact (show ¬ K33 3 4 by decide) h |>.elim
    · exact (show ¬ K33 3 5 by decide) h |>.elim
    · exact (eai.rev s)
    · exact eij
    · exact eil
    · exact (show ¬ K33 4 3 by decide) h |>.elim
    · exact (show ¬ K33 4 4 by decide) h |>.elim
    · exact (show ¬ K33 4 5 by decide) h |>.elim
    · exact (eak.rev s)
    · exact (ejk.rev s)
    · exact ekl
    · exact (show ¬ K33 5 3 by decide) h |>.elim
    · exact (show ¬ K33 5 4 by decide) h |>.elim
    · exact (show ¬ K33 5 5 by decide) h |>.elim

end Reach.Wagner
