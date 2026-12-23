module

public import Diameter.PieceStack

@[expose] public section

namespace Diameter.Polygon

def probeGreen (q : Test) (a b : Nat) : Stack → Meter (Option Stack)
  | (c,.fork d t u)::s =>
    let z := q a d c b
    ⟨if z.out then none else some ((d,t)::(c,u)::s),z.work+1⟩
  | _ => ⟨none,1⟩

def probeRed (q : Test) (a b : Nat) : Stack → Meter (Option Stack)
  | (d,.fork c t u)::s =>
    let z := q a d c b
    ⟨if z.out then some ((c,u)::(d,t)::s) else none,z.work+1⟩
  | _ => ⟨none,1⟩

def Presents (s : Stack) (i : Nat) := ∃ t u, s = (i,t)::u

def ReadyGreen (p : Edges) (m a b : Nat) (s : Stack) :=
  ∀ i, a < i → i ≤ m → p a i → p i b → Presents s i

def ReadyRed (p : Edges) (m a b : Nat) (s : Stack) :=
  ∀ i, m < i → i < b → p a i → p i b → Presents s i

variable {p g h : Edges} {l m r fee a b c d : Nat} {q : Test} {s : Stack}

theorem probeGreen_spec (k : Green p g m a s)
    (M : Merge p g h l m r q fee) (lo : l ≤ a) (mb : m < b) (hi : b ≤ r) :
    (probeGreen q a b s).work ≤ fee + 1 ∧
    match (probeGreen q a b s).out with
    | some w => Green p g m a w ∧ weight w < weight s
    | none => ReadyGreen p m a b s := by
  cases k with
  | nil =>
    exact ⟨by simp [probeGreen],by simp [probeGreen,ReadyGreen]; intros; omega⟩
  | @cons a c t s ok gate rest =>
    have save := Green.cons ok gate rest
    cases ok with
    | leaf _ adj =>
      refine ⟨by simp [probeGreen],?_⟩
      simp only [probeGreen]
      intro i ai im u v
      have := gate i ai im u
      have eq : i = c := by omega
      exact ⟨_,_,by rw [eq]⟩
    | @fork a d c t u ac ad dc =>
      have x := ad.lt
      have y := dc.lt
      have z := rest.le
      have bound := M.cost lo x y (by omega) hi
      simp only [probeGreen]
      refine ⟨by omega,?_⟩
      cases eq : (q a d c b).out with
      | false => exact ⟨save.cut M lo mb hi eq,by simp only [weight,Tree.nodes]; omega⟩
      | true =>
        simp only [ite_true]
        intro i ai im e f
        have := gate i ai im e
        have := M.stopLeft lo x y z mb hi ad.edge dc.edge ac eq ai im f
        have eqi : i = c := by omega
        exact ⟨_,_,by rw [eqi]⟩

theorem probeRed_spec (k : Red p h m b s)
    (M : Merge p g h l m r q fee) (lo : l ≤ a) (am : a ≤ m) (hi : b ≤ r) :
    (probeRed q a b s).work ≤ fee + 1 ∧
    match (probeRed q a b s).out with
    | some w => Red p h m b w ∧ weight w < weight s
    | none => ReadyRed p m a b s := by
  cases k with
  | nil =>
    exact ⟨by simp [probeRed],by simp [probeRed,ReadyRed]; intros; omega⟩
  | @cons b d t s ok gate rest =>
    have save := Red.cons ok gate rest
    cases ok with
    | leaf _ adj =>
      refine ⟨by simp [probeRed],?_⟩
      simp only [probeRed]
      intro i mi ib u v
      have := gate i mi ib v
      have eq : i = d := by omega
      exact ⟨_,_,by rw [eq]⟩
    | @fork d c b t u db dc cb =>
      have x := dc.lt
      have y := cb.lt
      have z := rest.gt
      have bound := M.cost lo (by omega) x y hi
      simp only [probeRed]
      refine ⟨by omega,?_⟩
      cases eq : (q a d c b).out with
      | true => exact ⟨save.cut M lo am hi eq,by simp only [weight,Tree.nodes]; omega⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        intro i mi ib e f
        have := gate i mi ib f
        have := M.stopRight lo am z x y hi dc.edge cb.edge db eq mi ib e
        have eqi : i = d := by omega
        exact ⟨_,_,by rw [eqi]⟩

end Diameter.Polygon
