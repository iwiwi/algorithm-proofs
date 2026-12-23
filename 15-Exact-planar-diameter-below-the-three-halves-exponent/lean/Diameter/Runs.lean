module

public import Diameter.Sort
public import Diameter.Champions

@[expose] public section

/-!
# Naming equal vectors by comparison

After sorting, compare once at each run boundary or internal position.
A group consists of a representative and its other occurrences. The
order of the groups provides integer names for dictionary storage.
-/

namespace Diameter

namespace Envelope.Lex

variable {X : Type} {f : X → Nat → Int} {n : Nat} {x y : X}

theorem eq (u : Lex f n 0 x y) (v : Lex f n 0 y x) (j : Nat) (jn : j < n) :
    f x j = f y j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have l := u j (Nat.zero_le _) jn (fun k _ h => ih k h (by omega))
    have r := v j (Nat.zero_le _) jn (fun k _ h => (ih k h (by omega)).symm)
    omega

theorem differs (neg : ¬Lex f n 0 x y) : ∃ j, j < n ∧ f x j ≠ f y j := by
  apply Classical.byContradiction
  intro all
  apply neg
  intro j _ h _
  exact Int.le_of_eq (Classical.byContradiction fun ne => all ⟨j,h,ne⟩)

end Envelope.Lex

namespace Runs

open Diameter.Sort Envelope

variable {X : Type}

abbrev Group (X : Type) := X × List X

def expand (g : Group X) := g.1::g.2

def groups (p : Compare X) : List X → Meter (List (Group X))
  | [] => ⟨[],1⟩
  | x::xs =>
    let r := groups p xs
    match r.out with
    | [] => ⟨[(x,[])],r.work+1⟩
    | g::gs =>
      let c := p g.1 x
      let z := if c.out then (x,expand g)::gs else (x,[])::g::gs
      ⟨z,r.work+c.work+2⟩

variable {p : Compare X} {R : X → X → Prop} {xs ys : List X} {d : Nat} {bs : List (Group X)}

structure Split (R : X → X → Prop) (xs : List X) (bs : List (Group X)) : Prop where
  all : bs.flatMap expand = xs
  ties : ∀ g ∈ bs, ∀ y ∈ g.2, R g.1 y ∧ R y g.1
  order : bs.Pairwise (fun g h => R g.1 h.1 ∧ ¬R h.1 g.1)

theorem Split.mem (s : Split R xs bs) {g : Group X} (m : g ∈ bs) : g.1 ∈ xs := by
  rw [←s.all]
  exact List.mem_flatMap.mpr ⟨g,m,by simp [expand]⟩

theorem Split.reps (s : Split R xs bs) : bs.map Prod.fst ⊆ xs := by
  intro x hx
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp hx
  exact s.mem m

theorem Split.cover (s : Split R xs bs) (refl : ∀ y ∈ xs, R y y)
    {x : X} (hx : x ∈ xs) : ∃ z ∈ bs.map Prod.fst, R x z ∧ R z x := by
  have mx := hx
  rw [←s.all] at mx
  obtain ⟨g,m,b⟩ := List.mem_flatMap.mp mx
  refine ⟨g.1,List.mem_map.mpr ⟨g,m,rfl⟩,?_⟩
  rcases List.mem_cons.mp b with e|h
  · rw [← e]; exact ⟨refl x hx,refl x hx⟩
  exact (s.ties _ m x h).symm

theorem Split.distinct {f : X → Nat → Int} {n : Nat} (s : Split (Lex f n 0) xs bs) :
    (bs.map Prod.fst).Pairwise (fun x y => ∃ i, i < n ∧ f x i ≠ f y i) := by
  rw [List.pairwise_map]
  apply s.order.imp
  intro g h a
  obtain ⟨i,hi,ne⟩ := Lex.differs a.2
  exact ⟨i,hi,Ne.symm ne⟩

theorem scan_spec (ok : Ordered p R xs d) (ord : xs.Pairwise R) :
    Split R xs (groups p xs).out ∧ (groups p xs).work ≤ 1+(d+2)*xs.length := by
  induction xs with
  | nil => exact ⟨⟨rfl,by simp [groups],by simp [groups]⟩,by simp [groups]⟩
  | cons x xs ih =>
    obtain ⟨head,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨s,w⟩ := ih (ok.sub (by simp)) sorted
    rw [groups,List.length_cons,Nat.mul_succ]
    dsimp only
    cases e : (groups p xs).out with
    | nil =>
      rw [e] at s
      have := s.all
      exact ⟨⟨by simp [expand,←this],by simp,by simp⟩,by dsimp only; omega⟩
    | cons g gs =>
      rw [e] at s
      have mx : x ∈ x::xs := by simp
      have mg := s.mem (g:=g) (by simp)
      have inG := List.mem_cons_of_mem x mg
      obtain ⟨c,cw⟩ := ok.correct _ inG _ mx
      have h := head _ mg
      obtain ⟨lead,rest⟩ := List.pairwise_cons.mp s.order
      have flat := s.all
      rw [List.flatMap_cons] at flat
      refine ⟨?_,by dsimp only; omega⟩
      dsimp only
      split
      next eq =>
        have back := c.mp eq
        refine ⟨by rw [List.flatMap_cons,←flat]; rfl,?_,List.pairwise_cons.mpr ⟨?_,rest⟩⟩
        · intro z mz y my
          rcases List.mem_cons.mp mz with rfl|m
          · rcases List.mem_cons.mp my with rfl|m
            · exact ⟨h,back⟩
            have m' : y ∈ xs := by rw [←flat]; exact List.mem_append_left _ (List.mem_cons_of_mem _ m)
            have b := s.ties g (by simp) _ m
            exact ⟨head _ m',ok.trans _ (List.mem_cons_of_mem _ m') _ inG _ mx b.2 back⟩
          exact s.ties z (List.mem_cons_of_mem _ m) y my
        · intro z mz
          have m := s.mem (List.mem_cons_of_mem _ mz)
          exact ⟨head z.1 m,fun bad => (lead _ mz).2
            (ok.trans _ (List.mem_cons_of_mem _ m) _ mx _ inG bad h)⟩
      next ne =>
        refine ⟨by rw [List.flatMap_cons,s.all]; rfl,?_,List.pairwise_cons.mpr ⟨?_,s.order⟩⟩
        · intro z mz y my
          rcases List.mem_cons.mp mz with rfl|m
          · contradiction
          exact s.ties z m y my
        · intro z mz
          rcases List.mem_cons.mp mz with rfl|m
          · exact ⟨h,fun bad => ne (c.mpr bad)⟩
          have mem := s.mem (List.mem_cons_of_mem _ m)
          exact ⟨head z.1 mem,fun bad => (lead _ m).2
            (ok.trans _ (List.mem_cons_of_mem _ mem) _ mx _ inG bad h)⟩

def name (p : Compare X) (xs : List X) := (order p xs).next (groups p)

theorem name_spec (ok : Ordered p R xs d) :
    let z := name p xs
    ∃ ys, ys.Perm xs ∧ Split R ys z.out ∧
    z.work ≤ 4+(budget d (depth xs.length)+d+4)*xs.length := by
  obtain ⟨a,b,c⟩ := order_spec ok
  obtain ⟨g,w⟩ := scan_spec (ok.sub a.subset) b
  rw [a.length_eq] at w
  refine ⟨_,a,g,?_⟩
  simp only [name,Meter.next_work,Nat.add_mul] at *
  omega

end Runs
end Diameter
