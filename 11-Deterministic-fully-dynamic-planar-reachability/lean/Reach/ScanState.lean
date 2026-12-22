module
public import Reach.BoundedLists

@[expose] public section

/-! Scanning states retain a suffix and an accumulator. The prefix and splitting proof guide induction only. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

structure Split (L : I → List X) where
  home : I
  pre : List X
  rest : List X
  whole : pre ++ rest = L home

def Split.beginAt (L : I → List X) (i : I) : Split L := ⟨i,[],L i,rfl⟩

def Split.out (val : I → List X → Y) (s : Split L) := (val s.home s.pre,s.rest)

omit [Store X] in
theorem Split.subs (s : Split L) : s.pre ⊆ L s.home ∧ s.rest ⊆ L s.home := by
  rw [←s.whole]; exact ⟨List.subset_append_left ..,List.subset_append_right ..⟩

omit [Store X] in
theorem Split.contains {s : Split L} {x : X} {r : List X} (e : s.rest = x :: r) :
    x ∈ L s.home := by
  apply s.subs.2; simp [e]

def Split.next (val : I → List X → Y) (s : Split L) : Y ⊕ Split L :=
  match e : s.rest with
  | [] => .inl (val s.home s.pre)
  | x::r => .inr ⟨s.home,s.pre++[x],r,by simp [←e,s.whole]⟩

def Split.charge (w : I → X → Nat) (s : Split L) : Nat :=
  match s.rest with
  | [] => 0
  | x::_ => w s.home x

def tally (w : X → Nat) (l : List X) := (l.map w).sum + l.length

omit [Store X] in
theorem tally_nil (w : X → Nat) : tally w [] = 0 := rfl

omit [Store X] in
theorem tally_cons (w : X → Nat) (x : X) (l : List X) :
    tally w (x::l) = w x+1+tally w l := by
  simp only [tally,List.map_cons,List.sum_cons,List.length_cons]
  omega

omit [Store X] [Store Y] in
theorem Split.tour (s : Split L) (val : I → List X → Y) (w : I → X → Nat) :
    Steps Split.home (Split.next val) (Split.charge w) s (val s.home (L s.home))
      (tally (w s.home) s.rest+1) := by
  obtain ⟨i,p,l,e⟩ := s
  induction l generalizing p with
  | nil =>
    have h : p = L i := by simpa using e
    subst p; exact .stop rfl
  | cons x r ih =>
    rw [show (Split.rest (L:=L) ⟨i,p,x::r,e⟩) = x::r from rfl,tally_cons,Nat.add_assoc (w i x+1)]
    exact .step rfl rfl (ih (p++[x]) (by simpa using e))

def AccSmall (s : I → Nat) (L : I → List X) (val : I → List X → Y) :=
  bounded (s ∘ Split.home (L:=L)) (fun j => val j.home j.pre)

theorem Split.small (h : bounded Γ.size L) (k : AccSmall Γ.size L val) :
    bounded (Γ.size ∘ Split.home (L:=L)) (Split.out val) :=
  bounded.pair k ((h.reindex Split.home).subset (fun j => j.subs.2))

end Reach.Alg
