module

public import Diameter.TerminalDistances

@[expose] public section

/-!
# Constructing the vertex incidence lists

List every arc endpoint. Group by vertex number in a sparse array,
adding a handle only at its first occurrence. In particular neither
loops nor many arcs of the same clique generate duplicate notifications.
-/

namespace Diameter.Search.Incidence

open Engine Meter

abbrev Pair := Nat × Nat

def flatten (j : Nat) : List Block → List Pair
  | [] => []
  | b::bs => ((endpoints b).map (fun v => (v,j))) ++ flatten (j+1) bs

def arcs : List Block → Nat
  | [] => 0
  | b::bs => b.length + arcs bs

theorem flatten_size (bs : List Block) (j : Nat) :
    (flatten j bs).length = 2*arcs bs := by
  induction bs generalizing j with
  | nil => simp [flatten,arcs]
  | cons b bs ih =>
    rw [flatten,List.length_append,List.length_map,ih,arcs]
    simp [endpoints,Nat.mul_add,Nat.two_mul]

theorem flatten_mem (bs : List Block) (j i v : Nat) :
    (v,i) ∈ flatten j bs ↔ j ≤ i ∧ Touch (bs[i-j]?.getD []) v := by
  induction bs generalizing j i with
  | nil => simp [flatten,Touch]
  | cons b bs ih =>
    rw [flatten,List.mem_append,List.mem_map,ih]
    have h : (∃ a ∈ endpoints b, (a,j) = (v,i)) ↔ j = i ∧ Touch b v := by
      simp [touch_iff]
      grind
    rw [h]
    rcases Nat.lt_trichotomy i j with lt|e|gt
    · simp [show ¬j ≤ i by omega,show j ≠ i by omega,show ¬j+1 ≤ i by omega]
    · subst i; simp [show ¬j+1 ≤ j by omega]
    · rw [show i-j = (i-(j+1))+1 by omega, List.getElem?_cons_succ]
      simp [show j ≠ i by omega,show j ≤ i by omega,show j+1 ≤ i by omega]

theorem in_bounds {bs : List Block} {i v : Nat} (m : (v,i) ∈ flatten 0 bs) :
    i < bs.length := by
  obtain ⟨_,h⟩ := (flatten_mem ..).mp m
  rw [Nat.sub_zero] at h
  apply Classical.byContradiction
  intro no
  rw [List.getElem?_eq_none (by omega)] at h
  simp [Touch] at h

structure Entry where
  used : Trie Bool
  ids : List Nat

instance : Inhabited Entry := ⟨⟨.empty,[]⟩⟩

abbrev Table := Trie Entry

def handles (s : Table) (v : Nat) := (s.key v).out.ids

def mark (s : Table) (v j : Nat) : Meter Table :=
  let x := s.key v
  let y := x.out.used.key j
  if y.out then ⟨s,x.work+y.work+1⟩
  else
    let z := x.out.used.put j true
    let r := s.put v ⟨z.out,j::x.out.ids⟩
    ⟨r.out,x.work+y.work+z.work+r.work+2⟩

def fill : List Pair → Meter Table
  | [] => ⟨.empty,1⟩
  | (v,j)::xs => (fill xs).next (fun s => mark s v j)

structure Ok (s : Table) (xs : List Pair) : Prop where
  unique : ∀ v, (handles s v).Nodup
  flag : ∀ v j, ((s.key v).out.used.key j).out = true ↔ j ∈ handles s v
  right : ∀ v j, j ∈ handles s v ↔ (v,j) ∈ xs

theorem init : Ok .empty [] where
  unique v := by rw [handles,Trie.key_empty]; exact List.nodup_nil
  flag v j := by
    rw [handles,Trie.key_empty]
    change (Trie.key (Trie.empty : Trie Bool) j).out = true ↔ j ∈ ([] : List Nat)
    rw [Trie.key_empty]; exact iff_of_false (by decide) (by simp)
  right v j := by rw [handles,Trie.key_empty]; exact iff_of_false (by exact List.not_mem_nil) (by simp)

variable {s : Table} {xs : List Pair} {v j h n : Nat}

theorem mark_ok (ok : Ok s xs) (v j : Nat) : Ok (mark s v j).out ((v,j)::xs) := by
  dsimp only [mark]
  split
  next hit =>
    have yes := (ok.right v j).mp ((ok.flag _ _).mp hit)
    refine ⟨ok.unique,ok.flag,?_⟩
    intro u i
    rw [ok.right,List.mem_cons]
    exact (or_iff_right_of_imp (fun eq => eq ▸ yes)).symm
  next miss =>
    have no : j ∉ handles s v := fun m => miss ((ok.flag v j).mpr m)
    constructor
    · intro u
      by_cases e : u = v
      · subst u
        rw [handles,Trie.same]
        exact List.nodup_cons.mpr ⟨no,ok.unique _⟩
      rw [handles,Trie.other _ _ e]
      exact ok.unique _
    · intro u i
      by_cases e : u = v
      · subst u
        rw [handles,Trie.same]
        dsimp only
        rw [Trie.key_put,List.mem_cons]
        by_cases f : i = j
        · simp [f]
        simpa [f,handles] using ok.flag v i
      rw [handles,Trie.other _ _ e]
      exact ok.flag u i
    · intro u i
      by_cases e : u = v
      · subst u
        rw [handles,Trie.same]
        change i ∈ j :: handles s v ↔ _
        simp [ok.right]
      rw [handles,Trie.other _ _ e]
      change i ∈ handles s u ↔ _
      simp [ok.right,e]

def volume (s : Table) (n : Nat) := wealth (fun _ x => x.ids.length) s n

theorem mark_cost (s : Table) (hv : v < 2^h) (hj : j < 2^h) (small : v < n) :
    (mark s v j).work ≤ 4*h+6 ∧ volume (mark s v j).out n ≤ volume s n+1 := by
  have a := s.key_cost hv
  have b := (s.key v).out.used.key_cost hj
  have c := (s.key v).out.used.put_cost true hj
  let recd : Entry := ⟨((s.key v).out.used.put j true).out,j::(s.key v).out.ids⟩
  have d := s.put_cost recd hv
  have e := wealth_put small (fun _ x => x.ids.length) s recd
  dsimp only [recd,List.length_cons] at d e
  dsimp only [mark,volume]
  split <;> dsimp only <;> omega

theorem fill_spec (bound : ∀ y ∈ xs, y.1 < n ∧ y.2 < 2^h) (top : n ≤ 2^h) :
    Ok (fill xs).out xs ∧ (fill xs).work ≤ 1+(4*h+7)*xs.length ∧
      volume (fill xs).out n ≤ xs.length := by
  induction xs with
  | nil =>
    refine ⟨init,by simp [fill],?_⟩
    suffices volume .empty n = 0 by simpa [fill] using this
    clear top bound
    unfold volume
    induction n with
    | zero => rfl
    | succ n ih => rw [wealth,ih,Trie.key_empty]; rfl
  | cons y xs ih =>
    obtain ⟨v,j⟩ := y
    obtain ⟨b,c⟩ := bound (v,j) (by simp)
    obtain ⟨ok,t,k⟩ := ih (fun _ m => bound _ (List.mem_cons_of_mem _ m))
    obtain ⟨w,u⟩ := mark_cost (fill xs).out (Nat.lt_of_lt_of_le b top) c b
    dsimp only at w u
    simp only [fill,next_out,next_work,List.length_cons,Nat.mul_succ]
    exact ⟨mark_ok ok v j,by omega,by omega⟩

end Diameter.Search.Incidence
