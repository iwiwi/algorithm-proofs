module
public import Planar.SExtract

@[expose] public section

namespace Planar.SCPU
open Cell QCircuit QFast QSettle

variable {V A E : Type} {e : V → Nat} {xs ys : List V} {x : V} {f g : V → Cell}
    {s : V} {n k W D : Nat} {δ : V → Nat} {P : Problem V E} {b : Book V}

def sparse (e : V → Nat) (f : V → Cell) : List V → Cell
  | [] => nil
  | x::xs => Trie.set (sparse e f xs) (e x) (f x)

namespace sparse
theorem read [DecidableEq V] (inj : ∀ x y, e x = e y → x = y)
    (xs : List V) (f : V → Cell) (x : V) :
    Trie.get (sparse e f xs) (e x) = if x ∈ xs then f x else nil := by
  induction xs with
  | nil => simp [sparse]
  | cons y ys ih =>
    rw [sparse,Trie.read_write]
    by_cases p : x = y
    · subst y;simp
    · have ne := fun q => p (inj _ _ q)
      rw [ite_eq_right ne];simp [p,ih]

theorem entry (inj : ∀ x y, e x = e y → x = y) (p : x ∈ xs) (f : V → Cell) :
    Trie.get (sparse e f xs) (e x) = f x := by
  classical
  rw [read inj,ite_eq_left p]

theorem perm (e : V → Nat) (f : V → Cell) (inj : ∀ x y, e x = e y → x = y)
    (p : xs.Perm ys) : sparse e f xs = sparse e f ys := by
  induction p with
  | nil => rfl
  | cons _ _ a => rw [sparse,sparse,a]
  | swap x y l =>
    by_cases q : x = y
    · subst y;rfl
    · rw [sparse,sparse,sparse,sparse,Trie.set_comm _ _ _ _ _ (fun r => q (inj _ _ r))]
  | trans _ _ a b => exact a.trans b

theorem same (e : V → Nat) (h : ∀ x ∈ xs, f x = g x) : sparse e f xs = sparse e g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sparse,sparse,h _ List.mem_cons_self,ih (fun y m => h y (List.mem_cons_of_mem _ m))]

theorem edit (inj : ∀ x y, e x = e y → x = y) (u : xs.Nodup) (m : x ∈ xs)
    (v : ∀ y ∈ xs, y ≠ x → f y = g y) :
    Trie.set (sparse e f xs) (e x) (g x) = sparse e g xs := by
  classical
  have p := List.perm_cons_erase m
  rw [perm _ _ inj p,perm e g inj p,sparse,sparse,Trie.set_set]
  rw [same (xs:=xs.erase x) e (f:=f) (g:=g)
    (fun y h => v y (u.mem_erase_iff.mp h).2 (u.mem_erase_iff.mp h).1)]

theorem weight {m B : Nat} (len : ∀ x ∈ xs, e x ≤ m) (lim : ∀ x ∈ xs, (f x).weight ≤ B) :
    (sparse e f xs).weight ≤ xs.length*(2*Trie.depth m+1+B) := by
  induction xs with
  | nil => simp [sparse,Cell.weight]
  | cons x xs ih =>
    rw [sparse,List.length_cons,Nat.succ_mul]
    refine Nat.le_trans (Trie.set_size ..) (Nat.add_le_add
      (ih (fun y h => len y (List.mem_cons_of_mem _ h))
        (fun y h => lim y (List.mem_cons_of_mem _ h))) ?_)
    have : (e x+1).log2 ≤ (m+1).log2 := log_mon (Nat.succ_le_succ (len x List.mem_cons_self))
    have := lim x List.mem_cons_self
    unfold Trie.depth
    omega

theorem marks_eq {L : List (V × Nat)} (h : ∀ v a, (v,a) ∈ L → δ v = a) :
    marks e L = sparse e (fun v => nat (δ v)) (L.map Prod.fst) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨v,a⟩ := p
    rw [marks,List.map_cons,sparse,ih (fun v a m => h v a (List.mem_cons_of_mem _ m))]
    dsimp only;rw [h _ _ List.mem_cons_self]

theorem answers [DecidableEq V] (inj : ∀ x y, e x = e y → x = y)
    (done : Complete P δ (b.solve k).result)
    (un : ((b.solve k).settled.map Prod.fst).Nodup)
    (list : xs.Nodup) (all : ∀ v, v ∈ xs ↔ P.active v) :
    marks e (b.solve k).settled = sparse e (fun v => nat (δ v)) xs := by
  have u : ∀ v a, (v,a) ∈ (b.solve k).settled → P.active v ∧ δ v = a :=
    fun v a m => done.sound v a (writeback_here un (fun _ => none) m)
  rw [marks_eq (δ:=δ) (fun v a m => (u v a m).2)]
  apply perm _ _ inj
  apply perm_of_unique un list
  intro v;rw [all]
  constructor
  · intro h
    obtain ⟨⟨v,a⟩,m,rfl⟩ := List.mem_map.mp h
    exact (u v a m).1
  · intro h
    by_cases m : v ∈ (b.solve k).settled.map Prod.fst
    · exact m
    have r := done.answers v h
    unfold Report.result at r
    rw [writeback_other _ _ m] at r;contradiction

end sparse
end Planar.SCPU
