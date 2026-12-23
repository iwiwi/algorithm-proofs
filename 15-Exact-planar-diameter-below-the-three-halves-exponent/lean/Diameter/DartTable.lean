module

public import Diameter.Matching

@[expose] public section

/-!
# The dart-owner dictionary

Use a persistent binary trie of row references. Removing two rows
during a pass clears at most five entries. No plan is copied.
-/

namespace Diameter.Cluster

abbrev Owners (D F : Type) := Trie (Option (Row D F))

variable {D F : Type} {P : Ports D} {xs ys : List (Row D F)} {x y : Row D F}
  {t : Owners D F} {k : Nat} {d : D}

def Owners.see (P : Ports D) (t : Owners D F) (d : D) := t.key (P.key d)

def Stored (P : Ports D) (t : Owners D F) (xs : List (Row D F)) :=
  ∀ d x, (Owners.see P t d).out = some x ↔ x ∈ xs ∧ d ∈ x.rim

def label (P : Ports D) (val : Option (Row D F)) : List D → Owners D F → Meter (Owners D F)
  | [], t => ⟨t,1⟩
  | d::ds, t => (t.put (P.key d) val).next (label P val ds)

def index (P : Ports D) : List (Row D F) → Meter (Owners D F)
  | [] => ⟨.empty,1⟩
  | x::xs => (index P xs).next (label P (some x) x.rim)

theorem label_cost (p : Proper P k) (val : Option (Row D F)) (ds : List D) (t : Owners D F) :
    (label P val ds t).work ≤ 1+ds.length*(k+2) := by
  induction ds generalizing t with
  | nil => simp [label]
  | cons d ds ih =>
    have := t.put_cost val (p.size d)
    have := ih (t.put (P.key d) val).out
    simp only [label,Meter.next_work,List.length_cons,Nat.succ_mul ds.length]
    omega

theorem label_lookup (p : Proper P k) (val : Option (Row D F)) (ds : List D)
    (t : Owners D F) (d : D) :
    (d ∈ ds → (Owners.see P (label P val ds t).out d).out = val) ∧
    (d ∉ ds → (Owners.see P (label P val ds t).out d).out = (Owners.see P t d).out) := by
  induction ds generalizing t with
  | nil => exact ⟨by simp,fun _ => rfl⟩
  | cons e ds ih =>
    obtain ⟨hit,miss⟩ := ih (t.put (P.key e) val).out
    simp only [label,Meter.next_out,List.mem_cons]
    constructor
    · rintro (eq|mem)
      · by_cases m : d ∈ ds
        · exact hit m
        rw [miss m,eq,Owners.see,Trie.same]
      exact hit mem
    intro no
    rw [miss (fun h => no (.inr h)),Owners.see,Owners.see,Trie.other]
    exact fun e => no (.inl (p.one _ _ e))

theorem index_stored (p : Proper P k) (u : (darts xs).Nodup) :
    Stored P (index P xs).out xs := by
  induction xs with
  | nil =>
    intro d x
    simp only [Owners.see,index,Trie.key_empty]
    exact iff_of_false (by change (none : Option (Row D F)) ≠ some x; simp) (by simp)
  | cons y xs ih =>
    obtain ⟨_,un,gap⟩ := unique_tail u
    intro d x
    simp only [index,Meter.next_out]
    obtain ⟨hit,miss⟩ := label_lookup p (some y) y.rim (index P xs).out d
    by_cases m : d ∈ y.rim
    · rw [hit m,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨.head _,m⟩
      rintro ⟨mem,hd⟩
      rcases List.mem_cons.mp mem with rfl|m'
      · rfl
      exact (gap d m (mem_darts.mpr ⟨_,m',hd⟩)).elim
    rw [miss m,ih un]
    exact ⟨fun e => ⟨.tail _ e.1,e.2⟩,fun ⟨h,b⟩ =>
      ⟨(List.mem_cons.mp h).resolve_left (fun e => m (e ▸ b)),b⟩⟩

theorem index_cost (p : Proper P k) (bound : Bounded xs) :
    (index P xs).work ≤ 1+xs.length*(3*k+8) := by
  induction xs with
  | nil => simp [index]
  | cons y xs ih =>
    have := ih (fun x m => bound _ (.tail _ m))
    have := label_cost p (some y) y.rim (index P xs).out
    have := Nat.mul_le_mul_right (k+2) (bound _ (.head _))
    simp only [index,Meter.next_work,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem Stored.perm (s : Stored P t xs) (e : xs.Perm ys) : Stored P t ys := by
  intro d x
  rw [s,e.mem_iff]

theorem Stored.off (s : Stored P t xs) (e : (Owners.see P t d).out = none) :
    d ∉ darts xs := by
  intro m
  obtain ⟨x,xs,hit⟩ := mem_darts.mp m
  have h := (s d x).mpr ⟨xs,hit⟩
  rw [e] at h
  contradiction

theorem Stored.remove (p : Proper P k) (s : Stored P t (x::xs))
    (u : (darts (x::xs)).Nodup) : Stored P (label P none x.rim t).out xs := by
  intro d y
  obtain ⟨hit,miss⟩ := label_lookup p none x.rim t d
  have gap := (unique_tail u).2.2
  by_cases m : d ∈ x.rim
  · rw [hit m]
    exact iff_of_false (by simp) (fun h => gap _ m (mem_darts.mpr ⟨_,h.1,h.2⟩))
  rw [miss m,s]
  exact ⟨fun ⟨h,b⟩ => ⟨(List.mem_cons.mp h).resolve_left (fun e => m (e ▸ b)),b⟩,
    fun e => ⟨.tail _ e.1,e.2⟩⟩

end Diameter.Cluster
