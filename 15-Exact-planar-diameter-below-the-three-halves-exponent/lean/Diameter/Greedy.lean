module

public import Diameter.DartTable

@[expose] public section

namespace Diameter.Cluster

variable {D F : Type} {P : Ports D} {orig xs ys ts : List (Row D F)}
    {x y : Row D F} {k : Nat} {o d : D} {t : Owners D F}

def Allowed (P : Ports D) (xs : List (Row D F)) :=
  Bounded xs ∧ (darts xs).Nodup ∧ (∀ x ∈ xs, x.rim ≠ []) ∧
  (∀ x ∈ xs, ∀ d ∈ x.rim, x.rim.length ≤ 2 → P.rev d ∉ x.rim)

def Sources (xs : List (Row D F)) (ds : List D) :=
  ∀ x ∈ xs, ∀ d ∈ x.rim, d ∈ ds → propose x = some d

theorem allowed (p : Proper P k) (b : Valid P o (xs++ts)) : Allowed P xs :=
  ⟨fun x m => b.bound x (List.mem_append_left _ m),
    (List.nodup_append.mp (darts_append xs ts ▸ b.unique)).1,
    fun _ m => b.isolate.nonempty (List.mem_append_left _ m),
    fun _ m _ dm le => b.isolate.no_loop p (List.mem_append_left _ m) le dm⟩

theorem sources (u : (darts xs).Nodup) : Sources xs (proposals xs) := by
  intro x m d e l
  obtain ⟨y,n,h⟩ := List.mem_filterMap.mp l
  obtain ⟨a,_⟩ := proposal_mem h
  rw [one_owner u m n e a]
  exact h

theorem Allowed.tail (g : Allowed P xs) (e : xs.Perm (x::y::ys)) : Allowed P ys := by
  have sub : ys ⊆ xs := fun _ h => e.mem_iff.mpr (.tail _ (.tail _ h))
  have nod : (darts (x::y::ys)).Nodup := (e.flatMap_right Row.rim).nodup_iff.mp g.2.1
  exact ⟨fun _ h => g.1 _ (sub h),(unique_tail (unique_tail nod).2.1).2.1,
    fun _ h => g.2.2.1 _ (sub h),fun _ h => g.2.2.2 _ (sub h)⟩

structure Pairs (P : Ports D) (ds : List D) (xs zs : List (Row D F))
    (result : Owners D F) : Prop where
  parts : ∃ used rest, xs.Perm (used++rest) ∧ Batch P used zs ∧ Stored P result rest ∧
    (∀ d ∈ ds, d ∈ darts rest → P.rev d ∉ darts rest)

variable [DecidableEq D]

def fuse (P : Ports D) (d : D) (x y : Row D F) : Row D F :=
  ⟨x.rim.tail ++ y.rim.erase (P.rev d),.branch x.rim x.plan y.plan⟩

/-- Each oriented dart is proposed at most once. Look up both owners
and reserve both complete incidence lists on a successful proposal. -/
def scan (P : Ports D) : List D → Owners D F → Meter (List (Row D F) × Owners D F)
  | [], t => ⟨([],t),1⟩
  | d::ds, t =>
    let a := Owners.see P t d
    let b := Owners.see P t (P.rev d)
    let result : Meter (List (Row D F) × Owners D F) := match a.out,b.out with
      | some x, some y =>
        let u := label P none x.rim t
        let v := label P none y.rim u.out
        let r := scan P ds v.out
        ⟨(fuse P d x y::r.out.1,r.out.2),u.work+v.work+r.work+7⟩
      | _,_ => scan P ds t
    result.add (a.work+b.work+1)

theorem find_distinct (good : Allowed P xs) (active : Stored P t xs)
    (m : ∀ z ∈ xs, d ∈ z.rim → propose z = some d) (one : (Owners.see P t d).out = some x)
    (two : (Owners.see P t (P.rev d)).out = some y) :
    (∃ ys, xs.Perm (x::y::ys)) ∧ Fuse P x y (fuse P d x y) := by
  obtain ⟨xmem,dx⟩ := (active _ _).mp one
  obtain ⟨ymem,dy⟩ := (active _ _).mp two
  have head := m _ xmem dx
  have size := (proposal_mem head).2
  have ne : y ≠ x := fun e => good.2.2.2 _ xmem _ dx size (e ▸ dy)
  constructor
  · classical
    have unique := row_nodup good.2.1 good.2.2.1
    have rest := unique.mem_erase_iff.mpr ⟨ne,ymem⟩
    exact ⟨_,(List.perm_cons_erase xmem).trans (.cons _ (List.perm_cons_erase rest))⟩
  have front : x.rim = d::x.rim.tail := by
    rw [propose,ite_eq_left size] at head
    cases e : x.rim with
    | nil => simp [e] at dx
    | cons a ds => rw [e] at head; simp at head; simp [head]
  exact ⟨size,⟨_,_,_,front,List.perm_cons_erase dy,rfl⟩,rfl⟩

end Diameter.Cluster
