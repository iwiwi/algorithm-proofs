module
public import Two.Frontier.NameFact

@[expose] public section

namespace Two

open Machine Cell

variable {s l : List Job} {j a b : Job} {u : Request} {n : Nat}

theorem TracesFit.size {us : List Request} (h : TracesFit n s us) : s.length ≤ n := by
  cases us
  · exact h
  · exact h.1

theorem Clean.perm (h : Clean s) (p : s.Perm l) : Clean l :=
  ⟨h.1.perm (p.map Job.id),fun _ m => h.2 _ (p.mem_iff.mpr m)⟩

theorem Clean.nodup (h : Clean s) : s.Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    ((List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp h.1)).imp
      (fun x e => x (congrArg Job.id e)))

theorem Clean.unique (h : Clean s) (x : a ∈ s) (y : b ∈ s)
    (e : a.id = b.id) : a = b := by
  rw [← (known h.1 x).1,e,(known h.1 y).1]

theorem Clean.sub (h : Clean s) (k : l.Sublist s) : Clean l :=
  ⟨h.1.sublist (k.map _),fun _ m => h.2 _ (k.subset m)⟩

theorem Clean.after (h : Clean s) (v : RawLegal s u) : Clean (u.apply s) := by
  cases u with
  | erase _ => exact h.sub List.filter_sublist
  | insert j =>
    refine ⟨List.nodup_cons.mpr ⟨v.1,h.1⟩,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact v.2
    · exact h.2 _ m

theorem Request.apply_perm (u : Request) (e : s.Perm l) :
    (u.apply s).Perm (u.apply l) := by
  cases u with
  | erase i => exact e.filter _
  | insert j => exact .cons j e

theorem RawLegal.perm (v : RawLegal s u) (e : s.Perm l) : RawLegal l u := by
  cases u with
  | erase i => exact (e.map Job.id).mem_iff.mp v
  | insert j => exact ⟨fun m => v.1 ((e.map Job.id).mem_iff.mpr m),v.2⟩

/-- Strict inequalities between all ordered pairs characterize a common
time, including for identical occurrences with two different handles. -/
def Clique (l : List Job) := ∀ i ∈ l, ∀ j ∈ l, i.l < j.r

private def lastStart (l : List Job) := l.foldr (fun a b => max a.l b) 0

private theorem maxStart_low (m : j ∈ l) : j.l ≤ lastStart l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    change j.l ≤ max a.l (lastStart l)
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := ih m; omega

private theorem maxStart_high (h : ∀ i ∈ l, i.l < n) (p : 0 < n) :
    lastStart l < n := by
  induction l with
  | nil => exact p
  | cons a l ih =>
    change max a.l (lastStart l) < n
    exact Nat.max_lt.mpr ⟨h a (.head _),ih (fun i m => h i (.tail _ m))⟩

theorem feasible_cliques (s : List Job) :
    Feasible s ↔ ∀ l, l.Sublist s → Clique l → l.length ≤ 2 := by
  constructor
  · intro good l sub c
    let p := fun i : Job => decide (i.l ≤ lastStart l ∧ lastStart l < i.r)
    have h : l.filter p = l := by
      apply List.filter_eq_self.mpr
      intro i m
      have := c i m i m
      exact decide_eq_true ⟨maxStart_low m,maxStart_high (fun j u => c j u i m) (by omega)⟩
    have r := good (lastStart l)
    rw [depth,List.countP_eq_length_filter] at r
    exact Nat.le_trans (Nat.le_of_eq (congrArg List.length h.symm))
      (Nat.le_trans (sub.filter p).length_le r)
  · intro g t
    rw [depth,List.countP_eq_length_filter]
    apply g _ List.filter_sublist
    intro i mi j mj
    have a := of_decide_eq_true (List.mem_filter.mp mi).2
    have b := of_decide_eq_true (List.mem_filter.mp mj).2
    exact Nat.lt_of_le_of_lt a.1 b.2

variable {f : Job → Job}

/-- Labels only have to preserve start-before-finish tests. -/
def SameTests (s : List Job) (f : Job → Job) :=
  ∀ i ∈ s, ∀ j ∈ s, (f i).l < (f j).r ↔ i.l < j.r

theorem SameTests.feasible (h : SameTests s f) (sub : l.Sublist s) :
    Feasible (l.map f) ↔ Feasible l := by
  rw [feasible_cliques,feasible_cliques]
  constructor
  · intro g q m c
    have a : Clique (q.map f) := by
      intro i mi j mj
      obtain ⟨x,u,rfl⟩ := List.mem_map.mp mi
      obtain ⟨y,v,rfl⟩ := List.mem_map.mp mj
      exact (h x (sub.subset (m.subset u)) y (sub.subset (m.subset v))).mpr (c x u y v)
    simpa using g _ (m.map f) a
  · intro g q m c
    obtain ⟨t,k,rfl⟩ := List.sublist_map_iff.mp m
    rw [List.length_map]
    apply g t k
    intro x u y v
    exact (h x (sub.subset (k.subset u)) y (sub.subset (k.subset v))).mp
      (c _ (List.mem_map_of_mem u) _ (List.mem_map_of_mem v))

theorem SameTests.maximum (h : SameTests s f) (a : Maximum (s.map f) n) :
    Maximum s n := by
  obtain ⟨⟨t,m,c,k⟩,u⟩ := a
  obtain ⟨w,b,rfl⟩ := List.sublist_map_iff.mp m
  refine ⟨⟨w,b,(h.feasible b).mp c,by simpa using k⟩,?_⟩
  intro l sub g
  simpa using u _ (sub.map f) ((h.feasible sub).mpr g)

end Two
