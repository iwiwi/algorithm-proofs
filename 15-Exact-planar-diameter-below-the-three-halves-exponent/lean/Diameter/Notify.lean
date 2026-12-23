module

public import Diameter.Engine

@[expose] public section

/-!
# Replacing exactly the incident offers

During a visit every handle not yet processed uses the old history.
All other handles use the new history. Include temporarily untouched
handles in the invariant, using locality of relaxation.
-/

namespace Diameter.Search

open Engine Bid

variable {C T : Type} [Inhabited C] [Inhabited T]
  {g : Network} {n h : Nat} {d : Nat → Int} {f : Signal C T}
  {beg : Nat → C → Prop} {bank : Nat → C → Nat} {fee : Nat} {a : Jobs}
  {x : Bid} {xs : List Bid} {s : Engine C T} {js : List Nat} {j : Nat}

namespace Law

variable (L : Law g n h d f beg bank fee)

def Ready (s : Trie C) (h : Nat) (beg : Nat → C → Prop) :=
  ∀ j, j < 2^h → beg j (s.key j).out

def atHandle (x : Bid) (xs : List Bid) (js : List Nat) (j : Nat) :=
  if j ∈ js then xs else x::xs

structure At (L : Law g n h d f beg bank fee) (s : Engine C T) (u : Nat → List Bid) :
    Prop where
  serves : s.queue.Serves h (fun j => Offer (g j) (u j))
  localOK : ∀ j, j < 2^h → L.current j (u j) (s.memo j) (s.slot j)

theorem At.same {u v : Nat → List Bid} (w : L.At s u) (e : ∀ j, u j = v j) :
    L.At s v := (funext e : u = v) ▸ w

theorem initial {c : Trie C} (start : Ready c h beg) : L.At (beginWith c) (fun _ => []) where
  serves := (Tour.start h).change (by simp [Offer])
  localOK j hj := by
    simp only [beginWith,memo,slot,Trie.key_empty]
    exact L.start j hj _ (start _ hj)

theorem before (inc : Indexed g a h n) (w : L.At s (fun _ => xs))
    (hist : History d n (x::xs)) :
    L.At s (atHandle x xs (jobs a x.dst)) := by
  have v := (hist.1.2.2.1 x (by simp)).1
  constructor
  · apply w.serves.change
    intro j y
    rw [atHandle]
    split
    · rfl
    next e => exact (untouched (fun t => e ((inc.index _ v j).mpr t)) xs).symm
  · intro j hj
    rw [atHandle]
    split
    · exact w.localOK _ hj
    next e => exact L.idle _ hj _ _ _ _ (fun t => e ((inc.index _ v j).mpr t)) (w.localOK _ hj)

def notifyFee (h fee : Nat) := fee + 5*(h+1)+3

theorem one (w : L.At s (atHandle x xs (j::js))) (hj : j < 2^h)
    (ne : j ∉ js) (touch : Touch (g j) x.dst) (hist : History d n (x::xs)) :
    let q := update f h x j s
    L.At q.out (atHandle x xs js) ∧
    q.work + wealth bank s.cache (2^h) + 1 ≤
      notifyFee h fee + wealth bank q.out.cache (2^h) := by
  let z := f j (s.memo j) (s.slot j) x
  have old := w.localOK _ hj
  simp only [atHandle,List.mem_cons_self,ite_true] at old
  obtain ⟨fresh,best,cost⟩ := L.step _ hj _ _ _ _ touch hist old
  have eq (i : Nat) (hi : i ≠ j) :
      atHandle x xs (j::js) i = atHandle x xs js i := by simp [atHandle,hi]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply w.serves.update hj
    · simp only [atHandle,ne,ite_false]
      exact best
    intro i hi y
    rw [eq i hi]
  · intro i hi
    dsimp only [update,memo,slot]
    by_cases e : i = j
    · subst i
      simp only [Trie.same,atHandle,ne,ite_false]
      exact fresh
    rw [Trie.other _ _ e,Trie.other _ _ e,←eq _ e]
    exact w.localOK i hi
  · have bal := wealth_put hj bank s.cache z.out.1
    have u := s.cache.key_cost hj
    have v := s.localState.key_cost hj
    have u' := s.cache.put_cost z.out.1 hj
    have v' := s.localState.put_cost z.out.2.1 hj
    dsimp only [update,z,memo,slot,notifyFee] at *
    rw [Tour.put_work]
    omega

theorem many (w : L.At s (atHandle x xs js)) (nd : js.Nodup)
    (locality : ∀ j ∈ js, j < 2^h ∧ Touch (g j) x.dst)
    (hist : History d n (x::xs)) :
    let q := visit f h x js s
    L.At q.out (fun _ => x::xs) ∧
    q.work + wealth bank s.cache (2^h) ≤
      1+notifyFee h fee*js.length + wealth bank q.out.cache (2^h) := by
  induction js generalizing s with
  | nil =>
    simp only [visit,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨w.same L (by simp [atHandle]),Nat.le_refl _⟩
  | cons j js ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨size,touch⟩ := locality j (by simp)
    obtain ⟨fresh,cost⟩ := L.one w size ne touch hist
    obtain ⟨z,price⟩ := ih fresh rest (fun i m => locality i (List.mem_cons_of_mem _ m))
    simp only [visit,Meter.next_out,Meter.next_work,List.length_cons,Nat.mul_succ]
    exact ⟨z,by omega⟩

theorem notify (inc : Indexed g a h n) (w : L.At s (fun _ => xs))
    (hist : History d n (x::xs)) :
    let q := distribute f h a x s
    L.At q.out (fun _ => x::xs) ∧
    q.work + wealth bank s.cache (2^h) ≤
      3+notifyFee h fee*(jobs a x.dst).length+wealth bank q.out.cache (2^h) := by
  have v := (hist.1.2.2.1 x (by simp)).1
  have loc : ∀ j ∈ jobs a x.dst, j < 2^h ∧ Touch (g j) x.dst := by
    intro j m
    have t := (inc.index _ v _).mp m
    obtain ⟨e,hj,_⟩ := t
    exact ⟨inc.cap j e hj,(inc.index _ v _).mp m⟩
  obtain ⟨r,p⟩ := L.many (L.before inc w hist) (inc.once _ v) loc hist
  exact ⟨r,by simp only [distribute,Meter.add_work,Meter.add_out]; omega⟩

end Law
end Diameter.Search
