module

public import Diameter.Short.Dictionary

@[expose] public section

/-!
# Paying for each new string exactly once
-/

namespace Diameter.Short

open Planar.QCircuit Envelope Meter Names

variable {X C : Type} {n m d e u k r : Nat}
  {f : X → Nat → Int} {a : Indexing X C} {xs : List (X × C)} {x : X}

def splice (xs : List (X × C)) (i : Nat) (y : X × C) :=
  xs.take i ++ y :: xs.drop i

theorem splice_mem (i : Nat) (y z : X × C) :
    z ∈ splice xs i y ↔ z = y ∨ z ∈ xs := by
  have e : z ∈ xs.take i ∨ z ∈ xs.drop i ↔ z ∈ xs := by
    rw [←List.mem_append,List.take_append_drop]
  rw [splice,List.mem_append,List.mem_cons,←e]
  exact or_left_comm

theorem splice_len (i : Nat) (y : X × C) :
    (splice xs i y).length = xs.length+1 := by simp [splice];omega

def update (a : Indexing X C) (x : X) (xs : List (X × C)) : Meter (List (X × C)) :=
  let j := seek a xs x
  let test := agrees a xs x j.out
  if test.out then ⟨xs,j.work+test.work+1⟩ else
    let y := a.make x
    ⟨splice xs j.out (x,y.out),j.work+test.work+1+y.work+4⟩

def scan (a : Indexing X C) : List X → Meter (List (X × C))
  | [] => ⟨[],1⟩
  | x::ys =>
    let z := scan a ys
    (update a x z.out).add (z.work+1)

def Found (f : X → Nat → Int) (m : Nat) (xs : List (X × C)) (x : X) :=
  ∃ y ∈ xs, Lex (delta f) m 0 y.1 x ∧ Lex (delta f) m 0 x y.1

variable (v : Valid a f m d e u) (o : Sorted a f m xs) (cap : xs.length < 2^k)
include v o cap in
theorem insert_order (no : (agrees a xs x (seek a xs x).out).out ≠ true) :
    Sorted a f m (splice xs (seek a xs x).out (x,(a.make x).out)) := by
  let j := (seek a xs x).out
  obtain ⟨bound,p,_⟩ := seek_spec v o cap x
  have b : j ≤ xs.length := bound
  have noBack := mt (same_spec (k:=k) v o x j b).1.mpr no
  have first (y) (mem : y ∈ xs.take j) :
      Before f m y (x,(a.make x).out) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_take]
    rw [List.length_take] at hi
    have fit : i < xs.length := by omega
    have less : i < j := by omega
    refine ⟨(p i fit).mpr less,?_⟩
    intro rev
    have pos : 0 < j := by omega
    by_cases l : i = j-1
    · subst i
      exact noBack ⟨pos,rev⟩
    have rel := List.pairwise_iff_getElem.mp o.order i (j-1) fit (by omega) (by omega)
    exact rel.2 (((p (j-1) (by omega)).mpr (show j-1 < j by omega)).trans rev)
  have last (y) (mem : y ∈ xs.drop j) :
      Before f m (x,(a.make x).out) y := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_drop]
    rw [List.length_drop] at hi
    have fit : j+i < xs.length := by omega
    have fail := mt (p (j+i) fit).mp (show ¬j+i < j by omega)
    exact ⟨(Lex.total ..).resolve_right fail,fail⟩
  refine ⟨?_,List.pairwise_append.mpr
    ⟨o.order.take,List.pairwise_cons.mpr ⟨last,o.order.drop⟩,?_⟩⟩
  · intro y hy
    rcases (splice_mem ..).mp hy with e|mem
    · rw [e]
    exact o.stored _ mem
  intro y my z mz
  rcases List.mem_cons.mp mz with eq|later
  · subst z;exact first y my
  exact (List.pairwise_append.mp
    (show (xs.take j ++ xs.drop j).Pairwise (Before f m) by
      rw [List.take_append_drop];exact o.order)).2.2 y my z later

def visitFee (d k : Nat) := query d k+(d+2)+2

include v o cap in
theorem update_spec (x : X) :
    let z := update a x xs
    Sorted a f m z.out ∧ xs ⊆ z.out ∧ Found f m z.out x ∧
      z.work+xs.length*(u+4)+1 ≤ visitFee d k + z.out.length*(u+4) ∧
      z.out.length ≤ xs.length+1 := by
  obtain ⟨bound,p,w⟩ := seek_spec v o cap x
  obtain ⟨cond,fee⟩ := same_spec (k:=k) v o x _ bound
  unfold update
  dsimp only
  split
  next yes =>
    obtain ⟨pos,back⟩ := cond.mp yes
    have low : (seek a xs x).out-1 < xs.length := by omega
    exact ⟨o,List.Subset.refl _,⟨_,List.getElem_mem low,(p _ low).mpr (by omega),back⟩,
      by unfold visitFee;dsimp only;omega,by simp⟩
  next no =>
    refine ⟨insert_order v o cap no,fun {z} mem => (splice_mem ..).mpr (.inr mem),
      ⟨(x,(a.make x).out),(splice_mem ..).mpr (.inl rfl),Lex.self _ _ _ x,Lex.self _ _ _ x⟩,?_⟩
    dsimp only
    rw [splice_len,Nat.succ_mul]
    have := v.make x
    unfold visitFee
    omega

include v in
theorem scan_spec {ys : List X} (fit : ys.length < 2^k) :
    let z := scan a ys
    Sorted a f m z.out ∧ (∀ x ∈ ys, Found f m z.out x) ∧
      z.work ≤ 1+ys.length*visitFee d k + z.out.length*(u+4) ∧
      z.out.length ≤ ys.length := by
  induction ys with
  | nil => simp [scan]; exact ⟨by simp,by simp⟩
  | cons y ys ih =>
    rw [List.length_cons] at fit
    obtain ⟨old,covers,bill,b⟩ := ih (by omega)
    obtain ⟨ok,sub,yin,t,sz⟩ := update_spec v old (k:=k) (by omega) y
    refine ⟨ok,?_,?_,Nat.le_trans sz (Nat.succ_le_succ b)⟩
    · intro x mx
      rcases List.mem_cons.mp mx with eq|mem
      · subst x;exact yin
      obtain ⟨z,hz,g⟩ := covers _ mem
      exact ⟨z,sub hz,g⟩
    simp only [scan,add_work,add_out,List.length_cons,Nat.succ_mul]
    omega

include o in
theorem separate :
    (xs.map Prod.fst).Pairwise (fun x y => ∃ i, i < m ∧ delta f x i ≠ delta f y i) := by
  rw [List.pairwise_map]
  apply o.order.imp
  intro i j rel
  obtain ⟨t,ht,ne⟩ := Lex.differs rel.2
  exact ⟨t,ht,Ne.symm ne⟩

end Diameter.Short
