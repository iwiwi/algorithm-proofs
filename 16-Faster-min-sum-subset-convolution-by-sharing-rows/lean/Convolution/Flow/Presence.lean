module

public import Convolution.Flow.Evaluates

@[expose] public section
set_option autoImplicit false

/-! Counting live nodes of the trie, including intermediate prefixes.
Inserting an already represented path makes no additional live nodes. -/

namespace MSSC.Flow
open Datum

def nodes : Datum → Nat
  | .node _ l r => nodes l + nodes r + 1
  | _ => 0

def present : List Bool → Datum → Bool
  | [], .node _ _ _ => true
  | false::s, .node _ l _ => present s l
  | true::s, .node _ _ r => present s r
  | _, _ => false

theorem forward (d v t : Datum) (p q : List Bool) (h : present q t) :
    present q (put d v p t) := by
  induction p generalizing t q with
  | nil =>
    cases t <;> cases q with
    | nil => rfl
    | cons x s => cases x <;> first | exact h | cases h
  | cons a p ih =>
    cases t <;> cases q with
    | nil => cases a <;> rfl
    | cons x s =>
      cases x <;> cases a <;> first | exact h | cases h | exact ih _ _ h

theorem marked (d v t : Datum) (p : List Bool) : present p (put d v p t) := by
  induction p generalizing t with
  | nil => rfl
  | cons a p ih => cases a <;> exact ih _

theorem same (d v t : Datum) (p : List Bool) (h : present p t) :
    nodes (put d v p t) = nodes t := by
  induction p generalizing t with
  | nil => cases t <;> first | rfl | cases h
  | cons a p ih =>
    cases t <;> cases a <;> simp only [present] at h <;> try cases h
    all_goals simp [put,nodes,left,right,ih _ h]

theorem increase (d v t : Datum) (p : List Bool) :
    nodes (put d v p t) ≤ nodes t + p.length + 1 := by
  have hv (u : Datum) : nodes u.left + nodes u.right ≤ nodes u := by
    cases u <;> simp [left,right,nodes]
  induction p generalizing t with
  | nil => simpa only [put,nodes,List.length_nil,Nat.add_zero] using Nat.add_le_add_right (hv t) 1
  | cons a p ih =>
    have := hv t
    have hl := ih t.left
    have hr := ih t.right
    cases a <;> simp only [put,nodes,List.length_cons] <;> omega

def seen (t : Datum) (ks : List Datum) :=
  (ks.filter (fun k => present (k.path []) t)).length

theorem progress (d v t : Datum) (p : List Bool) (ks : List Datum) :
    seen t ks ≤ seen (put d v p t) ks := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have h := forward d v t p (k.path [])
    unfold seen at *
    simp only [List.filter_cons]
    split <;> split <;> simp_all <;> omega

theorem advance (d v t k : Datum) {ks : List Datum} (hk : k ∈ ks)
    (h : ¬ present (k.path []) t) :
    seen t ks < seen (put d v (k.path []) t) ks := by
  induction ks with
  | nil => cases hk
  | cons e ks ih =>
    rcases List.mem_cons.mp hk with rfl|hk
    · have := progress d v t (k.path []) ks
      unfold seen at *
      simp [marked,h]
      omega
    · have hi := ih hk
      have he := forward d v t (k.path []) (e.path [])
      unfold seen at *
      simp only [List.filter_cons]
      split <;> split <;> simp_all <;> omega

theorem key_width (p : Datum) : p.fst.width ≤ p.width ∧ p.snd.width ≤ p.width := by
  cases p <;> simp [fst,snd,width,bits] <;> omega

theorem node_bound (l ks : List Datum) (w : Nat)
    (hc : ∀ z ∈ l, z.fst ∈ ks) (hw : ∀ z ∈ l, z.width ≤ w) :
    nodes (l.foldr (insert true) .nil) ≤ ks.length * (5*w+1) := by
  suffices h : nodes (l.foldr (insert true) .nil) ≤
      seen (l.foldr (insert true) .nil) ks * (5*w+1) from
    Nat.le_trans h (Nat.mul_le_mul_right _ (List.length_filter_le ..))
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    have hi := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
      (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    let t := l.foldr (insert true) nil
    have h := Nat.le_trans (key_width p).1 (hw p (by simp))
    have hl := path_length p.fst []
    rw [List.length_nil] at hl
    rw [List.foldr_cons,Datum.insert]
    let v := signed (p.snd.integer + (find (signed 0) (p.fst.path []) t).integer)
    change nodes (put (signed 0) v (p.fst.path []) t) ≤ seen (put (signed 0) v (p.fst.path []) t) ks * (5*w+1)
    by_cases hp : present (p.fst.path []) t
    · rw [same _ _ _ _ hp]
      exact Nat.le_trans hi (Nat.mul_le_mul_right _ (progress ..))
    · have he := Nat.mul_le_mul_right (5*w+1) (advance (signed 0) v t _ (hc p (by simp)) hp)
      rw [Nat.succ_mul] at he
      apply Nat.le_trans (increase ..)
      apply Nat.le_trans _ he
      change nodes t ≤ seen t ks * (5*w+1) at hi
      omega

end MSSC.Flow
