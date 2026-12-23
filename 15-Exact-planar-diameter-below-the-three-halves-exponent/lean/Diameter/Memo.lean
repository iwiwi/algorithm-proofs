module

public import Diameter.Direct
public import Diameter.Intern

@[expose] public section

/-!
# Canonical numbers for relative settlement histories

A single transition is addressed by the previous number, the local
vertex and its distance relative to the first settlement. Positive
numbers carry their full history only in the specification. An indexed
cache entry stores just its minimum bid (or an empty answer).
-/

namespace Diameter.Search.Memo

open Bid

def tag (i : Nat) (x : Bid) := tuple i x.dst x.cost

def number (a : Book) : List Bid → Nat
  | [] => 0
  | x::xs => a.name (tag (number a xs) x)

def Complete (a : Book) : List Bid → Prop
  | [] => True
  | x::xs => Complete a xs ∧ 0 < number a (x::xs)

variable {a b : Book} {xs ys : List Bid} {x y : Bid}

theorem complete_extend (u : a.Extends b) (v : Complete a xs) :
    Complete b xs ∧ number b xs = number a xs := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons x xs ih =>
    obtain ⟨s,e⟩ := ih v.1
    have n : number b (x::xs) = number a (x::xs) := by
      rw [number,e]
      exact u.keep _ v.2
    exact ⟨⟨s,n ▸ v.2⟩,n⟩

theorem number_le (ok : a.Sound) (xs : List Bid) : number a xs ≤ a.size := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons _ _ => exact ok.range _

theorem unique (ok : a.Sound) (u : Complete a xs) (v : Complete a ys)
    (eq : number a xs = number a ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (Nat.ne_of_gt v.2 eq.symm).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (Nat.ne_of_gt u.2 eq).elim
    | cons y ys =>
      have e := ok.injective (tag (number a xs) x) (tag (number a ys) y) u.2 eq
      obtain ⟨h,t,r⟩ := tuple_injective e
      have same := ih u.1 v.1 h
      cases x
      cases y
      simp only at t r
      simp [t,r,same]

structure Cache where
  book : Book
  answers : Trie (Option Bid)

def empty : Cache := ⟨Book.empty,.empty⟩
instance : Inhabited Cache := ⟨empty⟩

def Cache.size (s : Cache) := s.book.size
def Cache.atId (s : Cache) (i : Nat) := (s.answers.key i).out

structure Sound (l : Block) (allowed : List (List Bid)) (s : Cache) : Prop where
  book : s.book.Sound
  record : ∀ j, 0 < j → j ≤ s.size → ∃ xs ∈ allowed, Complete s.book xs ∧
    number s.book xs = j ∧ Bid.Best (Offer l xs) (s.atId j)

variable {l : Block} {allowed : List (List Bid)} {s : Cache} {i j : Nat}

theorem initial (l : Block) (allowed : List (List Bid)) : Sound l allowed empty where
  book := Book.initial
  record j h lim := by change j ≤ 0 at lim; omega

theorem Sound.count (ok : Sound l allowed s) : s.size ≤ allowed.length := by
  have nd := List.nodup_range (n:=s.size)
  have sub : List.range s.size ⊆ allowed.map (fun xs => number s.book xs - 1) := by
    intro i hi
    obtain ⟨xs,m,_,e,_⟩ := ok.record (i+1) (by omega) (List.mem_range.mp hi)
    exact List.mem_map.mpr ⟨xs,m,by rw [e]; omega⟩
  have := nd.length_le_of_subset sub
  simpa using this

theorem Sound.read (ok : Sound l allowed s) (c : Complete s.book xs)
    (pos : 0 < number s.book xs) : Bid.Best (Offer l xs) (s.atId (number s.book xs)) := by
  obtain ⟨ys,_,v,e,w⟩ := ok.record _ pos (number_le ok.book _)
  rw [unique ok.book v c e] at w
  exact w

theorem Sound.retain (ok : Sound l allowed s) (sound : b.Sound) (e : s.book.Extends b)
    (same : b.size = s.size) : Sound l allowed ⟨b,s.answers⟩ where
  book := sound
  record j h lim := by
    obtain ⟨ys,m,v,r,w⟩ := ok.record _ h (same ▸ lim)
    obtain ⟨t,p⟩ := complete_extend e v
    exact ⟨ys,m,t,p.trans r,w⟩

theorem Sound.grow (ok : Sound l allowed s) (sound : b.Sound) (e : s.book.Extends b)
    (size : b.size = s.size+1) (id : j = b.size)
    (m : xs ∈ allowed) (v : Complete b xs) (n : number b xs = j)
    {o : Option Bid} (best : Bid.Best (Offer l xs) o) :
    Sound l allowed ⟨b,(s.answers.put j o).out⟩ where
  book := sound
  record k h lim := by
    change k ≤ b.size at lim
    by_cases same : k = j
    · subst k
      exact ⟨xs,m,v,n,by simpa [Cache.atId] using best⟩
    obtain ⟨ys,m',u,r,w⟩ := ok.record _ h (by omega)
    obtain ⟨t,p⟩ := complete_extend e u
    exact ⟨ys,m',t,p.trans r,by simpa [Cache.atId,Trie.other _ _ same] using w⟩

end Diameter.Search.Memo
