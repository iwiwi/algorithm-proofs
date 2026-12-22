module

public import RangeMode.SiftRows

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

/-- Whole output pieces and one partial piece. In the online loop
the completed pieces are appended to a contiguous buffer. -/
structure Acc where
  full : List Nat
  last : Nat

namespace Acc

def blank (p : Format) : Acc := ⟨[],p.code []⟩
def join (a b : Acc) : Acc := ⟨a.full ++ b.full,b.last⟩
def finish (a : Acc) := a.full ++ [a.last]

def text (a : Acc) (p : Format) := p.contents a.full ++ p.read a.last

structure OK (p : Format) (a : Acc) : Prop where
  full : ∀ c ∈ a.full, c < p.size
  last : a.last < p.size
  small : (p.read a.last).length < p.a
  count : (p.contents a.full).length = a.full.length*p.a

theorem blank_ok (p : Format) : (blank p).OK p := by
  refine ⟨by simp [blank],p.empty_lt,?_,(Nat.zero_mul _).symm⟩
  rw [Format.read_len]; simp only [blank,p.len_code,List.length_nil]; exact p.ha

theorem blank_eq (p : Format) : (blank p).text p = [] := by
  change []++p.read (p.code []) = []
  rw [Format.decode (xs := []) (p := p) (Nat.zero_le p.a) (by simp [Range])]; rfl

theorem OK.join {p : Format} {a b : Acc} (ha : a.OK p) (hb : b.OK p) :
    (a.join b).OK p := by
  refine ⟨?_,hb.last,hb.small,?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (ha.full c) (hb.full c)
  · change (p.contents (a.full++b.full)).length = (a.full++b.full).length*p.a
    rw [show p.contents (a.full++b.full) = p.contents a.full ++ p.contents b.full
      from List.flatMap_append,List.length_append,List.length_append,ha.count,hb.count,Nat.add_mul]

theorem join_text (a b : Acc) (p : Format) :
    (a.join b).text p = p.contents a.full ++ b.text p := by
  simp only [join,text,Format.contents,List.flatMap_append,List.append_assoc]

theorem OK.finish {p : Format} {a : Acc} (h : a.OK p) : p.Valid (a.text p) a.finish := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hf | ht
    · exact h.full _ hf
    · rw [List.mem_singleton.mp ht]; exact h.last
  · simp [Acc.finish,text,Format.contents]
  · rw [Acc.finish,List.length_append,List.length_singleton,Nat.succ_mul,text,
      List.length_append,h.count]; omega

/-- Offline transition used to generate the finite table. -/
def fill (p : Format) : Nat → List Nat → Acc
  | 0, xs => ⟨[],p.code xs⟩
  | n+1, xs =>
    if xs.length < p.a then ⟨[],p.code xs⟩
    else
      let tail := fill p n (xs.drop p.a)
      ⟨p.code (xs.take p.a)::tail.full,tail.last⟩

theorem short {p : Format} {xs : List Nat} (h : Range p.n xs) (he : xs.length < p.a) :
    (Acc.mk [] (p.code xs)).OK p ∧ (Acc.mk [] (p.code xs)).text p = xs := by
  have hh := Format.decode (Nat.le_of_lt he) h
  exact ⟨⟨by simp,Format.code_lt (Nat.le_of_lt he),by dsimp only; rwa [hh],(Nat.zero_mul _).symm⟩,by
    change []++p.read (p.code xs) = xs; rw [hh,List.nil_append]⟩

theorem fill_ok {p : Format} {xs : List Nat} {k : Nat} (h : Range p.n xs)
    (he : xs.length < (k+1)*p.a) :
    (fill p k xs).OK p ∧ (fill p k xs).text p = xs ∧ (fill p k xs).full.length ≤ k := by
  induction k generalizing xs with
  | zero =>
    rw [Nat.one_mul] at he
    exact ⟨(short h he).1,(short h he).2,Nat.le_refl _⟩
  | succ k ih =>
    rw [fill]; split
    · rename_i hs
      exact ⟨(short h hs).1,(short h hs).2,Nat.zero_le _⟩
    · rename_i hs
      have hl : (xs.take p.a).length = p.a := by rw [List.length_take]; omega
      have hd := Format.decode (Nat.le_of_eq hl) (h.take _)
      rw [Nat.succ_mul] at he
      obtain ⟨hu,hx,hk⟩ := ih (h.drop p.a) (by rw [List.length_drop]; omega)
      refine ⟨⟨?_,hu.last,hu.small,?_⟩,?_,Nat.succ_le_succ hk⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hv
        · exact Format.code_lt (Nat.le_of_eq hl)
        · exact hu.full c hv
      · have hc := hu.count
        simp only [Format.contents,List.flatMap_cons,List.length_append,hd,hl,List.length_cons,
          Nat.succ_mul] at hc ⊢
        omega
      · simp only [text,Format.contents,List.flatMap_cons,hd,List.append_assoc] at hx ⊢
        rw [hx,List.take_append_drop]

end Acc

end RangeMode.Sift
