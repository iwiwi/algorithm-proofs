module

public import RangeMode.SiftTable

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Pass

def scan (z : Pass) (m l r : Mem) (s g : Nat) : List Nat → Acc → Work Acc
  | [], a => ⟨a,8⟩
  | c::cs, a => Work.charge 256 (scan z m l r s g cs (z.add m l r s g c a))

theorem scan_time (z : Pass) (m l r : Mem) (s g : Nat) (cs : List Nat) (a : Acc) :
    (z.scan m l r s g cs a).time = 8+256*cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [scan,Work.charge,ih,List.length_cons]; omega

theorem portion_cons (z : Pass) (f : Mask) (s g c : Nat) (cs : List Nat) :
    z.portionAt f s g (z.p.contents (c::cs)) =
      z.portionAt f s g (z.p.read c) ++ z.portionAt f s g (z.p.contents cs) := by
  simp only [portionAt,trim,Format.contents,List.flatMap_cons,List.filter_append,lift,List.map_append]

theorem scan_ok {z : Pass} {n s g : Nat} {x y : Vec} {m l r : Mem} {cs : List Nat} {a : Acc}
    (h : z.Ready n x y m l r) (hs : s < 2) (hg : g < n)
    (hc : ∀ c ∈ cs, c < z.p.size) (ha : a.OK z.q)
    (hr : Range z.q.n (a.text z.q ++ z.portionAt (check x y) s g (z.p.contents cs))) :
    let v := (z.scan m l r s g cs a).val
    v.OK z.q ∧ v.text z.q = a.text z.q ++ z.portionAt (check x y) s g (z.p.contents cs) := by
  induction cs generalizing a with
  | nil => simpa [scan,Format.contents,portionAt,lift,trim] using ha
  | cons c cs ih =>
    rw [portion_cons,← List.append_assoc] at hr
    obtain ⟨ht,he⟩ := step h hs hg (hc c (by simp)) ha (hr.sub (List.sublist_append_left ..))
    obtain ⟨hu,hv⟩ := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)) ht (by rw [he]; exact hr)
    rw [he,List.append_assoc,← portion_cons] at hv
    exact ⟨hu,hv⟩

def both (z : Pass) (m l r : Mem) (w : Nat → List Nat) (g : Nat) : Work (List Nat) :=
  let left := z.scan m l r 0 (2*g) (w (2*g)) (Acc.blank z.q)
  let right := z.scan m l r 1 (2*g+1) (w (2*g+1)) left.val
  ⟨right.val.finish,48+left.time+right.time⟩

theorem both_time (z : Pass) (m l r : Mem) (w : Nat → List Nat) (g : Nat) :
    (z.both m l r w g).time = 64+256*((w (2*g)).length+(w (2*g+1)).length) := by
  simp only [both,scan_time]; omega

theorem both_ok {z : Pass} {n g : Nat} {x y : Vec} {S : Mask} {m l r : Mem} {w : Nat → List Nat}
    (h : z.Ready (2*n) x y m l r) (hg : g < n)
    (hw : ∀ i < 2*n, z.p.Valid (row z.p.n S i) (w i)) :
    z.q.Valid (row z.q.n (fun i => S i && check x y i) g) (z.both m l r w g).val := by
  have hl : 2*g < 2*n := by omega
  have hr : 2*g+1 < 2*n := by omega
  let f := check x y
  have he : row z.q.n (fun i => S i && check x y i) g =
      (Acc.blank z.q).text z.q ++ z.portionAt f 0 (2*g) (z.p.contents (w (2*g))) ++
      z.portionAt f 1 (2*g+1) (z.p.contents (w (2*g+1))) := by
    rw [z.grow,halves_row,(hw _ hl).2.1,(hw _ hr).2.1,Acc.blank_eq]
    simp [portionAt,lift,trim,portion,f]
  have hh := row_range z.q.n (fun i => S i && check x y i) g
  rw [he] at hh ⊢
  obtain ⟨h₁,h₂⟩ := scan_ok h (by decide : 0 < 2) hl (hw _ hl).1 (Acc.blank_ok z.q)
    (hh.sub (List.sublist_append_left ..))
  rw [← h₂] at hh ⊢
  obtain ⟨h₃,h₄⟩ := scan_ok h (by decide : 1 < 2) hr (hw _ hr).1 h₁ hh
  rw [← h₄]
  exact h₃.finish

end Pass

end RangeMode.Sift
