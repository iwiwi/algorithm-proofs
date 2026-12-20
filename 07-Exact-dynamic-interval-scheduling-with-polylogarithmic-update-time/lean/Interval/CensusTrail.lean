module

public import Interval.CensusCovered

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Storage (after entry)

variable {x : Config τ .finished} {m : Nat} {ts us : List (Tree τ)}

/-- An allocation order, newest first. Every child of every spatial
record is represented by an older record. -/
inductive Wired : List (Tree τ) → Prop
  | nil : Wired []
  | cons {t xs} : linked xs t → Wired xs → Wired (t::xs)

theorem linked.more {t : Tree τ} (h : linked ts t) (sub : ts ⊆ us) :
    linked us t := by
  cases t with
  | empty => contradiction
  | node => exact List.Subset.trans h sub

theorem Wired.add (v : Wired ts) (p : ∀ t ∈ us, linked ts t) :
    Wired (us ++ ts) := by
  induction us with
  | nil => exact v
  | cons a us ih =>
    exact .cons ((p _ List.mem_cons_self).more (List.subset_append_right ..))
      (ih (fun _ h => p _ (List.mem_cons_of_mem _ h)))

theorem Wired.load (v : Wired ts) (t : Tree τ) : Wired (spatial t ++ ts) := by
  induction t generalizing ts with
  | empty => exact v
  | node n a l r il ir =>
    rw [spatial,List.cons_append]
    refine .cons ?_ ?_
    · exact List.subset_append_left ..
    · rw [List.append_assoc]; exact il (ir v)

/-- This table is an observer. It does not add a dictionary operation
to the machine. Duplicate record occurrences are charged separately. -/
structure Backed (x : Config τ .finished) (m : Nat) (ts : List (Tree τ)) : Prop where
  ready : Sound (atStep x).roles
  order : Wired ts
  present : rows (atStep x).forest ⊆ ts
  fits : ts.length+(pool (atStep x).roles).length ≤ m

structure Extension (x : Config τ .finished) (ts us : List (Tree τ)) : Prop where
  edit : let p := atStep x
         let q := atStep (next (program τ) x)
         ∃ z, us = z ++ ts ∧ (∀ t ∈ z, linked (rows p.forest) t) ∧
           rows q.forest ⊆ z ++ rows p.forest ∧
           z.length+(pool q.roles).length ≤ (pool p.roles).length+Host.fresh x ∧
           Rewrite (pool p.roles) (pool q.roles) z.length

theorem Backed.next (v : Backed x m ts) (a : Extension x ts us) :
    Backed (Engine.next (program τ) x) (m+Host.fresh x) us := by
  obtain ⟨ok,o,sub,size⟩ := v
  obtain ⟨z,rfl,p,h,l,_⟩ := a.edit
  refine ⟨?_,o.add (fun _ e => (p _ e).more sub),?_,?_⟩
  · simpa using (step x).loans [] (by simpa using ok)
  · exact fun _ e => (List.mem_append.mp (h e)).elim
      (fun i => List.mem_append.mpr (.inl i)) (fun i => List.mem_append.mpr (.inr (sub i)))
  · rw [List.length_append]; omega

theorem start_table (w : Params) (a : Engine.Action τ) :
    Backed (entry w a) a.prior (rows (atStep (entry w a)).forest) := by
  refine ⟨(first w a).loans,?_,List.Subset.refl _,?_⟩
  · cases a with
    | start => exact .nil
    | edit s e =>
      change Wired (rows [s.ctl.tree])
      exact Wired.load Wired.nil _
  · cases a with
    | start => exact Nat.le_refl _
    | edit s e =>
      change (rows [s.ctl.tree]).length+(pool [.own s.ctl.slots]).length ≤ Phys.host s.ctl
      simp [rows,spatial_size,pool,keep,cell_size,Phys.host]

structure Trail (x : Config τ .finished) (m : Nat) (h : Nat → List (Tree τ)) : Prop where
  initial : h 0 = rows (atStep x).forest
  follows : ∀ i, Extension (after x i) (h i) (h (i+1))
  backed : ∀ i, Backed (after x i) (m+Host.made x i) (h i)

theorem trail (w : Params) (a : Engine.Action τ) :
    ∃ h, Trail (entry w a) a.prior h := by
  let x := entry w a
  have possible (i : Nat) := (step (after x i)).edit
  let z := fun i => Classical.choose (possible i)
  let h : Nat → List (Tree τ) := Nat.rec (rows (atStep x).forest) (fun i ts => z i ++ ts)
  have ext (i : Nat) : Extension (after x i) (h i) (h (i+1)) :=
    ⟨z i,rfl,Classical.choose_spec (possible i)⟩
  refine ⟨h,rfl,ext,?_⟩
  intro i
  induction i with
  | zero => exact start_table w a
  | succ i ih =>
    rw [Host.made,← Nat.add_assoc]
    exact ih.next (ext i)

end Census
end Engine
end Interval.Live
