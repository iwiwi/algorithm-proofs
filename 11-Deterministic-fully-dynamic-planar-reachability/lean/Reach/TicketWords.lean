module
public import Reach.PackingList

@[expose] public section

/-! Lossless word representations for command logs and the short planar labels. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

variable {b : Nat}

theorem key_words (h : n ≤ b) : Fits b 2 (fun _ : Key n => True) :=
  ((finiteWord h).pair (finiteWord h)).sub (fun _ _ => ⟨trivial,trivial⟩)

def tag : Kind → Nat
  | .insert => 0
  | .delete => 1
  | .ask => 2

theorem op_words (h : n+3 ≤ b) : Fits b 3 (fun _ : Op n => True) := by
  have m : Fits b 1 (fun _ : Kind => True) :=
    word tag (fun z _ => by cases z <;> simp only [tag] <;> omega)
      (fun x y _ _ e => by cases x <;> cases y <;> simp_all [tag])
  apply (m.pair (key_words (n:=n) (by omega))).pull (fun o => (o.kind,commandPair o))
  · exact fun _ _ => ⟨trivial,trivial⟩
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ _ _ e; simp_all [commandPair]

theorem ticket_words (h : n+3 ≤ b) : Fits b 4 (small (V:=Fin n)) := by
  apply ((key_words (n:=n) (by omega)).pair ((natWord b).pair (natWord b))).pull
    (fun z => ((z.ray,z.lane),z.first,z.last))
  · rintro x ⟨p,q⟩; have := population n; dsimp only; exact ⟨trivial,by omega,by omega⟩
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ _ _ e; simp_all

abbrev Line (n : Nat) := Fin n × List (Ticket (Fin n))

def lineOK (r : Line n) := items small (12*logScale n) r.2

theorem line_words (h : n+3 ≤ b) : Fits b (1+12*logScale n*5) (lineOK (n:=n)) :=
  ((finiteWord (k:=n) (show n ≤ b by omega)).pair
    ((ticket_words h).list (by omega) _)).sub (fun _ t => ⟨trivial,t⟩)

def decode (R : List (Line n)) : Graph n := fun u v => u ≠ v ∧
  ∃ p ∈ R, ∃ q ∈ R, p.1 = u ∧ q.1 = v ∧ accepts p.2 q.2

def expressible (D : Graph n) :=
  ∃ R : List (Line n), items lineOK (capacity n) R ∧ D = decode R

theorem explain {P : PredV (Fin n)} {f : Fin n → List (Ticket (Fin n))}
    (h : Labeled G P (logScale n) f) (t : size P ≤ capacity n) :
    expressible (signature G P) := by
  obtain ⟨l,z⟩ := listing P
  let g := fun v => (v,f v)
  refine ⟨l.map g,⟨by rw [List.length_map,←z.size_eq]; exact t,?_⟩,?_⟩
  · intro r m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact ⟨h.short u,h.bounded u⟩
  funext x y; apply propext
  constructor
  · rintro ⟨a,b,c,q⟩
    exact ⟨a,g x,List.mem_map_of_mem ((z.2 x).mpr b),g y,List.mem_map_of_mem ((z.2 y).mpr c),
      rfl,rfl,(h.cover _ _ b c q).resolve_left a⟩
  rintro ⟨a,p,u,q,v,rfl,rfl,w⟩
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp u
  obtain ⟨y,c,rfl⟩ := List.mem_map.mp v
  exact ⟨a,(z.2 x).mp b,(z.2 y).mp c,h.sound _ _ w⟩

def sigWords (n : Nat) := capacity n * (1+12*logScale n*5+1)

theorem sig_words (h : n+3 ≤ b) : Fits b (sigWords n) (expressible (n:=n)) :=
  ((line_words h).list (by omega) (capacity n)).rel (fun D L => D = decode L) (fun _ t => t)
    (fun _ _ _ _ _ a b => a.trans b.symm)

theorem explain_at (a : planar G) (s : sequence G (L++K++U)) (h : H.length ≤ radius n) :
    expressible (summary H L K U) :=
  let ⟨_,p⟩ := labels_at a s H
  explain p (terminal_bound s h)

end Reach.Snapshot
