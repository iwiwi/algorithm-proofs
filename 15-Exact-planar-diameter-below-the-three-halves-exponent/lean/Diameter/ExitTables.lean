module

public import Diameter.TerminalNames

@[expose] public section

/-!
# First exits on the actual table overlay

The site need not be outside the piece. When it lies inside, the
inheritance condition makes the site itself an available exit.
-/

namespace Diameter.Tiny

open Meter Columns

variable {V : Type} [Inhabited V] {δ : V → V → Int}
  {G : Graph V} {xs : List (Data V)} {d : Data V}
  {a : Library V} {n B U R t z : Nat} {site : Nat → V} {x : V}

def Data.port (d : Data V) (i : Nat) : V := (read d.ports.toArray i).out

omit [Inhabited V] in
def codes (a : Library V) (d : Data V) : Ports := (d.ports.map a.atPort).toArray

omit [Inhabited V] in
theorem code_size (a : Library V) (d : Data V) : (codes a d).size = d.ports.length := by
  simp [codes]

theorem Data.port_at {i : Nat} (hi : i < d.ports.length) : d.port i = d.ports[i] := by
  simp [port,Meter.read,hi]

theorem Data.member {i : Nat} (hi : i < d.ports.length) : d.port i ∈ d.ports :=
  (Data.port_at hi).symm ▸ List.getElem_mem hi

theorem code_read {i : Nat} (hi : i < d.ports.length) :
    (read (codes a d) i).out = a.atPort (d.port i) := by
  simp [Data.port_at hi,Meter.read,codes,hi]

def locals (d : Data V) (x : V) := array d.ports (d.get x)

variable (A : World G xs) (m : d ∈ xs)
  (ok : Stored xs a n B U (fun x i => δ x (site i)))
  (small : d.Size z t R) (goals : ∀ i, i < n → terminal xs (site i))

include m ok in
theorem modeled (ne : d.ports ≠ []) : Model a.rows (codes a d) n δ d.port site := by
  have pos := List.length_pos_iff.mpr ne
  refine ⟨⟨by rw [code_size];exact pos,?_⟩,?_,?_⟩
  · intro j hj
    rw [code_size] at hj
    rw [key,code_read hj]
    exact ok.range _ ⟨_,m,Data.member hj⟩
  · rw [key,code_read pos]
    exact ok.start _ ⟨_,m,Data.member pos⟩
  intro i hi j hj
  rw [code_size] at hj
  rw [dist,key,Columns.first,code_read hj]
  exact ok.hit _ ⟨_,m,Data.member hj⟩ _ hi

include A m small in
theorem close (a : Library V) (ne : d.ports ≠ []) :
    Close (overlay xs) (codes a d) d.port R := by
  intro j hj
  rw [code_size] at hj
  have u := (A.valid d m).support _ (Data.member (List.length_pos_iff.mpr ne))
  have v := (A.valid d m).support _ (Data.member hj)
  exact ⟨_,_,.one ⟨_,m,u,v,rfl⟩,.one ⟨_,m,v,u,rfl⟩,
    small.bound _ u _ v,small.bound _ v _ u⟩

def piece (A : World G xs) (m : d ∈ xs) (a : Library V) (p : x ∈ d.points)
    (goals : ∀ i, i < n → terminal xs (site i)) :
    Piece (overlay xs) d.graph (codes a d) (locals d x).out x d.port n site where
  region := A.reverseRegion m
  origin := p
  ports y hy := by
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (show y ∈ d.ports from hy)
    exact ⟨j,by rw [code_size];exact hj,(Data.port_at hj).trans e⟩
  real j hj := by rw [code_size] at hj;exact Data.member hj
  localDist j hj := by
    rw [code_size] at hj
    rw [locals,Names.lookup hj,←Data.port_at hj]
    exact (A.valid _ m).price _ p _ ((A.valid _ m).support _ (Data.member hj))
  exterior i hi := by
    by_cases p : site i ∈ d.points
    · exact .inr (A.sides m p (goals _ hi))
    exact .inl p

end Diameter.Tiny
