module
public import Two.Frontier.Navigate

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {c : I → Zone}
  {m : I → Nat} {x : I → Cell}

def Work.fromContext (v : Work δ D m x) (e : J → I)
    (r : Fast δ E (fun j => D.input (e j))) (b : Poly E (fun j => D.size (e j))) :
    Work δ E (fun j => m (e j)) (fun j => x (e j)) := by
  exact v.adapt e r b

def Nav.spot (v : Nav δ D c) (h : ∀ i, (c i).h=0) :
    Spot δ D (fun i => (c i).P) (fun i => (c i).jobs) := by
  refine ⟨fun i => (v.ok i).legal,fun i => (v.ok i).leaf (h i),?_⟩
  apply ((v.tape.present v.start).ite (v.tape.wave v.start).bytes (Fast.nil D)).eq
  intro i
  rw [Zone.jobs,h,Tape.leaf]
  split <;> rfl

theorem empty_iff (c : Zone) : c.jobs=[] ↔ c.z+2^c.h-1 <
    c.t.dom.next c.z (c.z+2^c.h-1) := by
  have e := next_spec c.t.dom c.z (c.z+2^c.h-1)
  constructor
  · intro q
    rcases e.hit with a|⟨a,b,s⟩
    · omega
    let x := c.t.dom.next c.z (c.z+2^c.h-1)
    have y : c.t.wave c.P x ∈ c.jobs :=
      List.mem_map.mpr ⟨x,(mem_down ..).mpr ((Tape.mem_range ..).mpr ⟨a,b,by unfold x; omega⟩),rfl⟩
    rw [q] at y
    contradiction
  intro q
  have a : c.t.range c.z c.h=empty := by
    ext x
    simp only [Tape.mem_range,not_mem,iff_false]
    rintro ⟨y,b,h⟩
    have := e.le x y b (by omega)
    omega
  rw [Zone.jobs,Tape.region,a]; rfl

def Nav.vacant (v : Nav δ D c) : Test (δ+1) D (fun i => (c i).jobs=[]) :=
  let u := v.endpt.sub (Word.int _ 1)
  (u.lt ((v.tape.raiseTo _ (Nat.le_succ _)).table.next v.start.next u)).iff (fun _ => (empty_iff _).symm)

end Two.Machine
