module
public import Two.Frontier.PinConnect
public import Two.TapeSize

@[expose] public section
namespace Two
open Keys

def offset (z : Int) (h : Nat) (b : Bool) : Int := if b then z+2^h else z

namespace Tape

def range (t : Tape) (z : Int) (h : Nat) := t.dom.between (z-1) (z+2^h-1)

def region (P : Int) (t : Tape) (z : Int) (h : Nat) :=
  (t.range z h).down.map (t.wave P)

variable {P z x : Int} {h : Nat} {t u : Tape}

@[simp] theorem mem_range (t : Tape) (z : Int) (h : Nat) (x : Int) :
    x ∈ t.range z h ↔ x ∈ t.dom ∧ z ≤ x ∧ x < z+2^h := by
  rw [range,mem_between,and_congr_right_iff]; intro; omega

theorem Within.region (hp : 0<P) (v : t.Within P) (z : Int) (h : Nat) :
    Legal P (t.region P z h) := by
  rw [Tape.region,←restrict_jobs]
  exact (v.part _ _).legal hp

theorem Within.whole (v : t.Within P) : t.region P 0 (levels P) = t.jobs P := by
  have u : t.range 0 (levels P)=t.dom := by
    ext x
    rw [mem_range,Int.zero_add]
    exact ⟨And.left,fun m => ⟨m,v.fit _ m⟩⟩
  rw [Tape.region,u]; rfl

theorem leaf (P : Int) (t : Tape) (z : Int) :
    t.region P z 0 = if z ∈ t.dom then [t.wave P z] else [] := by
  by_cases m : z ∈ t.dom
  · have a : t.range z 0=Keys.one z := by
      ext x; rw [mem_range,mem_one,Int.pow_zero]
      exact ⟨fun h => by omega,fun h => by subst x; exact ⟨m,by omega,by omega⟩⟩
    rw [region,a,ite_eq_left m]; rfl
  have a : t.range z 0=Keys.empty := by
    ext x; rw [mem_range,Int.pow_zero]; simp only [not_mem,iff_false]
    rintro ⟨u,c,d⟩; exact m ((show x=z by omega) ▸ u)
  rw [region,a,ite_eq_right m]; rfl

theorem single (P : Int) (t : Tape) (z : Int) : (t.region P z 0).length ≤ 1 := by
  rw [leaf]; split <;> simp

theorem split (P : Int) (t : Tape) (z : Int) (h : Nat) :
    t.region P z (h+1) = t.region P (z+2^h) h ++ t.region P z h := by
  have u : (t.range (z+2^h) h).down ++ (t.range z h).down = (t.range z (h+1)).down := by
    apply down_eq
    · refine List.pairwise_append.mpr ⟨down_sorted _,down_sorted _,?_⟩
      simp only [mem_down,mem_range]
      intros; omega
    · intro x; simp only [List.mem_append,mem_down,mem_range,Int.pow_succ]
      by_cases q : x ∈ t.dom <;> simp [q] <;> omega
  simp only [region,←u,List.map_append]

theorem fixed (P : Int) (m : t.Edits u (Keys.one x)) (b : ¬(z ≤ x ∧ x < z+2^h)) :
    t.region P z h = u.region P z h := by
  have e : t.range z h = u.range z h := by
    ext y
    simp only [mem_range]
    by_cases w : y=x
    · rw [w]; simp [b]
    rw [(m y (fun v => w ((mem_one ..).mp v))).1]
  rw [region,region,e]
  apply List.map_congr_left
  intro y cy
  have a := ((mem_range ..).mp ((mem_down ..).mp cy)).2
  rw [wave,wave,(m y (by rw [mem_one]; omega)).2]

end Tape
end Two
