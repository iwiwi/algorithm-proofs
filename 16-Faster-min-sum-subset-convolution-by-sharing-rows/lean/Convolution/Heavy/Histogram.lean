module

public import Convolution.Heavy.Choose

@[expose] public section
set_option autoImplicit false

/-! Each sampled occurrence contributes one record, even when several
shifts count it in a given rating. -/

namespace MSSC.Heavy

abbrev Histogram := Nat × Int → Int

variable {A : Type} {l : List A} {w : Nat} {v : A → Int}

def record (v : A → Int) (z : A × Nat) := ((z.2,v z.1%(z.2:Int)),(1:Int))

def hist (w : Nat) (l : List A) (v : A → Int) : Histogram :=
  scatter ((sample w l).map (record v))

def lookup (h : Histogram) (b : Int) (p : Nat) :=
  h (p,(b-1) % (p:Int)) + h (p,b % (p:Int)) + h (p,(b+1) % (p:Int))

theorem hist_one (w : Nat) (l : List A) (v : A → Int) (b : Int) :
    total (keys w) (fun p => hist w l v (p,b%(p:Int))) =
      (mass (sample w l) fun z => vote (v z.1) b z.2 : Int) := by
  simp only [hist,scatter_apply,total_map,mass_as_total]
  rw [total_swap]
  apply total_congr
  intro z hz
  rw [total_single (nodup w) (sample_key hz)]
  · simp [record,vote,hit]; split <;> rfl
  · intro p _ h
    simp [record,Ne.symm h]

theorem hist_score (w : Nat) (l : List A) (v : A → Int) (b : Int) :
    total (keys w) (lookup (hist w l v) b) = (rating w l v b : Int) := by
  unfold lookup
  simp only [total_add,hist_one,rating,points,mass_add,Int.natCast_add]

theorem rating_bound (w : Nat) (l : List A) (v : A → Int) (b : Int) :
    rating w l v b ≤ l.length*3 := by
  have h := mass_bound (xs:=sample w l) (f:=fun z => points (v z.1) b z.2)
    (fun _ _ => points_bound ..)
  rw [sample_length] at h
  exact h

end MSSC.Heavy
