module

public import RangeMode.AgReader

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y : I → Nat} {m : I → Thin.Mem}

def top (e : Env I) (i : I) := 2^(e.a i).w-1

theorem Room.top (h : Room e) : Know e (AG.top e) := by
  apply (Know.zero e).op h.one .sub
  intro i _ _
  change (0+2^(e.a i).w-1)%2^(e.a i).w=2^(e.a i).w-1
  rw [Nat.zero_add,Nat.mod_eq_of_lt (by have := h.width i; omega)]

def Addr (e : Env I) (x : I → Nat) : Prop :=
  Know e (fun i => min (x i) (top e i))

theorem Know.addr (hx : Know e x) : Addr e x := by
  apply Know.withActive
  apply (hx.cut _).congr
  intro j
  have := hx.active _ j.property
  exact (Nat.min_eq_left (by unfold top; omega)).symm

theorem Addr.pull (h : Addr e x) (hf : Refines e g f) : Addr g (fun i => x (f i)) :=
  (Know.pull h hf).congr (fun _ => by unfold top; rw [hf.same])

theorem Addr.know (h : Addr e x) (hw : Word e x) : Know e x :=
  Know.congr h (fun i => Nat.min_eq_left (by unfold top; have := hw i; omega))

theorem capped_times (x y b : Nat) :
    min (min x b * min y b) b = min (x*y) b := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  rcases Nat.eq_zero_or_pos b with h|h
  · simp [h]
  by_cases xx : x≤b
  · rw [Nat.min_eq_left xx]
    by_cases yy : y≤b
    · rw [Nat.min_eq_left yy]
    have hh := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hx)
    have hu := Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero hx)
    rw [Nat.min_eq_right (Nat.le_of_not_ge yy)]; omega
  have hh := Nat.le_mul_of_pos_right b (by omega : 0<min y b)
  have hu := Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero hy)
  rw [Nat.min_eq_right (Nat.le_of_not_ge xx)]; omega

theorem Know.capSum (hx : Know e x) (hy : Know e y) (he : Room e) :
    Addr e (fun i => x i+y i) := by
  apply hx.casesLE (he.top.sub hy)
  · have hl := hx.cut (fun i => x i ≤ top e i-y i)
    apply Know.withActive
    let g := e.cut (fun i => x i ≤ top e i-y i)
    have hb (j : Subtype (Active g)) :
        x j.val.val+y j.val.val ≤ top e j.val.val := by
      have hw : y j.val.val < 2^(e.a j.val.val).w := (hy.cut _).active _ j.property
      have hp : x j.val.val ≤ top e j.val.val-y j.val.val := j.val.property
      unfold top at *; omega
    apply ((hl.cut _).add ((hy.cut _).cut _) ?_).congr
    · exact fun j => Nat.min_eq_left (hb j) |>.symm
    intro j
    have ht := hb j
    change x j.val.val+y j.val.val < 2^(e.a j.val.val).w
    unfold top at ht; have := he.width j.val.val; omega
  apply (he.top.cut _).congr
  intro j
  have hh : top e j.val-y j.val < x j.val := j.property
  exact (Nat.min_eq_right (by dsimp only; omega)).symm

theorem Know.capProduct (hx : Know e x) (hy : Know e y) (he : Room e) :
    Addr e (fun i => x i*y i) := by
  apply hy.casesLE (Know.zero _)
  · apply (Know.zero _).congr
    intro j
    have hy : y j.val=0 := Nat.eq_zero_of_le_zero j.property
    simp [hy]
  apply (hx.cut _).casesLE ((he.top.div hy).cut _)
  · have hh (j : {j : {i // 0 < y i} // x j.val ≤ top e j.val/y j.val}) :
        x j.val.val*y j.val.val ≤ top e j.val.val :=
      (Nat.le_div_iff_mul_le j.val.property).mp j.property
    apply (((hx.cut _).cut _).mul ((hy.cut _).cut _) ?_).congr
    · exact fun j => (Nat.min_eq_left (hh j)).symm
    intro j
    have ht := hh j
    change x j.val.val*y j.val.val < 2^(e.a j.val.val).w
    unfold top at ht; have := he.width j.val.val; omega
  apply ((he.top.cut _).cut _).congr
  intro j
  have hv : top e j.val.val/y j.val.val < x j.val.val := j.property
  have hu := (Nat.div_lt_iff_lt_mul j.val.property).mp hv
  exact (Nat.min_eq_right (Nat.le_of_lt hu)).symm

theorem Addr.add (hx : Addr e x) (hy : Addr e y) (he : Room e) :
    Addr e (fun i => x i+y i) :=
  Know.congr (Know.capSum hx hy he) (fun _ => by dsimp only; omega)

theorem Addr.mul (hx : Addr e x) (hy : Addr e y) (he : Room e) :
    Addr e (fun i => x i*y i) :=
  Know.congr (Know.capProduct hx hy he) (fun _ => capped_times ..)

theorem Reader.atAddr (h : Reader e m) (hx : Addr e x) :
    Integer e (fun i => m i (x i)) := by
  apply (h.read hx).congr
  intro i
  rcases show x i≤top e i ∨ top e i≤x i by omega with hh|hh
  · rw [Nat.min_eq_left hh]
  rw [Nat.min_eq_right hh,h.tail i (top e i) (Nat.le_refl _),h.tail _ _ hh]

theorem Reader.move (h : Reader e m) (hx : Addr e x) :
    Reader e (fun i => Thin.view (m i) (x i)) := by
  have hr := h.view hx
  have eq : (fun i => Thin.view (m i) (min (x i) (top e i))) =
      fun i => Thin.view (m i) (x i) := by
    funext i j
    unfold Thin.view
    rcases show x i≤top e i ∨ top e i≤x i by omega with hh|hh
    · rw [Nat.min_eq_left hh]
    rw [Nat.min_eq_right hh,h.tail i (top e i+j) (Nat.le_add_right ..),
      h.tail i _ (Nat.le_trans hh (Nat.le_add_right ..))]
  exact eq ▸ hr

end RangeMode.AG
