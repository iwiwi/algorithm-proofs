module

public import RangeMode.PackedWord
public import RangeMode.Cube

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

abbrev Bag := List Nat
abbrev Data := Nat → Nat

theorem count_sub {x y : Bag} (hx : x.Nodup) (h : x ⊆ y) : x.length ≤ y.length := by
  induction x generalizing y with
  | nil => exact Nat.zero_le _
  | cons a x ih =>
    have ha : a ∈ y := h (by simp)
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp hx
    have hl : x ⊆ y.erase a := by
      intro b hb
      apply (List.mem_erase_of_ne (fun (e : b = a) => hn (e ▸ hb))).mpr
      exact h (by simp [hb])
    have hh := ih hx hl
    rw [List.length_erase_of_mem ha] at hh
    have := List.length_pos_of_mem ha
    rw [List.length_cons]; omega

theorem digit_ext {k n a b : Nat} (ha : a < k^n) (hb : b < k^n)
    (h : ∀ i < n, lane k a i = lane k b i) : a = b := by
  induction n generalizing a b with
  | zero => rw [Nat.pow_zero] at ha hb; omega
  | succ n ih =>
    have hp : 0 < k := by cases k <;> simp_all
    have hh (i : Nat) (hi : i < n) : lane k (a/k) i = lane k (b/k) i := by
      simpa only [lane,Nat.pow_succ',← Nat.div_div_eq_div_mul] using h (i+1) (by omega)
    rw [Nat.pow_succ] at ha hb
    have he := ih ((Nat.div_lt_iff_lt_mul hp).mpr ha) ((Nat.div_lt_iff_lt_mul hp).mpr hb) hh
    have h₀ : a%k=b%k := by simpa [lane] using h 0 (by omega)
    calc
      a = a%k+k*(a/k) := (Nat.mod_add_div a k).symm
      _ = b%k+k*(b/k) := by rw [h₀,he]
      _ = b := Nat.mod_add_div b k

def chosen (w : Nat) : Bag → Nat → Data
  | [], _ => fun _ => 0
  | a::x, u => fun b => if a=b then u%w else chosen w x (u/w) b

theorem chosen_lt {w : Nat} (hw : 0 < w) (x : Bag) (u b : Nat) : chosen w x u b < w := by
  induction x generalizing u with
  | nil => exact hw
  | cons a x ih =>
    simp only [chosen]; split
    · exact Nat.mod_lt _ hw
    · exact ih _

theorem chosen_eq {w u v : Nat} {x : Bag} (hw : 0 < w)
    (hx : x.Nodup) (hu : u < w^x.length) (hv : v < w^x.length)
    (he : ∀ a ∈ x, chosen w x u a = chosen w x v a) : u = v := by
  induction x generalizing u v with
  | nil => simp at hu hv; omega
  | cons a x ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hx
    rw [List.length_cons,Nat.pow_succ] at hu hv
    have hd := ih hx ((Nat.div_lt_iff_lt_mul hw).mpr hu) ((Nat.div_lt_iff_lt_mul hw).mpr hv)
      (fun b hb => by
        have hn : a ≠ b := fun h => ha (h.symm ▸ hb)
        simpa [chosen,hn] using he b (by simp [hb]))
    have h₀ : u%w=v%w := by simpa [chosen] using he a (by simp)
    calc
      u = u%w+w*(u/w) := (Nat.mod_add_div u w).symm
      _ = v%w+w*(v/w) := by rw [h₀,hd]
      _ = v := Nat.mod_add_div v w

def word (w : Nat) (m : Data) : Bag → Nat
  | [] => 0
  | a::x => pair w (word w m x) (m a)

theorem word_lt {w : Nat} {m : Data} (h : ∀ j, m j < w) (x : Bag) :
    word w m x < w^x.length := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons a x ih =>
    rw [List.length_cons,Nat.pow_succ,word]; exact pair_lt ih (h _)

theorem word_eq {w : Nat} {m m' : Data} {x : Bag} (h : ∀ j, m j < w) (h' : ∀ j, m' j < w)
    (he : word w m x = word w m' x) (a : Nat) (ha : a ∈ x) : m a = m' a := by
  induction x with
  | nil => simp at ha
  | cons b x ih =>
    rw [word,word] at he
    rcases List.mem_cons.mp ha with rfl|hc
    · rw [← pair_snd (h a) (word w m x),he,pair_snd (h' a)]
    apply ih _ hc
    rw [← pair_fst (h b) (word w m x),he,pair_fst (h' b)]

end RangeMode.Fiber
