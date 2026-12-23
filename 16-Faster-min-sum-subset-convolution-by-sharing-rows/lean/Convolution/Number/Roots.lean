module

public import Convolution.Number.Primes
public import Convolution.Indicator

@[expose] public section
set_option autoImplicit false

/-! A root bound for evaluation at ordinary integers modulo a prime.
After removing a root the quotient coefficients are the values of the
successive tails at the removed root. -/

namespace MSSC

theorem Prime.int_cancel {p : Nat} (hp : Prime p) {a b : Int}
    (hn : ¬ (p:Int) ∣ a) (h : (p:Int) ∣ a*b) : (p:Int) ∣ b := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hn h ⊢
  rw [Int.natAbs_mul] at h
  exact hp.dvd_of_mul hn h

namespace Polynomial

def eval : List Int → Int → Int
  | [], _ => 0
  | c::l, x => c + x * eval l x

def tails (b : Int) : List Int → List Int
  | [] => []
  | c::l => eval (c::l) b :: tails b l

@[simp] theorem tails_length (b : Int) (l : List Int) : (tails b l).length = l.length := by
  induction l <;> simp [tails, *]

theorem divide (l : List Int) (x b : Int) :
    eval l x - eval l b = (x-b) * eval (tails b l.tail) x := by
  induction l with
  | nil => simp [eval,tails]
  | cons c l ih =>
    cases l with
    | nil => simp [eval,tails]
    | cons d r =>
      simp only [List.tail_cons] at ih ⊢
      rw [eval.eq_2 x c,eval.eq_2 b c,tails,eval.eq_2 x (eval _ _)]
      grind

theorem vanish {p b : Int} {l : List Int} (h : p ∣ eval l b)
    (he : ∀ t ∈ tails b l.tail, p ∣ t) : ∀ t ∈ l, p ∣ t := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hd : p ∣ eval l b := by
      cases l with
      | nil => simp [eval]
      | cons d l => exact he _ (by simp [tails])
    have ht : ∀ t ∈ tails b l.tail, p ∣ t := by
      cases l with
      | nil => simp [tails]
      | cons d l => exact fun _ hw => he _ (List.mem_cons_of_mem _ hw)
    intro t hm
    rcases List.mem_cons.mp hm with rfl|hm
    · have u := Int.dvd_sub h (Int.dvd_mul_of_dvd_right (b := b) hd)
      simpa [eval] using u
    · exact ih hd ht _ hm

theorem distinct {p : Nat} {a b : Nat} (ha : a ∈ List.range p) (hb : b ∈ List.range p)
    (ne : a ≠ b) : ¬(p:Int) ∣ (a:Int)-b := by
  rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [List.mem_range] at ha hb
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem roots {p : Nat} (hp : Prime p) (l : List Int)
    (hn : ¬ ∀ t ∈ l, (p:Int) ∣ t) :
    mass (List.range p) (fun x => hit ((p:Int) ∣ eval l x)) + 1 ≤ l.length := by
  induction n : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp at hn
    | cons c l =>
      simp only [List.length_cons] at n
      subst n
      by_cases h : ∃ b ∈ List.range p, (p:Int) ∣ eval (c::l) b
      · obtain ⟨b,hb,hd⟩ := h
        have he : ¬ ∀ t ∈ tails b l, (p:Int) ∣ t := fun e => hn (vanish hd e)
        have hh := ih l.length (by omega) (tails b l) he (tails_length ..)
        have hx : mass (List.range p) (fun x => hit (x = b)) ≤ 1 :=
          at_most_one List.nodup_range _ (by intros; omega)
        suffices hle : mass (List.range p) (fun x => hit ((p:Int) ∣ eval (c::l) x)) ≤
            mass (List.range p) (fun x => hit ((p:Int) ∣ eval (tails b l) x) + hit (x = b)) by
          rw [mass_add] at hle
          omega
        apply mass_le
        intro x hx
        by_cases eq : x = b
        · simp [eq,hd]
        by_cases t : (p:Int) ∣ eval (c::l) x
        · have u := Int.dvd_sub t hd
          rw [divide,List.tail_cons] at u
          simp [hp.int_cancel (distinct hx hb eq) u,t]
        · simp [t]
      · rw [mass_vanish (fun x hx => hit_no (fun he => h ⟨x,hx,he⟩))]
        omega

end Polynomial
end MSSC
