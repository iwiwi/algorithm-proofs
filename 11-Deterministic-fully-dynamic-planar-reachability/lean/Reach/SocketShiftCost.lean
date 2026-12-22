module
public import Reach.SocketShift

@[expose] public section

/-! A pair of map passes and a disjoint wiring union per output parity. -/
namespace Reach.Sockets
open Alg Contours Signs Sweeps
variable {n i j k x y z : Nat} {a b d : Bool} {L M : List Mesh} {W U : Mesh}
  {l r : List Arc} {p q s t : Sheet Nat} {T : PredV Nat} {E H : Net Nat}
  {f g : Nat → Bool} {c : Frame Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {L : I → List Mesh} {W : I → Mesh} {A : I → Hub.Wiring}
  {i j x y : I → Nat} {b : I → Bool} {f : I → Nat → Bool}
  {c : I → Contours.Frame Nat} {E : I → Net Nat} {T : I → PredV Nat}

variable {d : I → Bool} {g : I → Wave.Arcs}

theorem make_tint (q : Quick Γ g) (h : Access Γ f) (v : Quick Γ b) :
    Makes Γ (fun i => (g i).map (tint (f i) (b i))) (fun i => (g i).length) :=
  q.map (m:=fun i => tint (f i) (b i)) (fun _ _ _ p _ t =>
    t.first.pair (t.second.code (bit_value (xor_fast (h _ _ _ p t.first) (p.get v)))))

theorem make_change {n : I → Nat} (q : Quick Γ A) (h : Access Γ f)
    (v : Quick Γ b) (e : Quick Γ d) (k : ∀ i, Hub.volume (A i) ≤ n i) :
    Hub.Built Γ (fun i => change (f i) (b i) (d i) (A i)) n := by
  refine ⟨((make_tint q.first h v).relax (b:=n) (fun i => Nat.le_trans (Nat.le_add_right ..)
    (k i))).pair ((make_tint q.second h e).relax (fun i => Nat.le_trans (Nat.le_add_left ..)
    (k i))),Soft.point ?_⟩
  intro i; simp [change,Hub.volume]; exact Nat.le_succ_of_le (k i)

theorem make_carry (q : Quick Γ W) (h : Access Γ f) (v : Quick Γ d) (a : Bool) :
    Makes Γ (fun i => carry (f i) (d i) (W i) a) (fun i => Sweeps.length (W i)) := by
  let n i := Sweeps.length (W i)
  exact ((make_change (n:=n) q.first h (flag _ false) (flag _ a)
    (fun i => Nat.le_add_right ..)).plus (make_change q.second h v (flag _ a)
      (fun i => Nat.le_add_left ..))).work

theorem make_shift (q : Quick Γ W) (h : Access Γ f) (v : Quick Γ d) :
    Makes Γ (fun i => shift (f i) (d i) (W i)) (fun i => Sweeps.length (W i)) :=
  (make_carry q h v false).pair (make_carry q h v true)

def adapt (z : Bay.Clamp) (W : Mesh) := shift (Hub.sign z.2) z.1 W

theorem make_adapt {z : I → Bay.Clamp} (q : Quick Γ W) (h : Quick Γ z) :
    Makes Γ (fun i => adapt (z i) (W i)) (fun i => Sweeps.length (W i)) :=
  make_shift (f:=fun i => Hub.sign (z i).2) q (fun _ _ _ p => Hub.fast_sign (p.get h.second)) h.first

end Reach.Sockets
