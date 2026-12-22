module
public import Reach.WeldPhysical

@[expose] public section

/-! A child summary remains valid after an indexed change of gauge and optional erasure of the sign channel. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}

structure Holds (G : Net Nat) (T : PredV Nat) (W : Mesh) : Prop where
  cert : Cert G (net W) T
  exact : Publish.Ordinary G T (plain (net W))

def Done (p : Ends Nat E) (u : E → Nat) (a : Signal Nat)
    (D : PredV (Dart E)) (S : Bay.Sheet) (M : Mesh) :=
  Holds (main p a D (Bay.volt p u S)) (front p a) M

theorem Holds.tips (h : Holds G T W) (m : net W x w) : T x.1 ∧ T w.1 :=
  let t := (h.exact _ _).mp ⟨x.2,w.2,m⟩
  ⟨t.1,t.2.1⟩

theorem Holds.shift (h : Holds G T W) (d : Bool) (f) :
    Holds (gauge f (Sockets.eraseIf d G)) T (Sockets.shift f d W) := by
  constructor
  · rw [Sockets.shift_net]
    apply Cert.rebase
    cases d
    · exact Words.remove_signs h.cert
    exact h.cert
  rw [Sockets.shift_net]
  unfold Publish.Ordinary
  rw [plain_gauge,plain_gauge]
  cases d <;> simp only [Sockets.eraseIf,Words.plain_disks,ite_true,ite_false,reduceCtorEq] <;>
    exact h.exact

theorem transport (h : Holds (direct p k D y) T W) (a : Bay.Fits p k z y v f) :
    Holds (direct p k D z) T (Sockets.shift f v W) := by
  rw [←rebase a]
  exact h.shift _ _

theorem inside {e : E} (sub : ∀ x, a x = true → b x = true)
    (h : internal p a e = true) : internal p b e = true :=
  Bool.and_eq_true_iff.mpr ⟨sub _ (Bool.and_eq_true_iff.mp h).1,sub _ (Bool.and_eq_true_iff.mp h).2⟩

theorem adapted [DecidableEq E] [DecidableEq F] {o : F → F}
    (h : Bay.Atlas p d r a (internal p a) L i u j S)
    (q : Bay.Atlas p d r b (internal p b) L o u j P)
    (sub : ∀ x, a x = true → b x = true) (t : Done p u a D S W) :
    Holds (main p a D (Bay.volt p u P)) (front p a) (Sockets.adapt (Bay.clamp P S) W) :=
  transport t (h.clamped q sub (fun _ => inside sub))

end Reach.Weld
