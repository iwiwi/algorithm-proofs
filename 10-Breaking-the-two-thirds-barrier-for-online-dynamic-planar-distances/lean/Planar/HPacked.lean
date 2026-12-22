module
public import Planar.HMachine

@[expose] public section

namespace Planar.SCPU.Heap
open Cell
variable {K i j n : Nat} {p : Cmd} {s t : State} {x y : Store}

theorem Store.scratch (s : Store) (K i : Nat) (f : Op) :
    s.scalarSpace K i f ≤ s.fee K i f + 1 := by
  cases f with
  | math g =>
    rw [scalarSpace,fee]
    generalize bits (s.a K i) + bits (s.b K i) + (s.scalar K i (.math g)).weight = a
    have l : a ≤ a^2 := Nat.le_self_pow (by decide) _
    omega
  | literal z => simp [scalarSpace,fee,scalar,weight];omega
  | record => exact bit_size (s.record i)
  | empty => exact bit_size (decide (i = 0))
  | _ => exact Nat.zero_le _

theorem State.scratch (h : s.tick K = some (t,n)) : s.aux K ≤ n+1 := by
  cases s with
  | run s i c l =>
    cases c with
    | op f => rw [←(Prod.mk.inj (Option.some.inj h)).2];exact s.scratch K i f
    | _ => exact Nat.zero_le _
  | ret => exact Nat.zero_le _

theorem Path.packed (d : Path K s t n) (b : n ≤ K) (a : CodeAt p s) :
    Packed K p s t n ∧ CodeAt p t := by
  induction d with
  | tick l r h =>
    have c := a.tick h
    obtain ⟨x,rfl⟩ := l.image a
    obtain ⟨y,rfl⟩ := r.image c
    exact ⟨.tick x y h (Nat.le_trans (State.scratch h) (Nat.add_le_add_right b _)),c⟩
  | join _ _ l r =>
    obtain ⟨z,m⟩ := l (by omega) a
    obtain ⟨w,t⟩ := r (by omega) m
    exact ⟨z.join w,t⟩

theorem Trace.packed (d : Trace K p x i y j n) (b : n ≤ K) :
    Packed K p (.run x i p []) (.ret y j []) n :=
  (Path.packed d b (p:=p) ⟨book_mem p,by intro z l;contradiction⟩).1

theorem word_count (K : Nat) : working K ≤ arrays K := by
  unfold working imageWords bankWords arrays;omega

variable {f : Feed} {a : Bool} {r : Receipt}

theorem SafeCall.finite (h : SafeCall K p x f a r) : FiniteCall K p x f a r := by
  obtain ⟨y,j,m,n,_,z,_,_,b,_,_,w,g⟩ := h.inner
  have paid : bill f n r.result ≤ K := by
    have := h.spent;rw [←g] at this ⊢;exact this
  unfold bill at paid
  exact ⟨h.start.bank,h.store.bank,by omega,by omega,word_count K,book_size p,
    y,j,n,z.packed b,fun k d => (w k d).bank,g⟩

end Planar.SCPU.Heap
