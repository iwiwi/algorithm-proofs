module

public import RangeMode.AgFineSetup

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Front

/-- The handoff between constructors. Only register 0 and the memory
matter. In particular the high tables cannot depend on incidental
temporary registers of the fine constructor. -/
def env : Env Front where
  a i := i.arena reserveFactor
  d := 1
  r i := fun _ => 12*i.n
  m i := i.m
  seen i := reserveFactor*i.n

def out (i : Front) := install i.A i.a i.m

theorem room : Room env :=
  ⟨fun i => by
    have h := Concrete.cap_fits i.pos
    have := i.pos
    change 2<2^Concrete.width i.A.length
    unfold Concrete.cap at h
    omega,fun _ => Nat.le_refl _,fun i => Nat.le_of_lt i.reserve_fits⟩

theorem literal (k : Nat) (hk : k≤16384) :
    Word env (fun _ => k) := by
  intro i
  exact Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.le_mul_of_pos_right _ i.pos)) (kept_fits i.link)

theorem length : Know env (fun i => i.n) := by
  have h := (Know.reg env 0 (by decide)).div (Know.lit _ (literal 12 (by decide)))
  exact h.congr (fun i => Nat.mul_div_cancel_left i.n (by decide : 0<12))

theorem retained : Know (env.replace out) (fun i => kept i.n) := by
  have h := (Know.reg (env.replace out) 0 (by decide)).div
    (Know.lit _ (show Word (env.replace out) _ from literal 12 (by decide)))
  have hn : Know (env.replace out) (fun i => i.n) :=
    h.congr (fun i => Nat.mul_div_cancel_left i.n (by decide : 0<12))
  exact (Know.lit _ (show Word (env.replace out) _ from literal 16384 (by decide))).mul hn
    (fun i => kept_fits i.link)

theorem ready (i : Front) {r : Tape} (hr : r 0=12*i.n) :
    Ready env i (r ∘ id) i.m := by
  refine ⟨?_,EqTo.refl _ _⟩
  intro j hj
  have : j=0 := by change j<1 at hj; omega
  subst j; exact hr

theorem done (i : Front) :
    StoredIndex i.A i.a (overlay (env.seen i) (out i) i.m) :=
  (installed i.link i.book).preserve i.link
    ((overlay_first _ _ _).weaken (Nat.le_of_lt i.reserve_long))

theorem compile {t : Front → Nat} (h : Act env out t) :
    ∃ (b : Block) (C : Nat), ∀ (i : Front) (r : Tape), r 0=12*i.n →
      Valid (Concrete.width i.n) ⟨0,r,i.m⟩ → ∃ u v,
        Goes (i.arena reserveFactor) b r i.m u v (C*(t i+1)) ∧
        StoredIndex i.A i.a v ∧ u 0=kept i.n := by
  have hp : Names env.d 1 id := fun _ hj => hj
  obtain ⟨p,C,hp'⟩ := h 1 id hp
  obtain ⟨q,D,hq⟩ := retained 1 id hp
  refine ⟨p.seq (q.seq (Block.mov 0 1)),C+(D+1),?_⟩
  intro i r hr hv
  have hs := i.ready hr
  obtain ⟨w,hw,he⟩ := hp' i r i.m hs hv
  obtain ⟨z,hz,_,hl⟩ := hq i _ _ (hs.after out hp he) (hw.valid hv)
  refine ⟨_,_,(hw.seq (hz.seq (Goes.mov 0 1))).le ?_,i.done,?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add_left (by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  simp [put,hl]

end Front

end RangeMode.AG
