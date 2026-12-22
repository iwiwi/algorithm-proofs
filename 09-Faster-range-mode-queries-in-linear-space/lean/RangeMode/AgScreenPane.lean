module

public import RangeMode.AgScreenDirectory

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep
open Sift (Pass)
open Probe

theorem pane_lt {a : Band.Params} {q : Nat} (hq : q<a.screen.contexts) :
    q/a.screen.seeds/a.screen.rad/a.screen.rad<a.G := by
  rw [Nat.div_lt_iff_lt_mul (radPos _),Nat.div_lt_iff_lt_mul (radPos _),
    Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide))]
  exact hq

theorem screen_cache_length (a : Band.Params) : a.screen.cache 0≤a.W := by
  have hu := a.screen_size
  have hx := Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp) hu
  change a.screen.directory+(1+(0+((a.screen.stage 0).cells+(a.screen.cache 0+a.screen.cache 0))) + (a.screen.shape 1).cells)≤_ at hx
  omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {q k j : I → Nat}

theorem Scalars.replyWidth (p : Scalars e a) :
    Word e (fun i => ((a i).screen.stage 0).replies) :=
  p.nat (fun i => Nat.le_trans (Screen.replies (by decide : 0<1)
    (s:=(a i).screen)) (powerN _ (by decide : 5≤1024)))

theorem Scalars.screenTransformer (p : Scalars e a) :
    Transformer e a (fun i => (a i).screen.stage 0) := by
  refine ⟨p.codec (Know.zero _) (fun _ => Nat.zero_le _),p.codec p.room.one
    (fun _ => Nat.le_refl _),?_,(p.screenReplies _).know p.replyWidth⟩
  have hw : ∀ i, (a i).screen.len 0+1≤(a i).L := by
    intro i; change 4*(a i).r+1≤_; have := (a i).slack; have := twice_t (a i); omega
  exact ((p.colorLen (fun _ => 0)).add p.room.one (p.logWord hw)).pow
    (p.nat (fun i => Nat.pow_le_pow_right (by decide) (hw i)))

theorem Scalars.paneSpan (p : Scalars e a) :
    Word e (fun i => answerSpan ((a i).screen.stage 0) ((a i).screen.n 0)) := by
  apply p.broad
  intro i
  change (a i).screen.n 0*((a i).screen.shape 0).n+3*((a i).screen.shape 0).n≤_
  rw [screen_eq]
  have := (a i).dq; have := (screen_shapes (a i)).1; have := (a i).QN; omega

theorem Survey.pane (p : Survey e a A) (side : Bool) (hq : Know e q)
    (hi : ∀ i, q i<(a i).screen.contexts) (hk : Know e k) :
    Eval e (fun i => (a i).screen.pane ((a i).common.P (A i)) 0 side (q i) (k i))
      (fun i => (a i).Z^3) := by
  have h₁ := hq.div p.seeds
  have h₂ := h₁.div p.rad
  have hg := h₂.div p.rad
  have ht i := pane_lt (hi i)
  have hm := h₂.mod p.rad
  have hz := hq.mod p.seeds
  have hu i := Nat.mod_lt (q i) (show 0<(a i).screen.seeds from Nat.pow_pos (by decide))
  cases side with
  | true =>
    exact (p.colorAt hg ht hm (Know.zero _) (fun _ => radPos _) hz hu hk (fun _ => 0)).eval _
  | false =>
    have hc := p.colorAt hg ht hm (h₁.mod p.rad) (fun _ => Nat.mod_lt _ (radPos _))
      hz hu hk (fun _ => 0)
    have hs := p.pow (p.colorLen (fun _ => 0)) (fun i => by
      change 4*(a i).r≤_; have := (a i).slack; have := twice_t (a i); omega)
    exact ((p.free hg ht hk).choose hc hs).mono (fun _ => Nat.le_self_pow (by decide) _)

end RangeMode.AG
