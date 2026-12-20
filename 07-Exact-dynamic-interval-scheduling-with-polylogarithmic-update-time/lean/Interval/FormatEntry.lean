module

public import Interval.FormatPayload

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

set_option maxHeartbeats 3000000

inductive Entry where
  | first | border | meld | clip | merge | dye | spread | mask | fuse | slice | assemble | point | inverse | suffix | prefixPart | span | locate | earlier | tall | observe | seek | ask | probe | both | joinTest | changeTest | emit | send | plan | compile | repair | copy | append | enumerate | partition | construct | rejoin | revise | move | sweep | owns | collect | reframe | evacuate | pop | push | carry | lookup | assign | tabulate | bisect | weave | sort | map | split | select | flatten | concat | inject | replace | insert | retire | setup | route | stage | build | reset | refresh | width | read | init | edit | query

def entryTable : List Entry :=
  [.first,.border,.meld,.clip,.merge,.dye,
   .spread,.mask,.fuse,.slice,.assemble,.point,
   .inverse,.suffix,.prefixPart,.span,.locate,.earlier,
   .tall,.observe,.seek,.ask,.probe,.both,
   .joinTest,.changeTest,.emit,.send,.plan,.compile,
   .repair,.copy,.append,.enumerate,.partition,.construct,
   .rejoin,.revise,.move,.sweep,.owns,.collect,
   .reframe,.evacuate,.pop,.push,.carry,.lookup,
   .assign,.tabulate,.bisect,.weave,.sort,.map,
   .split,.select,.flatten,.concat,.inject,.replace,
   .insert,.retire,.setup,.route,.stage,.build,
   .reset,.refresh,.width,.read,.init,.edit,
   .query]

theorem entry_recover (i : Entry) : entryTable[i.ctorIdx]? = some i := by
  cases i <;> rfl

theorem entry_small (i : Entry) : i.ctorIdx < 256 := by
  cases i <;> decide

def entryKey : Codec τ Entry :=
  count.via Entry.ctorIdx (by
    intro i j eq
    have h := entry_recover i
    rw [eq,entry_recover] at h
    exact Option.some.inj h.symm)

def Input (τ : Domain) : Entry → Type
  | .first => Heap τ × Nat × Ptr τ × Nat
  | .border => Heap τ × Bool × Nat × Ptr τ
  | .meld => Heap τ × Point τ × Nat × Ptr τ × Ptr τ
  | .clip => Heap τ × Bool × Point τ × Nat × Ptr τ
  | .merge => Heap τ × Point τ × Ptr τ × Ptr τ
  | .dye => Heap τ × Bool × Two τ × Value τ
  | .spread => Heap τ × Point τ × Two τ × Two τ × Value τ
  | .mask => Heap τ × Point τ × Two τ × Two τ
  | .fuse => Heap τ × Point τ × Two τ × Two τ
  | .slice => Heap τ × Bool × Point τ × Sources τ
  | .assemble => Heap τ × Plan τ × Sources τ
  | .point => Heap τ × Point τ × Nat × Ptr τ
  | .inverse => Heap τ × Nat × Point τ × Nat × Ptr τ × Point τ
  | .suffix => Heap τ × Point τ × Nat × Ptr τ × Tag τ
  | .prefixPart => Heap τ × Point τ × Nat × Ptr τ × Tag τ
  | .span => Heap τ × Point τ × Point τ × Nat × Ptr τ
  | .locate => Heap τ × Point τ × Nat × Ptr τ
  | .earlier => Heap τ × Point τ × Nat × Ptr τ × Point τ
  | .tall => Heap τ × Ptr τ × Ptr τ
  | .observe => Heap τ × Ptr τ × Ptr τ × Point τ
  | .seek => Heap τ × Window τ × Nat × Point τ
  | .ask => Heap τ × Window τ × Point τ × Point τ × Value τ × Value τ
  | .probe => Heap τ × Window τ × Window τ × Point τ × Point τ
  | .both => Heap τ × Window τ × Window τ × Nat × Nat × Point τ
  | .joinTest => Heap τ × Window τ × Window τ × Point τ × Point τ
  | .changeTest => Heap τ × Window τ × Window τ × Ptr τ × Point τ × Point τ × Point τ
  | .emit => Heap τ × Test τ × Nat × Point τ × Point τ × Commands τ
  | .send => Heap τ × Point τ × Nat × Ptr τ × Commands τ
  | .plan => Nat × Nat × Commands τ
  | .compile => Heap τ × Sources τ × Bool × Batch τ
  | .repair => Heap τ × Params × Point τ × Sources τ × Test τ × Bool
  | .copy => Heap τ × Heap τ × Two τ × Ptr τ
  | .append => Jobs τ × Jobs τ
  | .enumerate => Heap τ × Nat × Ptr τ
  | .partition => Token τ × Jobs τ
  | .construct => Params × Fence τ × Tree τ × Heap τ × Jobs τ × Base τ
  | .rejoin => Params × Fence τ × Token τ × Heap τ × Rgn τ × Base τ × Rgn τ × Rgn τ × Point τ × Nat
  | .revise => Params × Fence τ × J τ × Tree τ × Heap τ × Rgn τ × Base τ
  | .move => Params × Fence τ × Path × Tree τ × Heap τ × Rgn τ × Base τ
  | .sweep => Heap τ × Tree τ × Heap τ × Rgn τ × Base τ
  | .owns => Heap τ × J τ × Tree τ × Ptr τ
  | .collect => Heap τ × Nat × Ptr τ
  | .reframe => Params × Path × Tree τ × Heap τ × Nat × Ptr τ
  | .evacuate => Tree τ × Heap τ × Heap τ × Nat × Ptr τ
  | .pop => Params × Tree τ × J τ × Heap τ × Nat × Ptr τ
  | .push => Params × Tree τ × Heap τ × Nat × Jobs τ × Ptr τ
  | .carry => Params × Tree τ × Heap τ × Nat × Jobs τ × Nat × Ptr τ
  | .lookup => Slots τ × Nat × Nat
  | .assign => Slots τ × Option (J τ) × Nat × Nat
  | .tabulate => Params × Jobs τ
  | .bisect => Nat × Jobs τ
  | .weave => Jobs τ × Jobs τ
  | .sort => Nat × Jobs τ
  | .map => Jobs τ
  | .split => Nat × Toks τ
  | .select => Nat × Toks τ
  | .flatten => Tree τ
  | .concat => Toks τ × Toks τ
  | .inject => Token τ × Toks τ
  | .replace => Tree τ × Token τ
  | .insert => Token τ × Tree τ
  | .retire => Tree τ × Path
  | .setup => Params × Jobs τ
  | .route => Params × Tree τ × Slots τ × J τ
  | .stage => Params × Heap τ × Ctl τ × Edit τ.T
  | .build => Params × Jobs τ
  | .reset => Params × Heap τ × Ctl τ
  | .refresh => Heap τ × Ctl τ
  | .width => Nat × Nat
  | .read => Heap τ × Ptr τ
  | .init => Params × Jobs τ
  | .edit => Params × Phys.State τ × Edit τ.T
  | .query => Phys.State τ

def entryFormat (τ : Domain) : ∀ key, Codec τ (Input τ key)
  | .first => (pair bank (pair count (pair pointer count)))
  | .border => (pair bank (pair flag (pair count pointer)))
  | .meld => (pair bank (pair point (pair count (pair pointer pointer))))
  | .clip => (pair bank (pair flag (pair point (pair count pointer))))
  | .merge => (pair bank (pair point (pair pointer pointer)))
  | .dye => (pair bank (pair flag (pair two value)))
  | .spread => (pair bank (pair point (pair two (pair two value))))
  | .mask => (pair bank (pair point (pair two two)))
  | .fuse => (pair bank (pair point (pair two two)))
  | .slice => (pair bank (pair flag (pair point sources)))
  | .assemble => (pair bank (pair plan sources))
  | .point => (pair bank (pair point (pair count pointer)))
  | .inverse => (pair bank (pair count (pair point (pair count (pair pointer point)))))
  | .suffix => (pair bank (pair point (pair count (pair pointer tag))))
  | .prefixPart => (pair bank (pair point (pair count (pair pointer tag))))
  | .span => (pair bank (pair point (pair point (pair count pointer))))
  | .locate => (pair bank (pair point (pair count pointer)))
  | .earlier => (pair bank (pair point (pair count (pair pointer point))))
  | .tall => (pair bank (pair pointer pointer))
  | .observe => (pair bank (pair pointer (pair pointer point)))
  | .seek => (pair bank (pair window (pair count point)))
  | .ask => (pair bank (pair window (pair point (pair point (pair value value)))))
  | .probe => (pair bank (pair window (pair window (pair point point))))
  | .both => (pair bank (pair window (pair window (pair count (pair count point)))))
  | .joinTest => (pair bank (pair window (pair window (pair point point))))
  | .changeTest => (pair bank (pair window (pair window (pair pointer (pair point (pair point point))))))
  | .emit => (pair bank (pair test (pair count (pair point (pair point cmds)))))
  | .send => (pair bank (pair point (pair count (pair pointer cmds))))
  | .plan => (pair count (pair count cmds))
  | .compile => (pair bank (pair sources (pair flag batch)))
  | .repair => (pair bank (pair param (pair point (pair sources (pair test flag)))))
  | .copy => (pair bank (pair bank (pair two pointer)))
  | .append => (pair jobs jobs)
  | .enumerate => (pair bank (pair count pointer))
  | .partition => (pair token jobs)
  | .construct => (pair param (pair fence (pair tree (pair bank (pair jobs base)))))
  | .rejoin => (pair param (pair fence (pair token (pair bank (pair region (pair base (pair region (pair region (pair point count)))))))))
  | .revise => (pair param (pair fence (pair job (pair tree (pair bank (pair region base))))))
  | .move => (pair param (pair fence (pair (path false) (pair tree (pair bank (pair region base))))))
  | .sweep => (pair bank (pair tree (pair bank (pair region base))))
  | .owns => (pair bank (pair job (pair tree pointer)))
  | .collect => (pair bank (pair count pointer))
  | .reframe => (pair param (pair (path false) (pair tree (pair bank (pair count pointer)))))
  | .evacuate => (pair tree (pair bank (pair bank (pair count pointer))))
  | .pop => (pair param (pair tree (pair job (pair bank (pair count pointer)))))
  | .push => (pair param (pair tree (pair bank (pair count (pair jobs pointer)))))
  | .carry => (pair param (pair tree (pair bank (pair count (pair jobs (pair count pointer))))))
  | .lookup => (pair dict (pair count count))
  | .assign => (pair dict (pair item (pair count count)))
  | .tabulate => (pair param jobs)
  | .bisect => (pair count jobs)
  | .weave => (pair jobs jobs)
  | .sort => (pair count jobs)
  | .map => jobs
  | .split => (pair count tokens)
  | .select => (pair count tokens)
  | .flatten => tree
  | .concat => (pair tokens tokens)
  | .inject => (pair token tokens)
  | .replace => (pair tree token)
  | .insert => (pair token tree)
  | .retire => (pair tree (path false))
  | .setup => (pair param jobs)
  | .route => (pair param (pair tree (pair dict job)))
  | .stage => (pair param (pair bank (pair ctl edit)))
  | .build => (pair param jobs)
  | .reset => (pair param (pair bank ctl))
  | .refresh => (pair bank ctl)
  | .width => (pair count count)
  | .read => (pair bank pointer)
  | .init => (pair param jobs)
  | .edit => (pair param (pair state edit))
  | .query => state

theorem entry_room (p : Entry) : (entryFormat τ p).size ≤ 512 := by
  cases p <;> simp only [entryFormat, pair, count, Codec.via, point, pointer, previous, base, sources,
    test, region, two, bank, tree, dict, flag, value, param, maybe, either, ctl, state, token,
    job, item, fence, window, tag, edit, cmds, tokens, jobs, batch, key, Codec.inline,atom,nil,
    path,plan] <;> decide


end Format
end Engine
end Interval.Live
