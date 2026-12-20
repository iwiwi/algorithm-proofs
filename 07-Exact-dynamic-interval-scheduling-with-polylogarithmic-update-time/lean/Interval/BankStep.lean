module

public import Interval.BankPublish

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

variable {a d : Port} {b c : Banks τ}

theorem dispatch_ok (q : Req τ a) : Entry q := by
  cases q with
  | first h n p a => exact op_first_safe h n p a
  | border h right n p => exact op_border_safe h right n p
  | meld h k n p q => exact op_meld_safe h k n p q
  | clip h right k n p => exact op_clip_safe h right k n p
  | merge h k p q => exact op_merge_safe h k p q
  | dye h right p v => exact op_dye_safe h right p v
  | spread h k p q v => exact op_spread_safe h k p q v
  | mask h k p q => exact op_mask_safe h k p q
  | fuse h k p q => exact op_fuse_safe h k p q
  | slice h right k s => exact op_slice_safe h right k s
  | assemble h m s => exact op_assemble_safe h m s
  | point h x n p => exact op_point_safe h x n p
  | inverse h k z n p a => exact op_inverse_safe h k z n p a
  | suffix h x n p a => exact op_suffix_safe h x n p a
  | prefixPart h x n p a => exact op_prefixPart_safe h x n p a
  | span h x y n p => exact op_span_safe h x y n p
  | locate h x n p => exact op_locate_safe h x n p
  | earlier h y n p a => exact op_earlier_safe h y n p a
  | tall h p q => exact op_tall_safe h p q
  | observe h t s x => exact op_observe_safe h t s x
  | seek h u k z => exact op_seek_safe h u k z
  | ask h u a b i j => exact op_ask_safe h u a b i j
  | probe h u v a b => exact op_probe_safe h u v a b
  | both h u v c k z => exact op_both_safe h u v c k z
  | joinTest h u v a b => exact op_joinTest_safe h u v a b
  | changeTest h u v old y a b => exact op_changeTest_safe h u v old y a b
  | emit h test n a b rest => exact op_emit_safe h test n a b rest
  | send h a n p rest => exact op_send_safe h a n p rest
  | plan d n xs => exact op_plan_safe d n xs
  | compile h s copy xs => exact op_compile_safe h s copy xs
  | repair h w x s test yes => exact op_repair_safe h w x s test yes
  | copy g h m base => exact op_copy_safe g h m base
  | append xs ys => exact op_append_safe xs ys
  | enumerate h n p => exact op_enumerate_safe h n p
  | partition x xs => exact op_partition_safe x xs
  | construct w z t h xs s => exact op_construct_safe w z t h xs s
  | rejoin w z x h old s l r y size => exact op_rejoin_safe w z x h old s l r y size
  | revise w z i t h u s => exact op_revise_safe w z i t h u s
  | move w z path t h u s => exact op_move_safe w z path t h u s
  | sweep g t h u s => exact op_sweep_safe g t h u s
  | owns h i t p => exact op_owns_safe h i t p
  | collect h n p => exact op_collect_safe h n p
  | reframe w path t h n p => exact op_reframe_safe w path t h n p
  | evacuate t g h n p => exact op_evacuate_safe t g h n p
  | pop w t i h n p => exact op_pop_safe w t i h n p
  | push w t h r xs p => exact op_push_safe w t h r xs p
  | carry w t h r xs n p => exact op_carry_safe w t h r xs n p
  | lookup s d k => exact op_lookup_safe s d k
  | assign s v d k => exact op_assign_safe s v d k
  | tabulate w xs => exact op_tabulate_safe w xs
  | bisect d xs => exact op_bisect_safe d xs
  | weave xs ys => exact op_weave_safe xs ys
  | sort d xs => exact op_sort_safe d xs
  | map xs => exact op_map_safe xs
  | split d xs => exact op_split_safe d xs
  | select d xs => exact op_select_safe d xs
  | flatten t => exact op_flatten_safe t
  | concat xs ys => exact op_concat_safe xs ys
  | inject x xs => exact op_inject_safe x xs
  | replace t x => exact op_replace_safe t x
  | insert x t => exact op_insert_safe x t
  | retire t path => exact op_retire_safe t path
  | setup w xs => exact op_setup_safe w xs
  | route w t s i => exact op_route_safe w t s i
  | stage w h s e => exact op_stage_safe w h s e
  | build w xs => exact op_build_safe w xs
  | reset w g u => exact op_reset_safe w g u
  | refresh g u => exact op_refresh_safe g u
  | width n d => exact op_width_safe n d
  | read h p => exact op_read_safe h p
  | init w xs => exact op_init_safe w xs
  | edit w s e => exact op_edit_safe w s e
  | query s => exact op_query_safe s

theorem resume_ok (k : Frame τ a d) : Return k := by
  cases k with
  | boundary k => exact k_boundary_safe k
  | balanceL k p => exact k_balanceL_safe k p
  | balanceR k p => exact k_balanceR_safe k p
  | increase n => exact k_increase_safe n
  | clipJoin right k p => exact k_clipJoin_safe right k p
  | seam h k p q => exact k_seam_safe h k p q
  | cross h p q n => exact k_cross_safe h p q n
  | trimmed k p n => exact k_trimmed_safe k p n
  | fill h right p v => exact k_fill_safe h right p v
  | dyed right k v n => exact k_dyed_safe right k v n
  | coat k q v => exact k_coat_safe k q v
  | coated k p n => exact k_coated_safe k p n
  | sampleMask h k p q => exact k_sampleMask_safe h k p q
  | selected h k p q a n => exact k_selected_safe h k p q a n
  | fuseFull k p q => exact k_fuseFull_safe k p q
  | fuseMask full n => exact k_fuseMask_safe full n
  | sliceFull right k mask base => exact k_sliceFull_safe right k mask base
  | sliceMask right k full base n => exact k_sliceMask_safe right k full base n
  | sliceBase mask full n => exact k_sliceBase_safe mask full n
  | halfL k l r s => exact k_halfL_safe k l r s
  | halfR k l r left n => exact k_halfR_safe k l r left n
  | assembledL k r other n => exact k_assembledL_safe k r other n
  | assembledR k left n => exact k_assembledR_safe k left n
  | united n => exact k_united_safe n
  | suffix h y n p => exact k_suffix_safe h y n p
  | pick v => exact k_pick_safe v
  | firstHit h p q => exact k_firstHit_safe h p q
  | isSome => exact k_isSome_safe
  | atPoint h s x => exact k_atPoint_safe h s x
  | atJob x => exact k_atJob_safe x
  | threshold h s k z => exact k_threshold_safe h s k z
  | later a => exact k_later_safe a
  | filter k => exact k_filter_safe k
  | last => exact k_last_safe
  | probeFirst h u v a b => exact k_probeFirst_safe h u v a b
  | probeSecond h u v a b i => exact k_probeSecond_safe h u v a b i
  | probeHit h v x y => exact k_probeHit_safe h v x y
  | probeValue => exact k_probeValue_safe
  | probeL h v x y => exact k_probeL_safe h v x y
  | probeR h v x y i => exact k_probeR_safe h v x y i
  | both h u c => exact k_both_safe h u c
  | joinL h u v a b => exact k_joinL_safe h u v a b
  | joinR h u v a b l => exact k_joinR_safe h u v a b l
  | joinX h u v a b l r => exact k_joinX_safe h u v a b l r
  | joinY h u v a b l r p => exact k_joinY_safe h u v a b l r p
  | joinHit h u v c s t => exact k_joinHit_safe h u v c s t
  | splitOn => exact k_splitOn_safe
  | changeL h u v old y a b => exact k_changeL_safe h u v old y a b
  | changeR h u v old y a b l => exact k_changeR_safe h u v old y a b l
  | choice h test n a b rest => exact k_choice_safe h test n a b rest
  | emitR h test n a k => exact k_emitR_safe h test n a k
  | emitL r => exact k_emitL_safe r
  | sendR h a n p => exact k_sendR_safe h a n p
  | sendL r d => exact k_sendL_safe r d
  | planL d n => exact k_planL_safe d n
  | planR k l d => exact k_planR_safe k l d
  | planned h s copy time => exact k_planned_safe h s copy time
  | compiled copy time ticks => exact k_compiled_safe copy time ticks
  | compile h s copy => exact k_compile_safe h s copy
  | cons i => exact k_cons_safe i
  | listedL h n p => exact k_listedL_safe h n p
  | listedR xs => exact k_listedR_safe xs
  | partition i left => exact k_partition_safe i left
  | divide w z x l r h s => exact k_divide_safe w z x l r h s
  | madeL w z x r ys base s => exact k_madeL_safe w z x r ys base s
  | madeR w z x l base d => exact k_madeR_safe w z x l base d
  | height w z x h l r base d => exact k_height_safe w z x h l r base d
  | makeNode x l r d => exact k_makeNode_safe x l r d
  | newHeight w z x h a base l r y size => exact k_newHeight_safe w z x h a base l r y size
  | repaired x l r y size => exact k_repaired_safe x l r y size
  | editL h w z x old s right => exact k_editL_safe h w z x old s right
  | editPoint w z x h old s l r d => exact k_editPoint_safe w z x h old s l r d
  | editR w z x old s left => exact k_editR_safe w z x old s left
  | rebuild w z t h s => exact k_rebuild_safe w z t h s
  | moveL x old right => exact k_moveL_safe x old right
  | moveR x old left => exact k_moveR_safe x old left
  | sweepL g x r old rest base s => exact k_sweepL_safe g x r old rest base s
  | sweepR g x old base left d => exact k_sweepR_safe g x old base left d
  | collected h n p => exact k_collected_safe h n p
  | reframed w path t rank old => exact k_reframed_safe w path t rank old
  | saved rank p d => exact k_saved_safe rank p d
  | evacuated g t rank old => exact k_evacuated_safe g t rank old
  | found w t i h n p rank old => exact k_found_safe w t i h n p rank old
  | popped w t i rank old => exact k_popped_safe w t i rank old
  | updated rank p d => exact k_updated_safe rank p d
  | carryJobs w t h r xs n p => exact k_carryJobs_safe w t h r xs n p
  | carryNext w t h r n p => exact k_carryNext_safe w t h r n p
  | assignL s => exact k_assignL_safe s
  | assignR s => exact k_assignR_safe s
  | tabulate w i => exact k_tabulate_safe w i
  | bisect i => exact k_bisect_safe i
  | cut d => exact k_cut_safe d
  | sortL d ys => exact k_sortL_safe d ys
  | sortR xs => exact k_sortR_safe xs
  | map x => exact k_map_safe x
  | split x => exact k_split_safe x
  | select d => exact k_select_safe d
  | selectL d x ys => exact k_selectL_safe d x ys
  | selectR x l => exact k_selectR_safe x l
  | flatL x r => exact k_flatL_safe x r
  | flatR xs x => exact k_flatR_safe xs x
  | inject x => exact k_inject_safe x
  | replaced => exact k_replaced_safe
  | inserted => exact k_inserted_safe
  | insertL y r => exact k_insertL_safe y r
  | insertR y l => exact k_insertR_safe y l
  | retire r => exact k_retire_safe r
  | sorted w xs => exact k_sorted_safe w xs
  | keys w xs => exact k_keys_safe w xs
  | spatial w xs => exact k_spatial_safe w xs
  | dictionary t => exact k_dictionary_safe t
  | insertedAt w t s i => exact k_insertedAt_safe w t s i
  | retired w s i t path => exact k_retired_safe w s i t path
  | assigned t path => exact k_assigned_safe t path
  | routed w h p i => exact k_routed_safe w h p i
  | located w h c => exact k_located_safe w h c
  | removed w t h p i => exact k_removed_safe w t h p i
  | ready w t s xs path => exact k_ready_safe w t s xs path
  | final t s d => exact k_final_safe t s d
  | setup w xs => exact k_setup_safe w xs
  | opened t s rank => exact k_opened_safe t s rank
  | reset w => exact k_reset_safe w
  | refresh t s => exact k_refresh_safe t s
  | width => exact k_width_safe
  | report => exact k_report_safe
  | started w xs => exact k_started_safe w xs
  | staged w s e => exact k_staged_safe w s e
  | start => exact k_start_safe
  | settle w age seed delta => exact k_settle_safe w age seed delta
  | install age dropped mid retired => exact k_install_safe age dropped mid retired
  | finish h c age seed delta dropped mid retired => exact k_finish_safe h c age seed delta dropped mid retired

theorem lift {s : Stack τ .finished a} {x : Instr τ a}
    (good : Good b x) (held : stackOK b s) :
    ∃ c, Shift b .finished c ∧ valid c (.live x s) := by
  obtain ⟨c,mv,u⟩ := good
  obtain ⟨v,j⟩ := stack_extend held mv
  exact ⟨c,j,u,v⟩

theorem transition {x : Config τ .finished} (ok : valid b x) :
    ∃ c, Shift b .finished c ∧ valid c (next (program τ) x) := by
  cases x with
  | halt => exact ⟨_,.stay _,ok⟩
  | live i s =>
    obtain ⟨u,v⟩ := ok
    cases i with
    | go q => exact lift (dispatch_ok q b u) v
    | push q k => exact ⟨_,.stay _,u.1,u.2,v⟩
    | ret y =>
      cases s with
      | empty => exact ⟨_,.stay _,u⟩
      | more k s => exact lift (resume_ok k b y v.1 u) v.2

end Storage
end Engine
end Interval.Live
