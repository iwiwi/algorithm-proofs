module

public import Interval.RegisterOperations

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

variable {a d : Port} {σ : Scale} {δ : Nat}

theorem dispatch_fits (q : Req τ a) : Start σ δ q := by
  cases q with
  | first x0 x1 x2 x3 => exact op_first_fits x0 x1 x2 x3
  | border x0 x1 x2 x3 => exact op_border_fits x0 x1 x2 x3
  | meld x0 x1 x2 x3 x4 => exact op_meld_fits x0 x1 x2 x3 x4
  | clip x0 x1 x2 x3 x4 => exact op_clip_fits x0 x1 x2 x3 x4
  | merge x0 x1 x2 x3 => exact op_merge_fits x0 x1 x2 x3
  | dye x0 x1 x2 x3 => exact op_dye_fits x0 x1 x2 x3
  | spread x0 x1 x2 x3 x4 => exact op_spread_fits x0 x1 x2 x3 x4
  | mask x0 x1 x2 x3 => exact op_mask_fits x0 x1 x2 x3
  | fuse x0 x1 x2 x3 => exact op_fuse_fits x0 x1 x2 x3
  | slice x0 x1 x2 x3 => exact op_slice_fits x0 x1 x2 x3
  | assemble x0 x1 x2 => exact op_assemble_fits x0 x1 x2
  | point x0 x1 x2 x3 => exact op_point_fits x0 x1 x2 x3
  | inverse x0 x1 x2 x3 x4 x5 => exact op_inverse_fits x0 x1 x2 x3 x4 x5
  | suffix x0 x1 x2 x3 x4 => exact op_suffix_fits x0 x1 x2 x3 x4
  | prefixPart x0 x1 x2 x3 x4 => exact op_prefixPart_fits x0 x1 x2 x3 x4
  | span x0 x1 x2 x3 x4 => exact op_span_fits x0 x1 x2 x3 x4
  | locate x0 x1 x2 x3 => exact op_locate_fits x0 x1 x2 x3
  | earlier x0 x1 x2 x3 x4 => exact op_earlier_fits x0 x1 x2 x3 x4
  | tall x0 x1 x2 => exact op_tall_fits x0 x1 x2
  | observe x0 x1 x2 x3 => exact op_observe_fits x0 x1 x2 x3
  | seek x0 x1 x2 x3 => exact op_seek_fits x0 x1 x2 x3
  | ask x0 x1 x2 x3 x4 x5 => exact op_ask_fits x0 x1 x2 x3 x4 x5
  | probe x0 x1 x2 x3 x4 => exact op_probe_fits x0 x1 x2 x3 x4
  | both x0 x1 x2 x3 x4 x5 => exact op_both_fits x0 x1 x2 x3 x4 x5
  | joinTest x0 x1 x2 x3 x4 => exact op_joinTest_fits x0 x1 x2 x3 x4
  | changeTest x0 x1 x2 x3 x4 x5 x6 => exact op_changeTest_fits x0 x1 x2 x3 x4 x5 x6
  | emit x0 x1 x2 x3 x4 x5 => exact op_emit_fits x0 x1 x2 x3 x4 x5
  | send x0 x1 x2 x3 x4 => exact op_send_fits x0 x1 x2 x3 x4
  | plan x0 x1 x2 => exact op_plan_fits x0 x1 x2
  | compile x0 x1 x2 x3 => exact op_compile_fits x0 x1 x2 x3
  | repair x0 x1 x2 x3 x4 x5 => exact op_repair_fits x0 x1 x2 x3 x4 x5
  | copy x0 x1 x2 x3 => exact op_copy_fits x0 x1 x2 x3
  | append x0 x1 => exact op_append_fits x0 x1
  | enumerate x0 x1 x2 => exact op_enumerate_fits x0 x1 x2
  | partition x0 x1 => exact op_partition_fits x0 x1
  | construct x0 x1 x2 x3 x4 x5 => exact op_construct_fits x0 x1 x2 x3 x4 x5
  | rejoin x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact op_rejoin_fits x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  | revise x0 x1 x2 x3 x4 x5 x6 => exact op_revise_fits x0 x1 x2 x3 x4 x5 x6
  | move x0 x1 x2 x3 x4 x5 x6 => exact op_move_fits x0 x1 x2 x3 x4 x5 x6
  | sweep x0 x1 x2 x3 x4 => exact op_sweep_fits x0 x1 x2 x3 x4
  | owns x0 x1 x2 x3 => exact op_owns_fits x0 x1 x2 x3
  | collect x0 x1 x2 => exact op_collect_fits x0 x1 x2
  | reframe x0 x1 x2 x3 x4 x5 => exact op_reframe_fits x0 x1 x2 x3 x4 x5
  | evacuate x0 x1 x2 x3 x4 => exact op_evacuate_fits x0 x1 x2 x3 x4
  | pop x0 x1 x2 x3 x4 x5 => exact op_pop_fits x0 x1 x2 x3 x4 x5
  | push x0 x1 x2 x3 x4 x5 => exact op_push_fits x0 x1 x2 x3 x4 x5
  | carry x0 x1 x2 x3 x4 x5 x6 => exact op_carry_fits x0 x1 x2 x3 x4 x5 x6
  | lookup x0 x1 x2 => exact op_lookup_fits x0 x1 x2
  | assign x0 x1 x2 x3 => exact op_assign_fits x0 x1 x2 x3
  | tabulate x0 x1 => exact op_tabulate_fits x0 x1
  | bisect x0 x1 => exact op_bisect_fits x0 x1
  | weave x0 x1 => exact op_weave_fits x0 x1
  | sort x0 x1 => exact op_sort_fits x0 x1
  | map x0 => exact op_map_fits x0
  | split x0 x1 => exact op_split_fits x0 x1
  | select x0 x1 => exact op_select_fits x0 x1
  | flatten x0 => exact op_flatten_fits x0
  | concat x0 x1 => exact op_concat_fits x0 x1
  | inject x0 x1 => exact op_inject_fits x0 x1
  | replace x0 x1 => exact op_replace_fits x0 x1
  | insert x0 x1 => exact op_insert_fits x0 x1
  | retire x0 x1 => exact op_retire_fits x0 x1
  | setup x0 x1 => exact op_setup_fits x0 x1
  | route x0 x1 x2 x3 => exact op_route_fits x0 x1 x2 x3
  | stage x0 x1 x2 x3 => exact op_stage_fits x0 x1 x2 x3
  | build x0 x1 => exact op_build_fits x0 x1
  | reset x0 x1 x2 => exact op_reset_fits x0 x1 x2
  | refresh x0 x1 => exact op_refresh_fits x0 x1
  | width x0 x1 => exact op_width_fits x0 x1
  | read x0 x1 => exact op_read_fits x0 x1
  | init x0 x1 => exact op_init_fits x0 x1
  | edit x0 x1 x2 => exact op_edit_fits x0 x1 x2
  | query x0 => exact op_query_fits x0

theorem resume_fits (k : Frame τ a d) (v : Payload τ a) : Finish σ δ k v := by
  cases k with
  | boundary x0 => exact k_boundary_fits x0 v
  | balanceL x0 x1 => exact k_balanceL_fits x0 x1 v
  | balanceR x0 x1 => exact k_balanceR_fits x0 x1 v
  | increase x0 => exact k_increase_fits x0 v
  | clipJoin x0 x1 x2 => exact k_clipJoin_fits x0 x1 x2 v
  | seam x0 x1 x2 x3 => exact k_seam_fits x0 x1 x2 x3 v
  | cross x0 x1 x2 x3 => exact k_cross_fits x0 x1 x2 x3 v
  | trimmed x0 x1 x2 => exact k_trimmed_fits x0 x1 x2 v
  | fill x0 x1 x2 x3 => exact k_fill_fits x0 x1 x2 x3 v
  | dyed x0 x1 x2 x3 => exact k_dyed_fits x0 x1 x2 x3 v
  | coat x0 x1 x2 => exact k_coat_fits x0 x1 x2 v
  | coated x0 x1 x2 => exact k_coated_fits x0 x1 x2 v
  | sampleMask x0 x1 x2 x3 => exact k_sampleMask_fits x0 x1 x2 x3 v
  | selected x0 x1 x2 x3 x4 x5 => exact k_selected_fits x0 x1 x2 x3 x4 x5 v
  | fuseFull x0 x1 x2 => exact k_fuseFull_fits x0 x1 x2 v
  | fuseMask x0 x1 => exact k_fuseMask_fits x0 x1 v
  | sliceFull x0 x1 x2 x3 => exact k_sliceFull_fits x0 x1 x2 x3 v
  | sliceMask x0 x1 x2 x3 x4 => exact k_sliceMask_fits x0 x1 x2 x3 x4 v
  | sliceBase x0 x1 x2 => exact k_sliceBase_fits x0 x1 x2 v
  | halfL x0 x1 x2 x3 => exact k_halfL_fits x0 x1 x2 x3 v
  | halfR x0 x1 x2 x3 x4 => exact k_halfR_fits x0 x1 x2 x3 x4 v
  | assembledL x0 x1 x2 x3 => exact k_assembledL_fits x0 x1 x2 x3 v
  | assembledR x0 x1 x2 => exact k_assembledR_fits x0 x1 x2 v
  | united x0 => exact k_united_fits x0 v
  | suffix x0 x1 x2 x3 => exact k_suffix_fits x0 x1 x2 x3 v
  | pick x0 => exact k_pick_fits x0 v
  | firstHit x0 x1 x2 => exact k_firstHit_fits x0 x1 x2 v
  | isSome => exact k_isSome_fits v
  | atPoint x0 x1 x2 => exact k_atPoint_fits x0 x1 x2 v
  | atJob x0 => exact k_atJob_fits x0 v
  | threshold x0 x1 x2 x3 => exact k_threshold_fits x0 x1 x2 x3 v
  | later x0 => exact k_later_fits x0 v
  | filter x0 => exact k_filter_fits x0 v
  | last => exact k_last_fits v
  | probeFirst x0 x1 x2 x3 x4 => exact k_probeFirst_fits x0 x1 x2 x3 x4 v
  | probeSecond x0 x1 x2 x3 x4 x5 => exact k_probeSecond_fits x0 x1 x2 x3 x4 x5 v
  | probeHit x0 x1 x2 x3 => exact k_probeHit_fits x0 x1 x2 x3 v
  | probeValue => exact k_probeValue_fits v
  | probeL x0 x1 x2 x3 => exact k_probeL_fits x0 x1 x2 x3 v
  | probeR x0 x1 x2 x3 x4 => exact k_probeR_fits x0 x1 x2 x3 x4 v
  | both x0 x1 x2 => exact k_both_fits x0 x1 x2 v
  | joinL x0 x1 x2 x3 x4 => exact k_joinL_fits x0 x1 x2 x3 x4 v
  | joinR x0 x1 x2 x3 x4 x5 => exact k_joinR_fits x0 x1 x2 x3 x4 x5 v
  | joinX x0 x1 x2 x3 x4 x5 x6 => exact k_joinX_fits x0 x1 x2 x3 x4 x5 x6 v
  | joinY x0 x1 x2 x3 x4 x5 x6 x7 => exact k_joinY_fits x0 x1 x2 x3 x4 x5 x6 x7 v
  | joinHit x0 x1 x2 x3 x4 x5 => exact k_joinHit_fits x0 x1 x2 x3 x4 x5 v
  | splitOn => exact k_splitOn_fits v
  | changeL x0 x1 x2 x3 x4 x5 x6 => exact k_changeL_fits x0 x1 x2 x3 x4 x5 x6 v
  | changeR x0 x1 x2 x3 x4 x5 x6 x7 => exact k_changeR_fits x0 x1 x2 x3 x4 x5 x6 x7 v
  | choice x0 x1 x2 x3 x4 x5 => exact k_choice_fits x0 x1 x2 x3 x4 x5 v
  | emitR x0 x1 x2 x3 x4 => exact k_emitR_fits x0 x1 x2 x3 x4 v
  | emitL x0 => exact k_emitL_fits x0 v
  | sendR x0 x1 x2 x3 => exact k_sendR_fits x0 x1 x2 x3 v
  | sendL x0 x1 => exact k_sendL_fits x0 x1 v
  | planL x0 x1 => exact k_planL_fits x0 x1 v
  | planR x0 x1 x2 => exact k_planR_fits x0 x1 x2 v
  | planned x0 x1 x2 x3 => exact k_planned_fits x0 x1 x2 x3 v
  | compiled x0 x1 x2 => exact k_compiled_fits x0 x1 x2 v
  | compile x0 x1 x2 => exact k_compile_fits x0 x1 x2 v
  | cons x0 => exact k_cons_fits x0 v
  | listedL x0 x1 x2 => exact k_listedL_fits x0 x1 x2 v
  | listedR x0 => exact k_listedR_fits x0 v
  | partition x0 x1 => exact k_partition_fits x0 x1 v
  | divide x0 x1 x2 x3 x4 x5 x6 => exact k_divide_fits x0 x1 x2 x3 x4 x5 x6 v
  | madeL x0 x1 x2 x3 x4 x5 x6 => exact k_madeL_fits x0 x1 x2 x3 x4 x5 x6 v
  | madeR x0 x1 x2 x3 x4 x5 => exact k_madeR_fits x0 x1 x2 x3 x4 x5 v
  | height x0 x1 x2 x3 x4 x5 x6 x7 => exact k_height_fits x0 x1 x2 x3 x4 x5 x6 x7 v
  | makeNode x0 x1 x2 x3 => exact k_makeNode_fits x0 x1 x2 x3 v
  | newHeight x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact k_newHeight_fits x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 v
  | repaired x0 x1 x2 x3 x4 => exact k_repaired_fits x0 x1 x2 x3 x4 v
  | editL x0 x1 x2 x3 x4 x5 x6 => exact k_editL_fits x0 x1 x2 x3 x4 x5 x6 v
  | editPoint x0 x1 x2 x3 x4 x5 x6 x7 x8 => exact k_editPoint_fits x0 x1 x2 x3 x4 x5 x6 x7 x8 v
  | editR x0 x1 x2 x3 x4 x5 => exact k_editR_fits x0 x1 x2 x3 x4 x5 v
  | rebuild x0 x1 x2 x3 x4 => exact k_rebuild_fits x0 x1 x2 x3 x4 v
  | moveL x0 x1 x2 => exact k_moveL_fits x0 x1 x2 v
  | moveR x0 x1 x2 => exact k_moveR_fits x0 x1 x2 v
  | sweepL x0 x1 x2 x3 x4 x5 x6 => exact k_sweepL_fits x0 x1 x2 x3 x4 x5 x6 v
  | sweepR x0 x1 x2 x3 x4 x5 => exact k_sweepR_fits x0 x1 x2 x3 x4 x5 v
  | collected x0 x1 x2 => exact k_collected_fits x0 x1 x2 v
  | reframed x0 x1 x2 x3 x4 => exact k_reframed_fits x0 x1 x2 x3 x4 v
  | saved x0 x1 x2 => exact k_saved_fits x0 x1 x2 v
  | evacuated x0 x1 x2 x3 => exact k_evacuated_fits x0 x1 x2 x3 v
  | found x0 x1 x2 x3 x4 x5 x6 x7 => exact k_found_fits x0 x1 x2 x3 x4 x5 x6 x7 v
  | popped x0 x1 x2 x3 x4 => exact k_popped_fits x0 x1 x2 x3 x4 v
  | updated x0 x1 x2 => exact k_updated_fits x0 x1 x2 v
  | carryJobs x0 x1 x2 x3 x4 x5 x6 => exact k_carryJobs_fits x0 x1 x2 x3 x4 x5 x6 v
  | carryNext x0 x1 x2 x3 x4 x5 => exact k_carryNext_fits x0 x1 x2 x3 x4 x5 v
  | assignL x0 => exact k_assignL_fits x0 v
  | assignR x0 => exact k_assignR_fits x0 v
  | tabulate x0 x1 => exact k_tabulate_fits x0 x1 v
  | bisect x0 => exact k_bisect_fits x0 v
  | cut x0 => exact k_cut_fits x0 v
  | sortL x0 x1 => exact k_sortL_fits x0 x1 v
  | sortR x0 => exact k_sortR_fits x0 v
  | map x0 => exact k_map_fits x0 v
  | split x0 => exact k_split_fits x0 v
  | select x0 => exact k_select_fits x0 v
  | selectL x0 x1 x2 => exact k_selectL_fits x0 x1 x2 v
  | selectR x0 x1 => exact k_selectR_fits x0 x1 v
  | flatL x0 x1 => exact k_flatL_fits x0 x1 v
  | flatR x0 x1 => exact k_flatR_fits x0 x1 v
  | inject x0 => exact k_inject_fits x0 v
  | replaced => exact k_replaced_fits v
  | inserted => exact k_inserted_fits v
  | insertL x0 x1 => exact k_insertL_fits x0 x1 v
  | insertR x0 x1 => exact k_insertR_fits x0 x1 v
  | retire x0 => exact k_retire_fits x0 v
  | sorted x0 x1 => exact k_sorted_fits x0 x1 v
  | keys x0 x1 => exact k_keys_fits x0 x1 v
  | spatial x0 x1 => exact k_spatial_fits x0 x1 v
  | dictionary x0 => exact k_dictionary_fits x0 v
  | insertedAt x0 x1 x2 x3 => exact k_insertedAt_fits x0 x1 x2 x3 v
  | retired x0 x1 x2 x3 x4 => exact k_retired_fits x0 x1 x2 x3 x4 v
  | assigned x0 x1 => exact k_assigned_fits x0 x1 v
  | routed x0 x1 x2 x3 => exact k_routed_fits x0 x1 x2 x3 v
  | located x0 x1 x2 => exact k_located_fits x0 x1 x2 v
  | removed x0 x1 x2 x3 x4 => exact k_removed_fits x0 x1 x2 x3 x4 v
  | ready x0 x1 x2 x3 x4 => exact k_ready_fits x0 x1 x2 x3 x4 v
  | final x0 x1 x2 => exact k_final_fits x0 x1 x2 v
  | setup x0 x1 => exact k_setup_fits x0 x1 v
  | opened x0 x1 x2 => exact k_opened_fits x0 x1 x2 v
  | reset x0 => exact k_reset_fits x0 v
  | refresh x0 x1 => exact k_refresh_fits x0 x1 v
  | width => exact k_width_fits v
  | report => exact k_report_fits v
  | started x0 x1 => exact k_started_fits x0 x1 v
  | staged x0 x1 x2 => exact k_staged_fits x0 x1 x2 v
  | start => exact k_start_fits v
  | settle x0 x1 x2 x3 => exact k_settle_fits x0 x1 x2 x3 v
  | install x0 x1 x2 x3 => exact k_install_fits x0 x1 x2 x3 v
  | finish x0 x1 x2 x3 x4 x5 x6 x7 => exact k_finish_fits x0 x1 x2 x3 x4 x5 x6 x7 v

structure RoomAt (σ : Scale) (x : Config τ .finished) : Prop where
  words : (Counter.total x).sum + 2 ≤ σ.cap
  shift : (Counter.total x).shift ≤ σ.bits
  space : scratch x + 2 ≤ σ.cap
  banks : ∃ b, BanksFit σ b ∧ valid b x

theorem step {x : Config τ .finished} (ok : RoomAt σ x) (lit : 2 ≤ δ+1)
    (a : fields σ δ x) (b : fields σ (δ+1) x) : fields σ (δ+1) (next (program τ) x) := by
  obtain ⟨words,bits,sp,q,sized,seen⟩ := ok
  cases x with
  | halt => exact b
  | live i s =>
    cases i with
    | go p =>
      refine ⟨dispatch_fits p ⟨lit,b.1,?_,?_,?_,q,sized,seen.1⟩,b.2⟩
      all_goals simp only [Counter.total,Counter.command,Counter.Amount.add,scratch,Instr.space]
        at words bits sp
      all_goals omega
    | push p k => exact ⟨b.1.1,b.1.2,b.2⟩
    | ret v =>
      cases s with
      | empty => exact b.1
      | more k s =>
        refine ⟨resume_fits k v ⟨lit,b.2.1,b.1,a.2.1,a.1,?_,?_,?_,
          q,sized,seen.2.1,seen.1⟩,b.2.2⟩
        all_goals
          simp only [Counter.total,Counter.command,Counter.stack,Counter.Amount.add,
            scratch,Instr.space,Stack.space,Frame.charge] at words bits sp
          omega

theorem grow {x : Config τ .finished} {i : Nat} (ok : RoomAt σ x)
    (r : ∀ δ, i+2 ≤ δ → fields σ δ x) :
    ∀ δ, i+1+2 ≤ δ → fields σ δ (next (program τ) x) := by
  intro δ le
  cases δ with
  | zero => omega
  | succ d => exact step ok (by omega) (r _ (by omega)) (r _ (by omega))

end Registers
end Engine
end Interval.Live
