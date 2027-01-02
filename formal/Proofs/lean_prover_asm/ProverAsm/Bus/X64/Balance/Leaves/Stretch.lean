module

public import ProverAsm.Bus.X64.Balance.Leaves.Enter
import ProverAsm.Heavy

/-!
# The dispatch of the leaves (x86-64)

`to_filled`: from the cut with the tasks (directive 2457, `AtTasks`) each run comes to the cut after the dispatch (directive 2588, `AtFilled`), or the process ends at a refused allocation of a claim's `LeafBlock::fill`. The claims are
the premise `LeavesRun`.
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Pool.Leaves
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

public section

/-! ## The levels after the tasks -/

theorem levelAt_get (v : Levels) (k l : Nat) : levelAt v k l = v.get k l := by
  rcases k with _ | _ | k <;> rfl

theorem levels1_size (a : BalanceArgs) (s : BusState) (k l : Nat) : (levelAt (levels1 a s) k l).size = (levelAt (levels0 a s) k l).size := by
  rw [levelAt_get, levelAt_get]
  unfold levels1
  generalize levels0 a s = v
  induction tasksM a s generalizing v with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, ih, size_runTask]

theorem levBlocks1 (a : BalanceArgs) (s : BusState) (V : Lev) : levBlocks V (levels1 a s) = levBlocks V (levels0 a s) := by
  unfold levBlocks levCap
  simp only [levels1_size]

/-- What the dispatch writes in the frame. -/
@[expose] def dispL : List (Nat × Nat) := [(16, 24), (32, 36)]

theorem dispL_clear {o n : Nat} (h : 40 ≤ o) : clear dispL o n = true := by
  simp only [clear, dispL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  omega

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ2 : RtState} {lines l2 : Nat → BitVec 64 × Nat} {m m' : MachineData} {st s0 : MachineState}
  {k kf Sr Sl Sd : Nat} {q : BitVec 64}

/-- **A block of the cut that is no level's buffer** has no byte of a level's. -/
theorem rest_level (hA : AtTasks c F B V G ts s sp σ' lines m) {b : BitVec 64 × Nat} (hb : b ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ ReadBlocks c B G ts s) (hq : InRange b.1 b.2 q) : ¬ InRegions (levBlocks V (levels0 c.a s)) q := by
  rintro ⟨x, hx, hin⟩
  have own := hA.base.body.call.own
  have hxo := levBlocks_own (F := F) (B := B) (G := G) (ts := ts) hx
  have w := (own.stack x hxo).1
  obtain ⟨-, p2, p3⟩ := List.pairwise_append.mp own.apart
  rcases List.mem_append.mp hb with hb | hb
  · exact not_both_of_apart (p3 b hb x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) (own.stack b (List.mem_append_left _ hb)).1 w hq hin
  · have w' := (own.stack b (readBlocks_own hb)).1
    obtain ⟨q1, -, q3⟩ := List.pairwise_append.mp p2
    obtain ⟨r1, -, r3⟩ := List.pairwise_append.mp q1
    obtain ⟨-, -, t3⟩ := List.pairwise_append.mp r1
    rcases List.mem_append.mp hb with hb | hb
    · exact not_both_of_apart (t3 b hb x hx) w' w hq hin
    · rcases List.mem_append.mp hb with hb | hb
      · exact not_both_of_apart (r3 x (List.mem_append_right _ hx) b hb) w w' hin hq
      · exact not_both_of_apart (q3 x (List.mem_append_left _ (List.mem_append_right _ hx)) b hb) w w' hin hq

/-- **The levels hold what the tasks write**, in a memory with the job's bytes after the tasks. -/
theorem levels_written (hE : AtEntry c) (hS : 2456 ≤ c.S) (hA : AtTasks c F B V G ts s sp σ' lines m) {d d' : DataMem} (hval : ∀ q, (workOf c B V G ts s).J q → d'.get? q = (loopEff (workOf c B V G ts s).task (workOf c B V G ts s).all d).get? q)
    {l s' : Nat} (hl : l < 3) (hs : s' < 3) (hm : Mapped d' (V l s') (24 * (levelAt (levels0 c.a s) l s').size)) : SlotsAt d' (V l s') (levelAt (levels1 c.a s) l s') := by
  have U := jobOf_use hE hS hA
  have h1 := hE.home.rsp
  have hmap : ∀ q, LeavesJ (jobOf c B V G ts s) q → (m.dmem.get? q).isSome := fun q hq ↦ (use_byte (Sr := 0) hE.home hA.base.body.call (by omega) (by omega) (by decide) U hq).1
  have inv := jobOf_inv hE hS hA (fun _ _ ↦ rfl) hmap
  have hz := levels1_size c.a s l s'
  refine ⟨by rw [hz]; exact (hA.levels l hl s' hs).2.1, by rw [hz]; exact hm, fun i hi v hv ↦ ?_⟩
  have h : ((afterTasks (lbsOf c.a s) (allCols c.a) (levels0 c.a s)).get l s')[i]? = some (some v) := by
    have e := (Array.getElem?_eq_getElem hi).trans (congrArg some hv)
    rw [levelAt_get] at e
    exact e
  have h0 : ((levels0 c.a s).get l s')[i]? ≠ some (some v) := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> simp only [Levels.get, levels0, Array.getElem?_replicate] <;> split <;> simp
  obtain ⟨t, ht, hw⟩ := task_written (tiling_leafBlocks (sidesM c.a s) c.a.cols.length (sides_offsets c.a s)) hl h0 h
  rw [allCols_eq] at hw
  obtain ⟨g1, g2⟩ := slots_written (y := jobOf c B V G ts s) (levelsFit_of inv) jobOf_apart (fun l hl s1 hs1 l' hl' s2 hs2 hne ↦ levels_apart hA hl hs1 hl' hs2 hne) hl hs (t := t) ht hw d
  intro j hj
  have hj' : j < 24 := by rwa [eBytes_length] at hj
  exact (hval _ (.inr (g1 j hj'))).trans (g2 j hj)

/-- **The cut after the dispatch.** -/
theorem filled_of_ran (hE : AtEntry c) (hS : 2464 ≤ c.S) (hSr : Sr + 2456 ≤ c.S) (hA : AtTasks c F B V G ts s sp σ' lines m)
    (R : Ran c.rt c.S Sr 2456 c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines
      (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) site.frW (workOf c B V G ts s) m σ2 l2 m') : AtFilled c F B V G ts s sp σ2 l2 m' := by
  have H := hE.home
  have h1 := H.rsp
  have h2 := hE.args.wrap
  have b := hA.base.body
  have hk0 : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc 2456 c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines _ m := b.call
  have U := jobOf_use hE (by omega) hA
  have b' : Body c σ2 l2 (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) 0 m' := ⟨R.kept, holeKept_trans b.hole R.hole⟩
  have rest : ∀ {x}, x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ ReadBlocks c B G ts s → x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) := fun hx ↦
    (List.mem_append.mp hx).elim (List.mem_append_left _) readBlocks_own
  have slotsIn : ∀ x ∈ site.frW, x = (32, 4) ∨ x = (16, 8) := fun x hx ↦ by simpa [site] using hx
  have hbs : ∀ x ∈ psRegion c :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ ReadBlocks c B G ts s), x = psRegion c ∨ x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) :=
    fun x hx ↦ (List.mem_cons.mp hx).imp_right rest
  have hst : Stay c dispL (psRegion c :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ ReadBlocks c B G ts s)) m m' := by
    refine stay_disp hE b hS hSr R.same (fun o ho hx ↦ ?_) hbs fun x hx q hq hw ↦ ?_
    · have hst := (slot_cases H hE.args (F := 2456) (by omega) (o := o) (by omega)).1
      rcases hx with hx | ⟨x, hx, hin⟩
      · obtain ⟨x, hx, hin⟩ := U.wr _ hx
        exact absurd (hk0.own_src hx hin) fun h ↦ h.elim hst.1 fun ⟨r, hr, h⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, h⟩
      · have e := H.slot_nat h2 (F := 2456) (o := o) (by omega) (by omega)
        have e : (bf c.m0 o).toNat = (rspOf c.m0).toNat - 2456 + o := e
        rcases slotsIn x hx with rfl | rfl
        · have e1 : (slot c.m0 2456 32).toNat = (rspOf c.m0).toNat - 2456 + 32 := H.slot_nat h2 (by omega) (by omega)
          have hin := (inRange_iff (by simp only; rw [e1]; omega)).mp hin
          exact ⟨(32, 36), by decide, by simp only at hin ⊢; omega, by simp only at hin ⊢; omega⟩
        · have e1 : (slot c.m0 2456 16).toNat = (rspOf c.m0).toNat - 2456 + 16 := H.slot_nat h2 (by omega) (by omega)
          have hin := (inRange_iff (by simp only; rw [e1]; omega)).mp hin
          exact ⟨(16, 24), by decide, by simp only at hin ⊢; omega, by simp only at hin ⊢; omega⟩
    · rcases hw with hw | ⟨y, hy, hin⟩
      · have ho := out_block hA hw
        rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨z, hz, hin⟩ := ho
          exact hk0.own_ps H (levBlocks_own hz) hin hq
        · exact rest_level hA hx hq ho
      · refine mine_stk hE b hbs hx hq (H.stkR.mpr ?_)
        rcases slotsIn y hy with rfl | rfl
        · have e1 : (slot c.m0 2456 32).toNat = (rspOf c.m0).toNat - 2456 + 32 := H.slot_nat h2 (by omega) (by omega)
          have hin := (inRange_iff (by simp only; rw [e1]; omega)).mp hin
          simp only at hin
          omega
        · have e1 : (slot c.m0 2456 16).toNat = (rspOf c.m0).toNat - 2456 + 16 := H.slot_nat h2 (by omega) (by omega)
          have hin := (inRange_iff (by simp only; rw [e1]; omega)).mp hin
          simp only at hin
          omega
  have rd : ∀ {x}, x ∈ ReadBlocks c B G ts s → x ∈ psRegion c :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ ReadBlocks c B G ts s) := fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  refine ⟨?_, blocksOk_keep hE b b' hA.blocks hst (by decide) fun x hx ↦ rd (List.mem_append_left _ hx), fun l hl s' hs' ↦ ?_, groupsOk_keep hA.groups hst (by decide) fun x hx ↦ rd (List.mem_append_right _ (List.mem_append_left _ hx)),
    tasksOk_keep hA.tasks hst (by decide) fun x hx ↦ rd (List.mem_append_right _ (List.mem_append_right _ hx))⟩
  · rw [levBlocks1]
    exact base_keep hE hA.base b' hst (by decide) List.mem_cons_self fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  · obtain ⟨g1, g2⟩ := hA.levels l hl s' hs'
    have hz := levels1_size c.a s l s'
    have ho : 736 ≤ levOff l ∧ levOff l ≤ 976 := by unfold levOff; split <;> omega
    obtain ⟨d, -, hval⟩ := R.val
    refine ⟨?_, levels_written hE (by omega) hA hval hl hs' ?_⟩
    · have := g1.keep (hst.eqs (o := levOff l + 24 * s') (n := 24) (dispL_clear (by omega)) (by omega))
      unfold levCap at this ⊢
      rw [hz]
      exact this
    · refine (held_region b' (own := _) (held_vb (b := (V l s', levCap (levels0 c.a s) l s')) (fun x hx ↦ levBlocks_own ?_) g1.le)).1
      exact List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, List.mem_flatMap.mpr ⟨s', List.mem_range.mpr hs', hx⟩⟩

/-! ## The stretch -/

omit [Host] in
theorem vt_region [Kraken.Labels] : (addrOf buildLeavesVtableLabel, vtableCall + 8) ∈ roRs :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(buildLeavesVtableLabel, vtableCall + 8), by simp [dispatchVtables, balanceVtables], rfl⟩)

/-- The job's vtable holds the trampoline. -/
theorem vt_slot (hE : AtEntry c) : VtableSlotAt c.m0.dmem (addrOf buildLeavesVtableLabel) vtableCall (Kraken.label! buildLeavesEntryLabel) := by
  have hv := hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact hv (buildLeavesVtableLabel, buildLeavesEntryLabel) (by simp [balanceVtables, buildLeavesEntryLabel])

/-- **The dispatch of the leaves' job.** `Sl` bytes of stack for the library, `Sd` for a claim and for `drain`. Conditions not shown together: no example state at directive 2457 is built, and `LeavesRun` is a premise. -/
theorem to_filled (hp : Placed code k) (hE : AtEntry c) (hpc : st.pc = Host.addrOf (k + 2457)) (hA : AtTasks c F B V G ts s sp σ' lines st.data) (htls : TlsGetAddrSpec c.rt Sl c.tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hrun : LeavesRun c.rt Sd kf c.cell) (L : LoneLib c.rt c.tb) (hex : AllocExits (leafCalls kf)) (hSl : Sl + 2464 ≤ c.S) (hSd : Sd + 3232 ≤ c.S) (hbud : c.rt.budget ≤ Sd + 128) :
    Eventually (step1 Host.exe) (fun st' ↦ ClaimNull (leafCalls kf) st' ∨ st'.pc = Host.addrOf (k + 2588) ∧ ∃ σ2 l2, AtFilled c F B V G ts s sp σ2 l2 st'.data) st := by
  have H := hE.home
  refine (tls_step hp hE hA hpc htls hplt hSl (.refl st)).bind fun st1 ⟨hpc1, hax, σ1, hA1⟩ ↦ ?_
  have b := hA1.base.body
  have hk0 : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc 2456 c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ1 lines _ st1.data := b.call
  have U := jobOf_use hE (by omega) hA1
  have hOk := workOf_ok hE (by omega) hA1
  have hgot : runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) := by
    obtain ⟨freed, -, hD, -⟩ := hk0.run
    exact hD.1.2.2.2.2
  have hJgot : ∀ q, LeavesJ (jobOf c B V G ts s) q → GotApart q 1 := fun q hq ↦ (use_byte (Sr := 0) H hk0 (by omega) (by omega) (by decide) U hq).2.2.1.2.1
  have claims : ∀ T, ∃ N : Claim → Nat, ClaimRunAlloc c.rt Sd T c.sc.tbs False (workOf c B V G ts s).job c.cell (workOf c B V G ts s).Inv (workOf c B V G ts s).J (loopEff (workOf c B V G ts s).task) (workOf c B V G ts s).W
      (fun _ ↦ (workOf c B V G ts s).R) N (ClaimNull (leafCalls kf)) := fun T ↦ hrun Host.refuses T c.sc.tbs (jobOf c B V G ts s) _ jobOf_filled (jobOf_room hE hA1) hgot hJgot
  have fin : ∀ {Sr : Nat} {e : MachineData} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {st' : MachineState}, Sr + 2456 ≤ c.S → Ended k c Sr σ1 lines (workOf c B V G ts s) st1.data e σ2 l2 st' →
      Eventually (step1 Host.exe) (fun st' ↦ ClaimNull (leafCalls kf) st' ∨ st'.pc = Host.addrOf (k + 2588) ∧ ∃ σ2 l2, AtFilled c F B V G ts s sp σ2 l2 st'.data) st' := fun h D ↦
    (clear_step hp hE (by omega) h b D U (.refl _)).mono fun _ ⟨hp2, R⟩ ↦ .inr ⟨hp2, _, _, filled_of_ran hE (by omega) h hA1 R⟩
  refine (head_step (Sr := 8) hp hE b hpc1 hax (by omega) (Nat.le_refl _) (.refl st1)).bind fun st2 ⟨O, hpc2⟩ ↦ ?_
  rcases hpc2 with hpc2 | ⟨hpc2, hT⟩
  · obtain ⟨N, hN⟩ := claims 1
    exact (lone_step (Sr := Sd + 776) hp hE (by omega) (by omega) (Nat.le_refl _) b hpc2 (opened_more O (by omega)) hOk U rfl hA1.r12 rfl hN (by rw [hE.call.tbs]; exact L) (.refl st2)).bind fun st3 h3 ↦ h3.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, _, _, D⟩ ↦ fin (by omega) D
  · have hN : EachCause (fun h s' ↦ ∃ N, @ClaimRunAlloc h c.rt Sd c.T c.sc.tbs False (workOf c B V G ts s).job c.cell (workOf c B V G ts s).Inv (workOf c B V G ts s).J (loopEff (workOf c B V G ts s).task)
        (workOf c B V G ts s).W (fun _ ↦ (workOf c B V G ts s).R) N s') (ClaimNull (leafCalls kf)) :=
      ⟨_, sites_cause, fun short ↦ hrun short c.T c.sc.tbs (jobOf c B V G ts s) _ jobOf_filled (jobOf_room hE hA1) hgot hJgot⟩
    have O' : Begun (Sd + 136) 2456 c.tb c.m0 st1.data st2.data := (opened_more O (by omega)).begun
    have hhu : HoleUnmapped st1.data.dmem := fun q hq ↦ b.hole q hq (hE.call.hole q hq)
    refine (site_done site_ok hp H hk0 (taskOff_entry hE) (by omega) O' (by decide) (by decide) rfl hT (roAt_entry hE) vt_region hOk U (by decide) (by decide) hhu rfl rfl
      (vt_slot hE) (by rw [show site.tkVal st2.data _ = reg st1.data .r12 from O.r12]; exact hA1.r12.symm) hd hN (claimNull_ok hex) hbud hpc2 O.rsp O.df).bind fun st3 h3 ↦ h3.elim (fun h ↦ .done _ (.inl h)) fun ⟨σ2, l2, p1, p2, p3, p4, D⟩ ↦
        fin (Sr := Sd + 136) (by omega) ⟨p1, O', D, p2, ?_, p3⟩
    exact (p4 (.r14, .kept) (by simp [site])).trans O.r14

end

end

#guard_axioms to_filled

end ProverAsm.Bus.X64.Balance.Leaves
