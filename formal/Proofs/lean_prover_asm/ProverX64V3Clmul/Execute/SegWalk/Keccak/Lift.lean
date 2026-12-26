module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Base.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Err
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Exits
public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.PassRow
public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import ProverX64V3Clmul.Execute.SegRun.Frame
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the loop's obligation

`keccak_ok`: op `5` (`KECCAK`) meets `Loop.OpOk`, given its callees' contracts
(`SegKeccakCallees`), from which every piece's obligation follows (`pieces`: `Cells.cells_spec`,
`Reads.reads_spec`, `Input.input_spec`, `Base.base_spec`, `Unplaced.unplaced_spec`,
`Placed.placed_spec`, `Row.row_spec`; the rounds' `Rounds.rounds_spec` needs no callee). From the
loop's `OpPre` and `OpModel`:

- the handler's precondition (`pre_of`): an op handler's (`OpPre.toOp`); the op's fields
  (`LoopKit.opAt_keccak`) and its 48 bytes, shared reads, so mapped and apart from the frame;
  R15; the frame's words (the loop's fixed locals); `keccak_steps` (`lanesPre_of`: the loop's
  `LK.Lanes`, its header `hk` from `LoopKit.lanes_block`, the regions' apartness from `Held`); the
  read-only data (`consts_of`, from `Held.kconsts`), off the blocks the run writes (`Held.kconsts`'
  apartness from the loop's regions); what `ExecError::new` reads, off the loop's regions
  (`readsOff_of`);
- what the pieces know of the model (`Side`): from `OpModel`, the own cells in the pages from
  `OpPre.ownPaged`;
- the handler's end (`spec_out`) lifted: the back edge and each error exit by `On.of_opStepL`
  (`keccak_steps`' block swapped, `ks` one push longer, `LoopKit.lanes_step`), an error exit then
  on to the walk's by `Keccak.exits_ok`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (opTag lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.LoopEntry (apart_comm)
open LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## A `Vec`'s block -/

/-- A `Vec`'s block list has at most one region. -/
theorem block_pairwise (hv : VecHdr) (n : Nat) :
    (hv.block n).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  unfold VecHdr.block
  split <;> simp

/-- A `Vec`'s block is not empty, for elements of a size. -/
theorem block_pos (hv : VecHdr) {n : Nat} (hn : 0 < n) : ∀ b ∈ hv.block n, 0 < b.2 := by
  intro b hb
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · next hc =>
    simp only [List.mem_singleton] at hb
    subst hb
    have : ¬ hv.cap.toNat = 0 := fun e ↦ hc (BitVec.eq_of_toNat_eq (by simpa using e))
    exact Nat.mul_pos hn (by omega)

/-! ## The handler's precondition from the loop's -/

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {m : MachineData}

/-- **`keccak_steps` at the handler's entry** (`LanesPre`), from the loop's `Held`: its header
`hk` (`LoopKit.lanes_block`), its block `s.lb`. -/
theorem lanesPre_of (h : On c s m) {q : BitVec 64} {cnt : Nat} {hk : VecHdr}
    (hhdr : VecHdrAt m.dmem c.la hk s.ks.size) (hlb : s.lb = hk.block lanesBytes)
    (hcap : lanesBytes * hk.cap.toNat < 2 ^ 63) :
    LanesPre (c.octx s q cnt m) c.la hk s.ks := by
  have H := h.held
  have hpw := H.disj.2
  have hlaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hlaR : (c.la, 24) ∈ s.regions c := List.mem_append_left _ (List.mem_append_left _ hlaF)
  have hlbB : ∀ {b}, b ∈ hk.block lanesBytes → b ∈ s.blocks := fun hb ↦
    LS.lb_blocks (hlb ▸ hb)
  have hmemL : ∀ {b}, b ∈ (c.la, 24) :: hk.block lanesBytes →
      b = (c.la, 24) ∨ b ∈ hk.block lanesBytes := List.mem_cons.1
  -- `keccak_steps`' header apart from the blocks.
  have laBlk : ∀ b ∈ s.blocks, Apart c.la 24 b.1 b.2 := fun b hb ↦
    H.cross (c.la, 24) (List.mem_append_left _ hlaF) b hb
  -- A member's facts from the loop's regions.
  have inR : ∀ {b}, b ∈ (c.la, 24) :: hk.block lanesBytes → b ∈ s.regions c := fun hb ↦ by
    rcases hmemL hb with rfl | hb
    · exact hlaR
    · exact List.mem_append_right _ (hlbB hb)
  have inFB : ∀ {b}, b ∈ (c.la, 24) :: hk.block lanesBytes → b ∈ c.fixedRegs ++ s.blocks :=
    fun hb ↦ by
      rcases hmemL hb with rfl | hb
      · exact List.mem_append_left _ hlaF
      · exact List.mem_append_right _ (hlbB hb)
  have hfr := H.disj
  rw [regions_cons] at hfr
  have hfr' := (List.pairwise_cons.1 hfr.2).1
  have hfs : ((c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g)).Pairwise
      fun a b ↦ Apart a.1 a.2 b.1 b.2 := (List.pairwise_append.1 hpw).1
  refine
    { hdr := hhdr
      cap := hcap
      live := fun b hb ↦ H.live b (hlbB hb)
      noWrap := H.disj.1 _ hlaR
      notOwned := fun p ⟨r, hr, hp⟩ ↦ H.notOwned p ⟨r, by
        rw [List.mem_singleton.1 hr]; exact List.mem_append_left _ hlaF, hp⟩
      got := H.got _ (List.mem_append_left _ hlaF)
      disj := ⟨fun r hr ↦ H.disj.1 r (inR hr),
        List.pairwise_cons.2 ⟨fun b hb ↦ laBlk b (hlbB hb), block_pairwise hk _⟩⟩
      frame := fun b hb ↦ by
        refine apart_comm (hfr' b ?_)
        rcases hmemL hb with rfl | hb
        · exact List.mem_append_left _ (List.mem_append_left _ (by simp))
        · exact List.mem_append_right _ (hlbB hb)
      stack := fun b hb ↦ by
        rcases hmemL hb with rfl | hb
        · exact H.stack _ (List.mem_append_right _ (by simp [Ctx.fixedRegs]))
        · exact H.stack b (List.mem_append_left _ (hlbB hb))
      seg := fun b hb r hr ↦ by
        rcases hmemL hb with rfl | hb
        · exact (List.pairwise_append.1 hfs).2.2 _ hlaF r hr
        · exact apart_comm (H.cross r (List.mem_append_right _ hr) b (hlbB hb))
      empty := fun b hb e he ↦ apart_comm (H.emptyOff e he b (inFB hb))
      rows := fun b hb r hr ↦ by
        rcases hmemL hb with rfl | hb
        · exact laBlk r (LS.rows_blocks hr)
        · have e : s.blocks.Perm ((rowBlocks s.rs ++ s.lb) ++ (s.hs.block 40 ++ s.hc.block 4)) :=
            List.perm_iff_count.2 fun r ↦ by
              simp only [LS.blocks, List.count_append]
              omega
          have hp := (List.pairwise_append.1 hpw).2.1.perm e fun h ↦ apart_comm h
          have hp' := (List.pairwise_append.1 (List.pairwise_append.1 hp).1).2.2
          exact apart_comm (hp' r hr b (hlb ▸ hb))
      table := fun b hb ↦ H.offTable b (inFB hb)
      ro := fun b hb ↦ by
        rcases hmemL hb with rfl | hb
        · exact H.regionsRo _ (List.mem_append_left _ (by simp [Ctx.fixedRegs]))
        · exact H.regionsRo b (List.mem_append_right _ (hlbB hb)) }

end

/-! ## The pieces -/

variable [Host]

/-- **What `ExecError::new` reads lies off the regions the run writes** (`ReadsOff`): the
program's sites and the strings, off every region of the loop. -/
theorem readsOff_of {c : Ctx} {s : LS} {m : MachineData} (h : On c s m) {q : BitVec 64} {cnt : Nat} {L : List Region}
    (hL : ∀ b ∈ L, b ∈ s.regions c) : ReadsOff (c.octx s q cnt m).toHCtx L where
  sites := ⟨_, h.sites_foot q 0, fun p hp ⟨b, hb, hpb⟩ ↦
    (h.held.sites.2 p hp).2.1 ⟨b, hL b hb, hpb⟩⟩
  consts := fun r hr i hi ⟨b, hb, hpb⟩ ↦ by
    obtain ⟨hnw, -, hap, -⟩ := h.held.errConsts.2 r hr
    exact not_inRange_of_apart' hnw (h.held.disj.1 b (hL b hb)) (hap b (hL b hb))
      (inRange_off0 hi) hpb

/-- **The pieces' obligations at every entry**, from the callees' contracts (the rounds' needs
none). -/
theorem pieces {rt : Runtime} {S : Nat} (C : SegKeccakCallees rt S) {k : Nat}
    (hpl : Placed code k) {c : OpCtx} (hrt : c.rt = rt) (hS : c.S = S) (la : BitVec 64)
    (hk : VecHdr) (ks : Array KeccakState) : Pieces k c la hk ks := by
  subst hrt hS
  exact
    { cells := Cells.cells_spec hpl C.errNew
      reads := Reads.reads_spec hpl C.row.over C.row.pend C.errNew
      input := Input.input_spec hpl C.keccakInput C.keccakFault C.lanesGrowOne
      rounds := Rounds.rounds_spec hpl
      base := Base.base_spec hpl C.errNew
      unplaced := Unplaced.unplaced_spec hpl C
      placed := Placed.placed_spec hpl C
      row := Row.row_spec hpl C }

/-- **The handler's read-only data from the loop's** (`Consts`, from `Held.kconsts`): each table
not wrapping, off the callees' stack and return slot, none of its bytes the runtime's, the
handler's (its callees' stack, the frame), the segment's or `TABLE`'s. -/
theorem consts_of {c : Ctx} {s : LS} {m : MachineData} (h : On c s m) (q : BitVec 64) (cnt : Nat) :
    Consts (c.octx s q cnt m) := by
  have H := h.held
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap h.on.rt.1
    rwa [h.rsp, c.win_eq] at this
  have hmemF : frameReg c.R ∈ s.regions c :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have key : ∀ r ∈ keccakRoRegions, NoWrap r.1 r.2 ∧
      Apart r.1 r.2 ((c.octx s q cnt m).R - 8#64 - BitVec.ofNat 64 (c.octx s q cnt m).S)
        ((c.octx s q cnt m).S + 8) ∧
      ∀ i < r.2, ¬ (c.octx s q cnt m).σ.own (r.1 + BitVec.ofNat 64 i) ∧
        ¬ (c.octx s q cnt m).W (r.1 + BitVec.ofNat 64 i) ∧
        ¬ SegW (c.octx s q cnt m).sa (c.octx s q cnt m).h (c.octx s q cnt m).s.seg
          (c.octx s q cnt m).pg (c.octx s q cnt m).n (r.1 + BitVec.ofNat 64 i) ∧
        ¬ TableMem (c.octx s q cnt m).tb (r.1 + BitVec.ofNat 64 i) := by
    intro r hr
    obtain ⟨hnw, hno, hap, hot, hst⟩ := H.kconsts.2 r hr
    refine ⟨hnw, ?_, fun i hi ↦ ?_⟩
    · show Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 8)
      unfold Apart at hst ⊢
      omega
    have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := inRange_off0 hi
    have notR : ¬ InRegions (s.regions c) (r.1 + BitVec.ofNat 64 i) := fun ⟨q, hq, hq'⟩ ↦
      not_inRange_of_apart' hnw (H.disj.1 q hq) (hap q hq) hin hq'
    refine ⟨hno _ ⟨r, List.mem_singleton_self _, hin⟩, ?_, fun hw ↦ notR (h.segW_reg hw), ?_⟩
    · rintro (h1 | h1)
      · change scratchRet m (c.hS + 8) _ at h1
        unfold scratchRet at h1
        rw [h.rsp, c.win_eq, show c.hS + 8 + 8 = c.hS + 16 by omega] at h1
        exact not_inRange_of_apart' hnw hnwW hst hin h1
      · exact notR ⟨_, hmemF, h1⟩
    · have hT := h.on.held.table
      obtain ⟨hTa, hTb⟩ := hot r List.mem_cons_self
      rintro (ht | ⟨y, hy, b, hb, hpb⟩)
      · exact not_inRange_of_apart' hnw hT.2.1 hTa hin ht
      · change s.tb = some y at hy
        rw [hy] at hT
        obtain ⟨-, -, -, -, -, -, -, -, hdj, -⟩ := hT
        exact not_inRange_of_apart' hnw (hdj.1 b (List.mem_cons_of_mem _ hb)) (hTb y hy b hb)
          hin hpb
  exact ⟨H.kconsts.1, fun o ho ↦ key _ (List.mem_map_of_mem ho)⟩

/-! ## The lift -/

/-- **`KECCAK` from the loop**: at the handler's entry (directive 4689) in the loop's `OpPre` for
the op, the op's state `OpModel`: `OpPost`. -/
theorem keccak_post {k : Nat} (hpl : Placed code k) {c : Ctx} {s : LS} {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {m : MachineData}
    (Pc : ∀ la hk ks, Pieces k (c.opc s m) la hk ks)
    (P : Loop.OpPre c s (.keccak mo tail b8 cap out x flags) m) (M : OpModel s) :
    Eventually (step1 Host.exe) (OpPost c k s (.keccak mo tail b8 cap out x flags) m)
      ⟨m, Host.addrOf (k + entry)⟩ := by
  have h := P.on
  have H := h.held
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  obtain ⟨hk, hhdr, hlb, hcap⟩ := c.LK.lanes_block _ _ _ _ H.lanes
  have hlaR : (c.la, 24) ∈ s.regions c :=
    List.mem_append_left _ (List.mem_append_left _ (by simp [Ctx.fixedRegs]))
  -- The handler's precondition.
  have hq := P.opReads
  have Pk : Pre (c.opc s m) mo tail b8 cap out x flags c.la hk s.ks :=
    { toOpPre := P.toOp M
      op := c.LK.opAt_keccak _ _ _ _ _ _ _ _ _ P.opBytes.2
      opMem := ⟨fun i hi ↦ (H.readsOk _ (hq.2 i hi)).2.1, hq.1,
        ProverX64V3Clmul.Execute.SegWalk.apart_of_bytes (x := (opAddr c s.r.pc, 48)) (b := frameReg c.R) hq.1
          (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2 (Nat.succ_pos 47)
          (Nat.succ_pos 2807)
          fun p hp hf ↦ by
            obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hp
            exact H.reads_off (hq.2 i hi) hf⟩
      r15 := h.r15
      frameW :=
        ⟨h.slot (w := (176, 8, (c.sa + 48#64).toNat)) (by simp [slotWords]),
          h.slot (w := (488, 8, (c.sa + 24#64).toNat)) (by simp [slotWords]),
          h.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords]),
          h.slot (w := (1328, 8, c.la.toNat)) (by simp [slotWords]),
          h.slot (w := (1808, 8, 2 ^ 60 - 1)) (by simp [slotWords])⟩
      lanes := lanesPre_of h hhdr hlb hcap
      consts := consts_of h _ _
      readsOff := readsOff_of h fun b hb ↦ by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hlaR
        rcases List.mem_append.1 hb with hb | hb
        · exact List.mem_append_right _ (LS.rows_blocks hb)
        · exact List.mem_append_right _ (LS.lb_blocks (hlb ▸ hb))
      constsOff := fun o ho b hb ↦ (H.kconsts.2 _ (List.mem_map_of_mem ho)).2.2.1 b (by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hlaR
        rcases List.mem_append.1 hb with hb | hb
        · exact List.mem_append_right _ (LS.rows_blocks hb)
        · exact List.mem_append_right _ (LS.lb_blocks (hlb ▸ hb))) }
  have sd : Side (c.opc s m) :=
    ⟨fun t ↦ lt_of_le_of_lt (M.rows t) (lt_trans M.lim (by decide)), M.room, M.pcNext,
      P.ownPaged, M.cnt_lt⟩
  -- The handler's end, lifted.
  refine (spec_out (Pc c.la hk s.ks) Pk sd (r := s.r) (plan := c.plan) rfl rfl).bind
    fun st hst ↦ ?_
  -- The run's writes: the callees' stack, the frame, `keccak_steps`' header.
  have hW : ∀ p, ((c.opc s m).W p ∨ InRange c.la 24 p) →
      scratchRet m (c.hS + 8) p ∨ c.inFrame p ∨ False ∨ InRange c.la 24 p := fun p hp ↦
    hp.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr h))
  have hfw : ∀ p, fw (c.opc s m) p → ¬ KeepB c p := fun p hw hk ↦
    frameW_free (show FwFree fwOffs = true by decide) hnw hw hk
  have hLanes : ∀ {d' : DataMem} {hk' : VecHdr} {ks' : Array KeccakState},
      LanesStep m.dmem d' c.la hk hk' s.ks ks' →
      c.LK.Lanes d' c.la ks' (hk'.block lanesBytes ++ []) := fun hst ↦ by
    rw [List.append_nil]
    exact c.LK.lanes_step _ _ _ _ _ _ _ (hlb ▸ H.lanes) hhdr hst
  have htk : ∀ {σ' mem' h' tb' rs' ks' lb'} {r' : Run} {d' : DataMem},
      r'.streams = s.r.streams → r'.bytecodeCount = s.r.bytecodeCount →
      (∀ p, (InRegions (s.hs.block 40) p ∧ ¬ False) ∨ InRegions (s.hc.block 4) p ∨
        c.K.reads p → d'.get? p = m.dmem.get? p) →
      TakenAt c (s.afterOpL σ' mem' r' h' tb' rs' ks' lb') d' := fun hstr hcnt hag ↦ by
    have htk0 : TakenAt c s _ := H.taken.agree fun p hp ↦ hag p (by
      rcases hp with hp | hp | hp
      exacts [.inl ⟨hp, id⟩, .inr (.inl hp), .inr (.inr hp)])
    unfold TakenAt at htk0 ⊢
    simpa only [LS.afterOpL, hstr, hcnt] using htk0
  rcases hst with ⟨hpc, r', ks', s', v, hE, N, rfl, hrows, hpend, hnb, hem⟩ |
    ⟨e, he, hpc, f, hE, EO⟩ | hs
  · -- The back edge.
    have hk2 := N.toOpEnd.keeps h hfw
    obtain ⟨σ', h', tb', rs', hk', hstep, hra, hLS, hlr, hnew⟩ := N.step
    rw [← List.append_nil (rowBlocks rs' ++ hk'.block lanesBytes)] at hstep
    obtain ⟨hon, hstp, -⟩ := h.of_opStepL (X := fun _ ↦ False) (LA := fun p ↦ InRange c.la 24 p)
      (K := hk.block lanesBytes) (Kr := []) (K' := hk'.block lanesBytes) (fun _ h ↦ h.elim)
      (fun _ h ↦ h) (by rw [hlb, List.append_nil]) hstep hW hra (block_pos hk' (by decide))
      (block_pairwise hk' _) hlr (fun _ h ↦ by cases h) N.rsp N.df N.r15
      (fun p hp ↦ hk2 p (hp.elim .inl fun h ↦ .inr (.inr (.inr h)))) N.fp
      (H.nextFree.of_agree fun i hi ↦ hk2 _ (.inr (.inr (.inl (inRange_off0 hi)))))
      ⟨rfl, rfl⟩ (fun _ ↦ hLanes hLS) (htk rfl rfl)
    refine .done _ (.inl ⟨fun p hp ↦ hk2 p (.inl hp), .inl ⟨hpc, _, hon, hstp, hE,
      ⟨hrows, hpend, hnb⟩, N.pc, M.pcNext, lt_of_wordAt4 N.fp, fun prog e hi he ↦ ?_⟩⟩)
    -- The row pushed is the emit's.
    obtain ⟨e', he', hc, hf, hp⟩ := hem prog
    obtain rfl : e = e' := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj (he.symm.trans he'))).1).2
    obtain ⟨hepc, hefp, -⟩ := runOpE_base c.plan prog s.ks s.r _ s.mem _ _ he
    obtain ⟨ht, hfs⟩ := rowFields_keccak hi hc hf hp (s.r.bytecodeCount s.r.pc - 1)
    have hpc32 : (UInt32.ofNat s.r.pc).toNat = s.r.pc :=
      Nat.mod_eq_of_lt (lt_trans (Nat.lt_succ_self _) M.pcNext)
    have hfp32 : (UInt32.ofNat s.r.fp).toNat = s.r.fp :=
      Nat.mod_eq_of_lt (lt_of_wordAt4 (P.toOp M).opLocals.fp32)
    rw [hepc, hefp, hpc32, hfp32] at hfs
    rw [ht, show ProverX64V3Clmul.Execute.WalkMem.rowFields e (ProverAsm.Model.Trace.rowCounts e
      (ProverAsm.Model.Segments.segCnt s.mem)) (s.r.bytecodeCount s.r.pc - 1) = _ from hfs]
    exact hnew
  · -- An error exit, then the walk's.
    have hscF : ∀ e ∈ errExits, FwFree (exitScratch e) = true := by decide
    have hk2 := EO.toOpEnd.keeps h hfw
    obtain ⟨σ', h', s'', tb', rs', hk', ks', eb, hstep, hra, hLS, hlr, herr, -, hfresh, hownE⟩ :=
      EO.err
    obtain ⟨hon, hstp, hebK⟩ := h.of_opStepL (X := fun _ ↦ False)
      (LA := fun p ↦ InRange c.la 24 p) (K := hk.block lanesBytes) (Kr := [])
      (K' := hk'.block lanesBytes) (r' := s.r) (fun _ h ↦ h.elim) (fun _ h ↦ h)
      (by rw [hlb, List.append_nil]) hstep hW hra (block_pos hk' (by decide))
      (block_pairwise hk' _) hlr (ErrAt.pos herr) EO.rsp EO.df EO.r15
      (fun p hp ↦ hk2 p (hp.elim .inl fun h ↦ .inr (.inr (.inr h))))
      (H.fp.of_agree fun i hi ↦ hk2 _ (.inr (.inl (inRange_off0 hi))))
      (H.nextFree.of_agree fun i hi ↦ hk2 _ (.inr (.inr (.inl (inRange_off0 hi)))))
      ⟨rfl, rfl⟩ (fun _ ↦ hLanes hLS) (htk rfl rfl)
    refine (exits_ok hpl e he c _ (c.opc s m) st eb rfl hon hpc herr EO.regs).mono
      fun st' ⟨hpc', hon', hlift, herr', hfr⟩ ↦ .inl ⟨fun p hp ↦ ?_,
        .inr ⟨hpc', _, eb, f, hon', hlift hstp, herr', fun b hb hin ↦ ?_, hE, hownE⟩⟩
    · rw [hfr p (keepB_inFrame hnw (.inl hp))
        (keepB_scratch (hscF e he) hnw (.inl hp))]
      exact hk2 p (.inl hp)
    · have h1 := hfresh b hb
      have h2 := hebK b hb
      simp only [LS.afterOpL, LS.blocks, List.mem_append, List.append_nil, not_or] at hin h1 h2
      tauto
  · exact .done _ (.inr hs)

/-- **`KECCAK` meets the loop's obligation** (`OpOk`, op `5`), given its callees' contracts
(`SegKeccakCallees`) on the callees' stack below the walk's frame and its return slot. -/
theorem keccak_ok {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hC : SegKeccakCallees rt (S - (walkFrame + 8))) :
    OpOk K LK rt S 5 := by
  intro k hpl c s op m hIs htag P M
  obtain ⟨mo, tail, b8, cap, out, x, flags, rfl⟩ :
      ∃ mo tail b8 cap out x flags, op = .keccak mo tail b8 cap out x flags := by
    cases op with
    | keccak mo tail b8 cap out x flags => exact ⟨mo, tail, b8, cap, out, x, flags, rfl⟩
    | _ => simp only [opTag] at htag; omega
  have hPc : ∀ la hk ks, Pieces k (c.opc s m) la hk ks := fun la hk ks ↦ by
    obtain ⟨-, -, hrt, hS⟩ := hIs
    exact pieces hC hpl hrt (by rw [← hS]; rfl) la hk ks
  exact keccak_post hpl hPc P M

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.keccak_ok

end ProverX64V3Clmul.Execute.SegWalk.Keccak
