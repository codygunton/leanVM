module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.PopRun
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.HeapSpec
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the pop's failure

- `popFailPre_of`: `Stream::pop`'s failing call's precondition (`SegWalk.PopFailPre`), from the loop's state at the call;
- `pop_fail`: from the pop's walk, the model's pop failing: the call returns the fault (`SegWalk.PopFailHoleOk`), which owns its message, then
  `ExecError::new` and the error exit (`fault_exitO`): `HintPost`'s error, owning both blocks.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec u32Arg OutOk mapped_byte faultTag)
open ProverAsm.Model.Execute (RHint Fault runHint popStream)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (slot_add')

@[expose] public section

/-- **A call's result tag** at slot `oo`: `u32::MAX` (`Ok`) or not. -/
theorem tagC_eval [Kraken.Labels] {env : Env} {oo t : Nat}
    (h : env.load 0 (oo + 8) 4 = BitVec.ofNat 64 t) (ht : t < 2 ^ 32) :
    (popErrC oo).eval env = !decide (t = 2 ^ 32 - 1) := by
  show (!CmpOp.apply .eq .W32 (env.load 0 (oo + 8) 4) (BitVec.ofNat 64 18446744073709551615)) = _
  rw [h]
  congr 1
  simp only [CmpOp.apply, low, Width.bits]
  by_cases he : t = 2 ^ 32 - 1
  · subst he; decide
  · rw [decide_eq_false he, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m : MachineData}

/-- **`Stream::pop`'s failing call's precondition**, the loop at `s` (`Held`), `out` the frame slot `oo`, the taken stream `sid` in RSI: its reads the plan's
and the stream's 40 bytes. -/
theorem popFailPre_of {m1 : MachineData} (hon : On c s L m) (hrsp : rspOf m1 = c.R - 8#64) (hdf : m1.df = false)
    (H1 : Held c s m1.dmem) (P : MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb m1) {oo : Nat} (hoF : oo + 8 + 72 ≤ frameBytes)
    (hO : OutOk s.σ m1 c.S (c.slot oo) 72) (hrdi : reg m1 .rdi = c.slot oo)
    (hrsi : reg m1 .rsi = s.hs.ptr + BitVec.ofNat 64 (40 * sid)) (hi : sid < s.r.streams.size) {len : Nat}
    (hlen : (reg m1 .rdx).toNat % 2 ^ 32 = len) :
    SegWalk.PopFailPre c.rt c.S s.σ s.r.streams[sid] (s.ent sid) len
      (fun p ↦ c.K.reads p ∨ InRange (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) 40 p) m1 := by
  obtain ⟨hS, hRtop⟩ := hon.stackN
  obtain ⟨hblk, hcap, hnwB⟩ := H1.streamBlock hi
  obtain ⟨hSA, hEn, hNm⟩ := H1.taken.2.1 sid hi
  have hbB : (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.blocks := LS.mem_blocks.2.1 hblk
  have hself : (s.hs.ptr + BitVec.ofNat 64 (40 * sid)).toNat = s.hs.ptr.toNat + 40 * sid :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have hnwSelf : NoWrap (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) 40 := by unfold NoWrap; rw [hself]; omega
  have selfB : ∀ p, InRange (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) 40 p → InRange s.hs.ptr (40 * s.hs.cap.toNat) p := fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwSelf, hself] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwB]; omega
  have e : rspOf m1 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  have hSN : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS
  have hnwK : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by unfold NoWrap; rw [hSN]; omega
  have scr : ∀ {p}, scratchRet m1 c.S p → InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := fun hs ↦ by
    unfold scratchRet at hs; rwa [e] at hs
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  unfold SegWalk.PopFailPre
  rw [hrdi, hrsi]
  refine ⟨P.rt, hdf, P.align, hO, hSA, ?_, fun q hq ↦ .inr (Hints.inRange_off0 hq), fun es hes hj ↦ ?_, hNm.transfer (fun _ h ↦ .inl h) fun _ _ ↦ rfl,
    (H1.errConstsAt hrsp).popTemplatesAt, hnwSelf, fun p hp ↦ ?_⟩
  · unfold u32Arg
    rw [BitVec.toNat_setWidth]
    exact hlen
  · obtain ⟨hd, hhdr, hnwE, hrdE, hnwP, hvals⟩ := c.K.entries_vec _ _ _ _ hEn hes _ hj
    exact ⟨hd, hhdr, hnwE, fun q hq ↦ .inl (hrdE q hq), hnwP,
      fun v hv ↦ ⟨(hvals v hv).1, fun q hq ↦ .inl ((hvals v hv).2 q hq)⟩⟩
  · rcases hp with hp | hp
    · obtain ⟨ho, hmp, -, hst⟩ := H1.readsOk p hp
      exact ⟨hmp, ho, fun hs ↦ hst (inRange_mono (n := c.S + 8) (by omega) (scr hs)),
        fun hin ↦ H1.reads p ⟨_, hfrR, c.slot_in_frame hoF hin⟩ hp⟩
    · have hb := selfB p hp
      exact ⟨mapped_byte (H1.live _ hbB).2.1 hb, H1.notOwned p ⟨_, List.mem_append_right _ hbB, hb⟩,
        fun hs ↦ not_in_of_apart hnwB hnwK (H1.stack.1 _ (List.mem_append_left _ hbB)) hb (scr hs),
        fun hin ↦ H1.frame_not_block (c.slot_in_frame hoF hin) ⟨_, hbB, hb⟩⟩

/-- **The pop's failure**: from `i0` (`PopWalk`, the result at slot `oo`), the loop at `s1` (a step from the entry `m`, the locals kept, the Keccak steps and
the steps handed kept), the stream failing to pop and the hint with it: `HintPost`. -/
theorem pop_fail (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S) (hF : SegWalk.PopFailHoleOk c.rt c.S)
    {i0 iR iE iH oo off : Nat} (WP : PopWalk i0 iR oo off) (WR : PoppedWalk iR iE iH oo) (WE : FaultWalk iE oo)
    (hoF : oo + 8 + 72 ≤ frameBytes) (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 72)] = true) (h248 : 248 ≤ oo)
    (hoff : off + 4 ≤ 40) (H : HintPre c s L i n hp sp h sid m) {s1 : LS} {st0 : MachineState}
    (hpc : st0.pc = Host.addrOf (k + i0)) (hon1 : On c s1 L st0.data) (hstep1 : Step c s s1 [] m st0.data)
    (kl1 : KeepsLocals c true m st0.data) (hks : s1.ks = s.ks) (hes : s1.es = s.es)
    (hrbx : reg st0.data .rbx = reg m .rbx) (hr14 : reg st0.data .r14 = reg m .r14) (hrbp : reg st0.data .rbp = c.ma) {len : Nat}
    (hlenF : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 off) 4 len) {f : Fault}
    (hi : sid < s1.r.streams.size) (hps : popStream s1.r.streams sid len = .error f) (hrun : runHint s.mem s.r h sid = .error f) :
    Eventually (step1 Host.exe) (HintPost c k s L h sid m) st0 := by
  refine pop_at hpl WP hoff H hpc hon1 hstep1 hrbx hr14 hrbp hlenF hi
    fun hwf S1 st1 hm1 hrsp1 hww1 hff1 hpc1 hrdi hrsi hrdx _ ↦ ?_
  have hpe := SegWalk.popStream_err hi hps
  have hf5 : faultTag f = 5 := SegWalk.faultTag_pop hpe
  have hnw := hon1.frame_noWrap
  -- At the call.
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr (env := c.env st0.data (hintEx hp i) [5] (Host.addrOf (k + iR)).toBitVec) (r := 0) rfl 0).trans (by simp)
  have hdf : st1.data.df = false := hm1.df.trans hon1.df
  obtain ⟨hk1, hs1, hW1, hkl1⟩ := hon1.leafW hwf hm1 hww1 hff1
  have P := hon1.memCallPre hrsp hdf hk1 hs1 fun p hp ↦ ⟨(hW1 p hp).1, (hW1 p hp).2.1⟩
  have H1 : Held c s1 st1.data.dmem := hon1.held.of_agree hk1 fun p hp ↦ hs1 p fun hw ↦ (hW1 p hw).2.1 hp
  have hO := (hon1.outArgs (o := oo) (n := 72) hrsp hk1 hs1 (fun p hp ↦ (hW1 p hp).2.1) hoF (by decide)).1
  have hPre := popFailPre_of hon1 hrsp hdf H1 P hoF hO hrdi hrsi hi hrdx
  refine (((hF s1.σ _ _ len _ f hpe).part fun (N : TextCalls c.rt c.S) ↦ N.popFail s1.σ _ _ len _ f hpe).at _).leaf (env := c.env st0.data (hintEx hp i) [5] (Host.addrOf (k + iR)).toBitVec) hpc1
    hPre (fun st2 hpc2 hrsp2 hQ ↦ ?_) fun st h ↦ .done _ (.inr ((h.imp fun hw hN hn ↦ hw hN (hrsi ▸ (H1.taken.2.1 sid hi).2.2.few hn)).with ⟨_, hrun⟩))
  obtain ⟨⟨hdf2, σ', ef, hrp, hno, htag, hstr, hswap, hhand⟩, -⟩ := hQ
  rw [hrdi] at hrp hno htag hstr
  rw [hf5] at htag
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hposE : ∀ b ∈ ef, 0 < b.2 := fun b hb ↦ by
    obtain ⟨cap, ptr, -, -, -, h | ⟨hc, rfl⟩⟩ := hstr
    · rw [h.2] at hb; cases hb
    · rw [List.mem_singleton.mp hb]; exact Nat.pos_of_ne_zero hc
  -- The result's bytes: the frame's, off what `Held` reads and the locals.
  have outOk : ∀ p, InRange (c.slot oo) 72 p → (InRange (c.R - 8#64) frameBytes p ∧
      ¬ HeldReads c s1 p ∧ ¬ slotBytes c p) ∧ ¬ (slotBytes c p ∨ iterBytes c p ∨ (true ∧ hintLoopBytes c p)) := fun p hp ↦ by
    have hok' := hon1.spills_ok (ex := []) (ro := []) (ret := 0) (lim := [(0, oo + 8, oo + 8 + 72)]) (hl := true)
      hoo p (limW_of_slot rfl hnw (o := oo) (n := 72) hoF (by decide) hp)
    exact ⟨⟨c.slot_in_frame hoF hp, hok'.1.2⟩, hok'.2⟩
  obtain ⟨σ2, tb2, hon2, hstep2, hfresh, hkeep⟩ := hon1.of_frameCall (out := c.slot oo) (n := 72) hrsp hdf hk1 hs1 hW1
    (fun p hp ↦ (outOk p hp).1) hrp hdf2 hno hswap hhand hposE hrsp2' babyBlocksPos
  set s2 : LS := { s1 with σ := σ2, tb := tb2 } with hs2
  have kl2 : KeepsLocals c true st0.data st2.data := fun p hp ↦
    (hkeep p (local_inFrame hnw hp) fun hin ↦ (outOk p hin).2 hp).trans (hkl1 p hp)
  -- Back at `iR`: the result's tag is not `Ok`'s.
  obtain ⟨S0, S3, S4, cuts, hwR, ⟨hSm, hSr⟩, -⟩ := WR
  have hwf2 : (c.env st2.data [] [] 0).WFRo := hon2.env_wf (by simp) (by simp) (by simp)
  have hm2 : Match (c.env st2.data [] [] 0) BitDecompose.sNone st2.data :=
    hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hc := tagC_eval (oo := oo) (t := 5) (E3.slot_load (ex := []) (ro := []) (ret := 0) htag) (by decide)
  have hc' : (popErrC oo).eval (c.env st2.data [] [] 0) = true := hc.trans (by decide)
  refine walk_then hpl hwR hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun _ ⟨_, ⟨_, hn, _⟩, _⟩ ↦ absurd (show true = false from hc'.symm.trans hn) (by decide),
      fun _ ⟨_, ⟨_, hn, _⟩, _⟩ ↦ absurd (show true = false from hc'.symm.trans hn) (by decide), trivial⟩
  obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hSm hSr
  -- The fault's message is live, none of the loop's blocks.
  have hef : ∀ b ∈ ef, b ∈ s2.σ.live ∧ b ∉ s2.blocks ∧ 0 < b.2 := fun b hb ↦
    ⟨(hstep2.live b).2 (.inr (by simp [hb])), hfresh b hb, hposE b hb⟩
  obtain ⟨S5, i1, hwE, ⟨hrdiF, hrcxF, hrsiF, hrspF, hwwF, hffF, hdxF⟩, lvF, hwF, hlvF⟩ := WE
  have hwfF : (c.env st3.data [] [] (Host.addrOf (k + i1)).toBitVec).WFRo := hon3.env_wf (by simp) (by simp) (by simp)
  have hprog : WordAt st3.data.dmem (c.slot 40) 8 c.ph.program.toNat := hon3.slots.1 (40, 8, c.ph.program.toNat)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hfl : ∀ m1 : MachineData, Match (c.env st3.data [] [] (Host.addrOf (k + i1)).toBitVec) S5 m1 →
      FaultOwns m1.dmem (c.slot oo) 5 ef := fun m1 hm1' ↦ by
    have hF : frameBytes = 2696 := rfl
    have keep : ∀ {o w v : Nat}, o + 8 + w ≤ frameBytes → 0 < w → WordAt st2.data.dmem (c.slot o) w v →
        WordAt m1.dmem (c.slot o) w v := fun {o w v} hle hw h ↦
      hon3.slot_kept hwfF hm1' hwwF (by simp) hle hw (by simp) (by rw [hd3]; exact h)
    obtain ⟨cap, ptr, h1, h2, h3, h4⟩ := hstr
    rw [slot_add' c oo 8] at h1 h3
    rw [slot_add' c (oo + 8) 8] at h3
    refine ⟨keep (by omega) (by decide) htag, .inr ⟨rfl, cap, ptr, ?_, h2, ?_, h4⟩⟩
    · rw [slot_add' c oo 8]
      exact keep (by omega) (by decide) h1
    · rw [slot_add' c oo 8, slot_add' c (oo + 8) 8]
      exact keep (by omega) (by decide) h3
  refine (fault_exitO hpl hE babyBlocksPos (oo := 144) (of := oo) (bd := []) (by decide) (by decide) hoF (.inl h248) hwE
    ⟨hrdiF, hrcxF, hrsiF, hrspF, hwwF, hffF⟩ hon3 hpc3 (prog_load (op := 40) hprog) hfl hef (fun _ _ h ↦ absurd h List.not_mem_nil) hwF hlvF
    fun _ hm ↦ hon3.pcIs_dx hm hdxF).mono ?_
  rintro st (⟨hpc4, kl4, s', eb, hon4, hstep4, herr, hfr4, hblk, hks4, hes4⟩ | hstop)
  · have hA := Step.trans H.on hon1 hstep1 hstep2
    have hC := Step.trans_eb H.on hon2 hA (hstep4.congr hd3.symm hr3.symm) fun b hb ↦ (hef b hb).2
    refine .inl ⟨kl1.trans (kl2.trans (kl4.congr hd3.symm)), .inr ⟨hpc4, s', eb ++ ef, f, hon4, hC.eb_iff fun b ↦ ?_, by rw [hf5]; exact herr,
      fun b hb ↦ ?_, hrun, hks4.trans hks, hes4.trans hes⟩⟩
    · rw [List.mem_append, List.mem_append, or_comm]
    · rcases List.mem_append.1 hb with hb | hb
      · exact hfr4 b hb
      · rw [hblk]; exact (hef b hb).2.1
  · exact .inr (hstop.with ⟨_, hrun⟩)

#guard_axioms pop_fail

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
