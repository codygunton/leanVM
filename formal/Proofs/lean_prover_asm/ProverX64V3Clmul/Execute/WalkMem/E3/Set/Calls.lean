module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Bump
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Err
public import ProverX64V3Clmul.Execute.WalkMem.E3.ErrExit

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): `Mem::conflict` and `Mem::spread`

- `set_errTail`: from the conflict's error staged at 8113, the error exit (`OpErr`).
- `set_conflict`: the cell written with another word (6689), `Mem::conflict(144(%rsp), ma, a, &k)`,
  its error staged (8094, 8113), the error exit.
- `set_spread`: the cell was linked (6722), `Mem::spread(144(%rsp), ma, a, &k)`: its error, the
  error exit; its `Ok`, the bump (3709), the cell covered (the other leaf, 6734, `used ≤ a`, is
  excluded).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt errBytes u32Arg WordE)
open ProverX64V3Clmul.Execute.SegRun (ErrAt pageCells)
open ProverAsm.Model.Execute (Op maxCells Cell CellState Fault runOp)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {o : Nat} {kv : E}

/-- `144(%rsp)`'s 104 bytes, the calls' result: frame bytes, off what `Held` reads and the fixed
locals. -/
theorem out_free {s' : LS} {m : MachineData} (h : On c s' L m) :
    ∀ p, InRange (c.slot 144) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s' p ∧ ¬ slotBytes c p := fun p hp ↦
  h.range_free (lo := 152) (hi := 256) (by decide)
    (slot_range h.frame_noWrap (by decide) (by decide) hp)

omit [Host] in
/-- A fixed local's byte is kept by a call that writes only `144(%rsp)`'s 104 bytes in the frame
above `R`. -/
theorem slots_of_out {m1 m2 : MachineData} (hnw : NoWrap (c.R - 8#64) frameBytes)
    (hfr : ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) errBytes p →
      m2.dmem.get? p = m1.dmem.get? p) : KeepsSlots c m1 m2 := fun p hp ↦ by
  obtain ⟨hpR, hpn⟩ := slot_not_range (lo := 152) (hi := 256) hnw (by decide) hp
  exact hfr p hpR fun hg ↦ hpn (slot_range hnw (by decide) (by decide) hg)

/-- `144(%rsp)`'s 104 bytes are none of the locals (an op handler's: `hl` false). -/
theorem out_not_local {s' : LS} {m : MachineData} (h : On c s' L m) {p : BitVec 64}
    (hw : InRange (c.slot 144) errBytes p)
    (hp : slotBytes c p ∨ iterBytes c p ∨ (false = true ∧ hintLoopBytes c p)) : False :=
  (h.spills_ok (ex := []) (ret := 0) (lim := [(0, 152, 256)]) (hl := false) (by decide) p
    (limW_of_slot (env := c.env m [] [] 0) rfl h.frame_noWrap (o := 144) (n := errBytes)
      (by decide) (by decide) hw)).2 hp

omit [Host] in
/-- A slot past `256(%rsp)` misses `144(%rsp)`'s 104 bytes. -/
theorem not_out (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) (h256 : 256 ≤ o + 8) {p : BitVec 64} (hp : InRange (c.slot o) n p) :
    ¬ InRange (c.slot 144) errBytes p := fun hg ↦ by
  have h1 := slot_range hnw hle hn hp
  have h2 := slot_range hnw (o := 144) (n := errBytes) (by decide) (by decide) hg
  have : errBytes = 104 := rfl
  omega

omit [Host] in
/-- Locals kept, the fixed ones kept. -/
theorem KeepsLocals.slots {hl : Bool} {m1 m2 : MachineData} (h : KeepsLocals c hl m1 m2) :
    KeepsSlots c m1 m2 := fun p hp ↦ h p (.inl hp)

omit [Host] in
/-- The fixed locals kept, twice. -/
theorem KeepsSlots.trans {m1 m2 m3 : MachineData} (h1 : KeepsSlots c m1 m2)
    (h2 : KeepsSlots c m2 m3) : KeepsSlots c m1 m3 := fun p hp ↦ (h2 p hp).trans (h1 p hp)

/-! ## The error's tail -/

/-- **The error exit from 8113**: the loop at `s2` (a step from the entry `m0` handing out `eb`,
the fixed locals kept), the error of `d0`'s slot `144` (a conflict's, tag `0`) staged at `760`,
`eb` new, `runOp` failing: `OpErr`. -/
theorem set_errTail (hpl : Placed ExecuteMem.code k) {m0 : MachineData} {s2 : LS}
    {st : MachineState} (hon : On c s2 L st.data) (hpc : st.pc = Host.addrOf (k + 8113))
    {d0 : DataMem} (hE : ErrStagedE c d0 760 st.data) {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (hnew : NewErrAt d0 (c.slot 144) f pc eb) (h0 : ∀ i < 4, f i = some 0) (hpcI : c.PcIs pc)
    (hstep : Step c s s2 eb m0 st.data) (hks : KeepsSlots c m0 st.data)
    (hfresh : ∀ b ∈ eb, b ∉ s2.blocks) {op : Op}
    (hrun : ∃ e, runOp c.plan s.ks s.mem s.r op = .error e ∧ 0 = SegWalk.faultTag e) :
    Eventually (step1 Host.exe) (OpErr c k s L op m0) st := by
  have ht : WordAt d0 (c.slot 144 + 24#64) 4 0 :=
    WalkMem.NewErrAt.tag hnew (t := 0) (by decide) fun i hi ↦ (h0 i hi).trans (by simp)
  refine (exit_8113 hpl hon hpc hE hnew ht (by decide) hpcI).mono fun st' ⟨hpc', hon', kl, hlift, herr⟩ ↦ ?_
  obtain ⟨e, he, hte⟩ := hrun
  exact ⟨KeepsSlots.trans hks (KeepsLocals.slots kl), hpc', s2, eb, e, hon', hlift hstep,
    herr.congr hte, hfresh, he⟩

/-! ## The calls' entry -/

/-- **At `Mem::conflict`'s or `Mem::spread`'s call** from `SetSt` (a leaf of `wConf` or `wSpread`,
RSI `ma`): RSP `R - 8`, memory a step of spills from `m` (`LeafW`, off what `Held` reads), the
locals kept, RDI slot `144`, EDX `a`, the arguments' `ErrArgs` with `k`. -/
theorem SetSt.callArgs {m0 m : MachineData} {a : Nat} {s' : LS} (h : SetSt c s L m0 a kv s' m)
    {ret : BitVec 64} {S : SState} {m1 : MachineData} (hm1 : Match (c.env m [] [] ret) S m1)
    (hS : writesWithin S [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 152) ∧
      S.reg .rdx = some (.un .trunc .W32 (.reg .r15)) ∧ S.reg .rcx = some (.ptr 0 1032))
    (hrsi : reg m1 .rsi = c.ma) :
    rspOf m1 = c.R - 8#64 ∧ Kept m.dmem m1.dmem ∧
      SameOutside m.dmem m1.dmem (LeafW c m [] [] ret [(0, 0, 8)]) ∧
      (∀ p, LeafW c m [] [] ret [(0, 0, 8)] p → ¬ HeldReads c s' p) ∧
      KeepsLocals c false m m1 ∧ reg m1 .rdi = c.slot 144 ∧ u32Arg m1 .rdx = a ∧
      ErrArgs s'.σ c.S (reg m1 .rsi) s'.hm s'.mem s'.tb kv m1 := by
  obtain ⟨hw1, hok1, hrsp1, hrdi1, hrdx1, hrcx1⟩ := hS
  set env := c.env m [] [] ret with henv
  have hwf : env.WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hptr : ∀ off : Int, (Sym.ptr 0 off).eval env = c.R - 8#64 + BitVec.ofInt 64 off := fun off ↦ by
    show Env.base _ 0 + _ = _
    rw [Env.base_eq hb0]
  have hrsp : rspOf m1 = c.R - 8#64 := by
    show m1.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1, hptr]
    simp
  obtain ⟨hk, hs, hW, hkeep⟩ := h.on.leafW hwf hm1 hw1 hok1
  have hrdi : reg m1 .rdi = c.slot 144 := (hm1.regs .rdi _ hrdi1).trans ((hptr 152).trans (ptr_slot c 144))
  have hrcx : reg m1 .rcx = c.slot 1024 := (hm1.regs .rcx _ hrcx1).trans ((hptr 1032).trans (ptr_slot c 1024))
  have ha32 : a < 2 ^ 32 := by have := h.lt; unfold maxCells at this; omega
  have hrdx : u32Arg m1 .rdx = a := by
    unfold u32Arg
    rw [show reg m1 .rdx = (Sym.un .trunc .W32 (.reg .r15)).eval env from hm1.regs .rdx _ hrdx1]
    show (BitVec.setWidth 32 (UnOp.apply .trunc .W32 (reg m .r15))).toNat = a
    rw [h.r15]
    simp [UnOp.apply, low, ext, Width.bits]
    omega
  -- `k`'s spill, which the leaf kept.
  have kept : ∀ {o v : Nat}, o + 8 + 8 ≤ frameBytes → 8 ≤ o → WordAt m.dmem (c.slot o) 8 v →
      WordAt m1.dmem (c.slot o) 8 v := fun hle h8 hw ↦
    h.on.slot_kept hwf hm1 hw1 (by simp) hle (by decide)
      (by simp only [List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte, decide_eq_true_eq,
        Bool.or_eq_true]; omega) hw
  have e8 : c.slot 1024 + 8#64 = c.slot 1032 := c.slot_shift 1024 8 |>.symm
  have e16 : c.slot 1024 + 16#64 = c.slot 1040 := c.slot_shift 1024 16 |>.symm
  have hv : WordE m1.dmem (c.slot 1024) kv :=
    ⟨kept (by decide) (by decide) h.spills.1, by rw [e8]; exact kept (by decide) (by decide) h.spills.2.1,
      by rw [e16]; exact kept (by decide) (by decide) h.spills.2.2⟩
  refine ⟨hrsp, hk, hs, fun p hp ↦ (hW p hp).2.1, hkeep, hrdi, hrdx, ?_⟩
  rw [hrsi]
  exact h.on.errArgs hrsp hk hs (fun p hp ↦ (hW p hp).2.1) hrdi (oo := 144) (by decide) hrcx
    (ov := 1024) (by decide) (by decide) hv

/-! ## `Mem::conflict` -/

/-- **The cell written with another word** (6689): `Mem::conflict` builds the error, which the
handler copies to the result, the error exit (`OpErr`); or a stop. -/
theorem set_conflict (hpl : Placed ExecuteMem.code k) (hcf : MemConflictSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {m0 m : MachineData} {a : Nat} {s' : LS}
    (h : SetSt c s L m0 a kv s' m) (hlt : a < s'.mem.used)
    (hrun : ∃ e, runOp c.plan s.ks s.mem s.r (.set o kv) = .error e ∧ 0 = SegWalk.faultTag e) :
    Eventually (step1 Host.exe) (fun st ↦ OpErr c k s L (.set o kv) m0 st ∨ FailStop c.Wide st)
      ⟨m, Host.addrOf (k + 6689)⟩ := by
  obtain ⟨hw1, hok1, hrsp1, hrdi1, hrdx1, hrcx1, -⟩ := errCall_leaf wConf.S0 (by simp)
  set env := c.env m [] [] (Host.addrOf (k + 6696)).toBitVec with henv
  have hwf : env.WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone m := h.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hnw := h.on.frame_noWrap
  have hb2 : env.regions[2]? = some (c.ma, memBytes) := rfl
  refine walk_then hpl wConf hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hrsi : reg st1.data .rsi = c.ma := by
    show st1.data.regs.get64 .rsi = _
    rw [hm1.regs .rsi _ errCall_rsi.1]
    have := eval_ptr hb2 0
    simpa using this
  obtain ⟨hrsp, hk, hs, hW, hkeep, hrdi, hrdx, hargs⟩ :=
    h.callArgs hm1 ⟨hw1, hok1, hrsp1, hrdi1, hrdx1, hrcx1⟩ hrsi
  have H1 : Held c s' st1.data.dmem := h.on.held.of_agree hk fun p hp ↦ hs p fun hw ↦ hW p hw hp
  refine h.on.memCall_leaf hwf hm1 hrsp1 hw1 hok1 hpc1 (((hcf s'.σ s'.hm s'.mem s'.tb kv).part fun (n : TextCalls c.rt c.S) ↦ n.conflict s'.σ s'.hm s'.mem s'.tb kv).at _)
    (fun hP ↦ ⟨by rw [hrsi]; exact hP, hargs, by rw [hrdx]; exact hlt⟩)
    (Wc := InRange (c.slot 144) errBytes)
    (ret' := fun x' eb hm' m' ↦ x' = s'.mem ∧
      (∃ f pc, NewErrAt m'.dmem (c.slot 144) f pc eb ∧ (∀ i < 4, f i = some 0) ∧ c.PcIs pc) ∧
      ∀ b ∈ eb, b ∉ ({ s' with mem := x', hm := hm' } : LS).blocks)
    (fun m' hQ ↦ ?_) (out_free h.on) hbaby (fun st hw ↦ .done _ (.inr (hw.imp (h.on.leaf_wide hwf hm1 hw1 hok1 hrsi))))
    (fun st2 hpc2 x' eb σ' hm' tb' hon2 hstep2 hret hkeep1 _ hfr _ ↦ ?_)
  · obtain ⟨eb, hpost⟩ := hQ
    rw [hrsi, hrdi] at hpost
    obtain ⟨σ'', hhd⟩ := hpost.eb_handed
    exact ⟨s'.mem, eb, hpost.ret_mono fun hm' m'' ⟨f, pc, hnew, hpcw, h0, hnot⟩ ↦
      ⟨rfl, ⟨f, pc, hnew, h0, pcIs_of_mem H1 hpcw⟩, H1.fresh_of_call (WalkMem.NewErrAt.pos hnew) rfl hhd hnot.1⟩⟩
  -- Back at 6696: the error (its capacity below `2^63`, not `Ok`'s niche) staged.
  obtain ⟨rfl, ⟨f, pc, hnew, h0, hpcI⟩, hfresh⟩ := hret
  set s2 : LS := { s' with σ := σ', mem := s'.mem, hm := hm', tb := tb' } with hs2
  have hstepT : Step c s s2 eb m0 st2.data := Step.trans h.on0 h.on h.step hstep2
  have hks : KeepsSlots c m0 st2.data :=
    KeepsSlots.trans (KeepsLocals.slots h.keeps)
      (KeepsSlots.trans (KeepsLocals.slots hkeep1) (slots_of_out hnw hfr))
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 sNone st2.data := hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨cap, ptr, hcap, hcap63, -⟩ := id hnew
  have hload : env2.load 0 152 8 = BitVec.ofNat 64 cap :=
    load_of_wordAt (o := 152) (Env.base_eq hb0₂) (by rw [slot_eq c 144]; exact hcap)
  refine walk_then hpl wConfRet hwf2 ⟨trivial, trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨_, hc3, _⟩ ↦ ?_, fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  · -- 3703: `Ok`'s niche, which the error's capacity rules out.
    exfalso
    have hc : (BitVec.ofNat 64 cap == BitVec.ofNat 64 18446744073709551615) = true := by
      have := hc3.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at this
      rwa [show env2.load 0 152 8 = _ from hload] at this
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  -- 8094: staged at `472`, then at `760`, then the exit.
  obtain ⟨hrax3, hrcx3, hrdx3, hrsp3⟩ := errStage_leaf wConfRet.S1 (by simp)
  obtain ⟨hcp3, hww3, hff3⟩ := confStage_leaf
  have hE := ErrStagedE.of_leaf hon2 hm3 hrax3 hrcx3 hrdx3 hcp3 (by decide)
  obtain ⟨hon3, kl3, -⟩ := hon2.leaf hwf2 hm3 hrsp3 hww3 hff3
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 := hm3.sameOutside_within hwf2 hww3
  have hok3 := hon2.spills_ok (ex := []) (ret := 0) hff3
  have hstep3 : Step c s s2 eb m0 st3.data :=
    hstepT.then_fixed hon2 hk3 hs3 fun p hp ↦ c.frame_or_name (hok3 p hp).1.1
  refine (stage_8094 hpl hon3 hpc3 hE).bind fun st4 ⟨hpc4, hon4, kl4, hlift4, hE4⟩ ↦ ?_
  exact set_errTail hpl hon4 hpc4 hE4 hnew h0 hpcI (hlift4 hstep3)
    (KeepsSlots.trans hks (KeepsSlots.trans (KeepsLocals.slots kl3) (KeepsLocals.slots kl4))) hfresh hrun |>.mono fun _ h ↦ .inl h

/-! ## `Mem::spread` -/

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- **The check `a < used`** (`cmp %r15, 736(%rsi)`; `ja`), R15 `a`, `used` the `Mem`'s word at
`736`. -/
theorem covered_eval {a u : Nat} (h15 : env.regs .r15 = BitVec.ofNat 64 a)
    (hu : env.load 2 736 8 = BitVec.ofNat 64 u) (hu64 : u < 2 ^ 64) (ha64 : a < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 (.load 2 736 8) (.reg .r15)))
      (.not (.cmp .eq .W64 (.load 2 736 8) (.reg .r15)))).eval env = decide (a < u) := by
  have hg := grow_eval (t := .reg .r15) hu h15 hu64 ha64
  have e : (SBool.and (.not (.cmp .ult .W64 (.load 2 736 8) (.reg .r15)))
      (.not (.cmp .eq .W64 (.load 2 736 8) (.reg .r15)))).eval env =
      !((SBool.or (.cmp .ult .W64 (.load 2 736 8) (.reg .r15))
        (.cmp .eq .W64 (.load 2 736 8) (.reg .r15))).eval env) := by
    show (!_ && !_) = !(_ || _)
    rw [Bool.not_or]
  rw [e, hg]
  by_cases h : u ≤ a
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

end

/-- **At `Mem::spread`'s call** (6722): `SetSt`, RSI `ma`, R12 and R13 the cell's page and its
index in it. -/
structure SpreadSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (a : Nat) (kv : E) (s' : LS)
    (m : MachineData) : Prop where
  set : SetSt c s L m0 a kv s' m
  rsi : reg m .rsi = c.ma
  r12 : reg m .r12 = BitVec.ofNat 64 (a / pageCells)
  r13 : reg m .r13 = BitVec.ofNat 64 (a % pageCells)

/-- **The cell was linked** (6722): `Mem::spread` carries `k` to the cells linked to `a`. Its error:
the handler copies it to the result, the error exit (`OpErr`); its `Ok` `x'`: the bump (3709) with
the `Mem` `x'` (the leaf to `Mem::grow`, 6734, `used ≤ a`, is excluded); or a stop. -/
theorem set_spread (hpl : Placed ExecuteMem.code k) (hsp : MemSpreadSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {m0 m : MachineData} {a : Nat} {s' : LS}
    (h : SpreadSt c s L m0 a kv s' m) (hlt : a < s'.mem.used) {R : MachineState → Prop}
    (herr : ∀ st, OpErr c k s L (.set o kv) m0 st → R st) (hstop : ∀ st, FailStop ((∃ f, runOp c.plan s.ks s.mem s.r (.set o kv) = .error f) ∧ c.Wide) st → R st)
    (hrun : (∃ e, s'.mem.spread a kv = .error e) →
      ∃ e, runOp c.plan s.ks s.mem s.r (.set o kv) = .error e ∧ 0 = SegWalk.faultTag e)
    (hok : ∀ (st : MachineState) (s2 : LS), st.pc = Host.addrOf (k + 3709) →
      BumpSt c s L m0 a kv s2 st.data → s'.mem.spread a kv = .ok s2.mem →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 6722)⟩ := by
  have hS := h.set
  obtain ⟨hw1, hok1, hrsp1, hrdi1, hrdx1, hrcx1, h15, hbx, hbp, h14, h12, h13⟩ :=
    errCall_leaf wSpread.S0 (by simp)
  set env := c.env m [] [] (Host.addrOf (k + 6728)).toBitVec with henv
  have hwf : env.WFRo := hS.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone m := hS.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hnw := hS.on.frame_noWrap
  refine walk_then hpl wSpread hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hrsi : reg st1.data .rsi = c.ma := (hm1.regs .rsi _ errCall_rsi.2).trans h.rsi
  obtain ⟨hrsp, hk, hs, hW, hkeep, hrdi, hrdx, hargs⟩ :=
    hS.callArgs hm1 ⟨hw1, hok1, hrsp1, hrdi1, hrdx1, hrcx1⟩ hrsi
  have H1 : Held c s' st1.data.dmem := hS.on.held.of_agree hk fun p hp ↦ hs p fun hw ↦ hW p hw hp
  refine hS.on.memCall_leaf hwf hm1 hrsp1 hw1 hok1 hpc1 (((hsp s'.σ s'.hm s'.mem s'.tb kv).part fun (n : TextCalls c.rt c.S) ↦ n.spread s'.σ s'.hm s'.mem s'.tb kv).at _)
    (fun hP ↦ ⟨by rw [hrsi]; exact hP, hargs⟩)
    (Wc := InRange (c.slot 144) errBytes)
    (ret' := fun x' eb hm' m' ↦
      (s'.mem.spread a kv = .ok x' ∧ eb = [] ∧ WordAt m'.dmem (c.slot 144) 8 (2 ^ 64 - 1)) ∨
      ((∃ e, s'.mem.spread a kv = .error e) ∧
        (∃ f pc, NewErrAt m'.dmem (c.slot 144) f pc eb ∧ (∀ i < 4, f i = some 0) ∧ c.PcIs pc) ∧
        ∀ b ∈ eb, b ∉ ({ s' with mem := x', hm := hm' } : LS).blocks))
    (fun m' hQ ↦ ?_) (out_free hS.on) hbaby (fun st h ↦ .done _ (hstop st (h.imp fun ⟨⟨e, he⟩, hw⟩ ↦
      let ⟨f, hf, _⟩ := hrun ⟨e, hrdx ▸ he⟩; ⟨⟨f, hf⟩, hS.on.leaf_wide hwf hm1 hw1 hok1 hrsi hw⟩)))
    (fun st2 hpc2 x' eb σ' hm' tb' hon2 hstep2 hret hkeep1 hsv hfr _ ↦ ?_)
  · simp only [hrsi, hrdi, hrdx] at hQ
    cases hx : s'.mem.spread a kv with
    | ok x' =>
      rw [hx] at hQ
      exact ⟨x', [], hQ.ret_mono fun _ _ hw ↦ .inl ⟨rfl, rfl, hw⟩⟩
    | error e =>
      rw [hx] at hQ
      obtain ⟨x', eb, hpost⟩ := hQ
      obtain ⟨σ'', hhd⟩ := hpost.eb_handed
      exact ⟨x', eb, hpost.ret_mono fun hm' m'' ⟨f, pc, hnew, hpcw, h0, hnot⟩ ↦
        .inr ⟨⟨e, rfl⟩, ⟨f, pc, hnew, h0, pcIs_of_mem H1 hpcw⟩,
          H1.fresh_of_call (WalkMem.NewErrAt.pos hnew) rfl hhd hnot⟩⟩
  -- Back at 6728.
  set s2 : LS := { s' with σ := σ', mem := x', hm := hm', tb := tb' } with hs2
  have hstepT : Step c s s2 eb m0 st2.data := Step.trans hS.on0 hS.on hS.step hstep2
  have hks : KeepsSlots c m0 st2.data :=
    KeepsSlots.trans (KeepsLocals.slots hS.keeps)
      (KeepsSlots.trans (KeepsLocals.slots hkeep1) (slots_of_out hnw hfr))
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb2₂ : env2.regions[2]? = some (c.ma, memBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 sNone st2.data := hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  -- The callee-saved registers and the frame above `R`, kept.
  have hcs : ∀ r : Reg64, calleeSaved r = true → wSpread.S0.reg r = some (.reg r) →
      reg st2.data r = reg m r := fun r hc hr ↦ (hsv.1 r hc).trans (hm1.regs r _ hr)
  have hkeepF : ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) errBytes p →
      st2.data.dmem.get? p = m.dmem.get? p := fun p hp hn ↦
    (hfr p hp hn).trans (hs p (not_leafW_ret hnw hp))
  -- The result's first word, as the walk loads it.
  have hnicheE : ∀ v : Nat, WordAt st2.data.dmem (c.slot 144) 8 v →
      (SBool.cmp .eq .W64 (.load 0 152 8) (.lit 18446744073709551615)).eval env2 =
        decide (v = 2 ^ 64 - 1) := fun v hv ↦ by
    have hl : env2.load 0 152 8 = BitVec.ofNat 64 v :=
      load_of_wordAt (o := 152) (Env.base_eq hb0₂) (by rw [slot_eq c 144]; exact hv)
    have hv64 : v < 2 ^ 64 := by have := E1.wordAt_lt hv; simpa using this
    show CmpOp.apply .eq .W64 (env2.load 0 152 8) (BitVec.ofNat 64 18446744073709551615) = _
    rw [hl]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64] at this
      omega
    · intro he; rw [he]; rfl
  rcases hret with ⟨hx, rfl, hniche⟩ | ⟨hx, ⟨f, pc, hnew, h0, hpcI⟩, hfresh⟩
  · -- `Ok`: the result is `Ok`'s niche.
    have hn := hnicheE _ hniche
    have hlt' : a < x'.used := Nat.lt_of_lt_of_le hlt (Set.used_le_spread hx)
    have hu64 : x'.used < 2 ^ 64 := by
      have := E1.wordAt_lt hon2.held.mem.mem.used; simpa using this
    have h15' : env2.regs .r15 = BitVec.ofNat 64 a := by
      show reg st2.data .r15 = _
      rw [hcs .r15 rfl h15]; exact hS.r15
    have hcov := covered_eval h15' (mem_load (o := 736) hon2.held.mem.mem.used) hu64
      (by have := hS.lt; unfold maxCells at this; omega)
    obtain ⟨hmem3, hrsp3, -, h153, hbx3, hbp3, h143, h123, h133⟩ := spreadOk_leaf
    refine walk_then hpl wSpreadRet hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨_, hc3, _⟩ ↦ ?_, fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, hc3, _⟩ ↦ ?_, trivial⟩
    · exfalso
      have h1 : (!(SBool.cmp .eq .W64 (.load 0 152 8) (.lit 18446744073709551615)).eval env2) =
        true := hc3.1
      rw [hn] at h1
      simp at h1
    · -- 3709: the bump.
      have wk : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → 256 ≤ o + 8 →
          WordAt m.dmem (c.slot o) n v → WordAt st2.data.dmem (c.slot o) n v :=
        fun hle hn h256 hw ↦ wordAt_keep hw fun p hp ↦
          hkeepF p (slot_above hnw hle hn hp) (not_out hnw hle hn h256 hp)
      have hS2 : SetSt c s L m0 a kv s2 st2.data :=
        ⟨hS.on0, hon2, hstepT, fun p hp ↦ (hkeepF p (local_above hnw hp) fun hw ↦
            out_not_local hS.on hw hp).trans (hS.keeps p hp),
          wk (by decide) (by decide) (by decide) hS.count, hS.lt,
          by rw [hcs .r15 rfl h15]; exact hS.r15,
          by rw [hcs .rbx rfl hbx, hcs .rbp rfl hbp, hcs .r14 rfl h14]; exact hS.lanes,
          ⟨wk (by decide) (by decide) (by decide) hS.spills.1,
            wk (by decide) (by decide) (by decide) hS.spills.2.1,
            wk (by decide) (by decide) (by decide) hS.spills.2.2⟩, hS.same⟩
      refine hok st3 s2 hpc3 ⟨hS2.noWrite hwf2 hm3 hmem3 hrsp3 h153 hbx3 hbp3 h143, hlt', ?_, ?_⟩ hx
      · rw [show reg st3.data .r12 = reg st2.data .r12 from hm3.regs .r12 _ h123,
          hcs .r12 rfl h12]; exact h.r12
      · rw [show reg st3.data .r13 = reg st2.data .r13 from hm3.regs .r13 _ h133,
          hcs .r13 rfl h13]; exact h.r13
    · exfalso
      have h1 : (SBool.and (.not (.cmp .ult .W64 (.load 2 736 8) (.reg .r15)))
          (.not (.cmp .eq .W64 (.load 2 736 8) (.reg .r15)))).eval env2 = false := hc3.1
      rw [hcov] at h1
      exact absurd hlt' (by simpa using h1)
  · -- The error: staged at 8113, then the exit.
    obtain ⟨cap, ptr, hcap, hcap63, -⟩ := id hnew
    have hn := hnicheE _ hcap
    refine walk_then hpl wSpreadRet hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, hc3, _⟩ ↦ ?_, fun st3 ⟨_, hc3, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨hrax3, hrcx3, hrdx3, hrsp3⟩ := errStage_leaf wSpreadRet.S0 (by simp)
      obtain ⟨hcp3, hww3, hff3⟩ := spreadStage_leaf
      have hE := ErrStagedE.of_leaf hon2 hm3 hrax3 hrcx3 hrdx3 hcp3 (by decide)
      obtain ⟨hon3, kl3, -⟩ := hon2.leaf hwf2 hm3 hrsp3 hww3 hff3
      have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
      have hs3 := hm3.sameOutside_within hwf2 hww3
      have hok3 := hon2.spills_ok (ex := []) (ret := 0) hff3
      exact (set_errTail hpl hon3 hpc3 hE hnew h0 hpcI
        (hstepT.then_fixed hon2 hk3 hs3 fun p hp ↦ c.frame_or_name (hok3 p hp).1.1)
        (KeepsSlots.trans hks (KeepsLocals.slots kl3)) hfresh (hrun hx)).mono fun st' h' ↦ herr st' h'
    all_goals
      exfalso
      have h1 : (!(SBool.cmp .eq .W64 (.load 0 152 8) (.lit 18446744073709551615)).eval env2) =
        false := hc3.2.1
      rw [hn] at h1
      simp at h1
      omega

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
