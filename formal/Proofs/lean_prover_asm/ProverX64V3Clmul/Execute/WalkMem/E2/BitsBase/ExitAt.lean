module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.Exit
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Get

/-!
# `walk::<Mem>`'s faults (x86-64): to the error exit, from any `ExecError::new` call

`fault_exitT` is `BitsBase.fault_exit` with the error's slot `oo`, the fault's slot `of` (its tag
there at the call, written by the walk or by a callee before it), the
call's return `i1` and the walk from there to the error exit (7658) given (`fault_exit_at`: `oo =
144`, `of = 464`): from `sNone` or with the `vmovaps` slots aligned (`.LBB484_1092`), and
its leaf may also write frame scratch (`.LBB484_1098` stages the error at `464(%rsp)`), which
`On.err_exit_scr` (`On.err_exit` with scratch) allows. `fault_exitG` is `fault_exitT` with the
tag written by the walk to the call.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec ErrNewPost NewErrAt errBytes faultBytes
  execErrorNewLabel)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

omit [Host] in
/-- A byte a leaf wrote in a range of `a :: l` is in `a` or in `l`. -/
theorem limW_cons {env : Env} {a : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)} {p : BitVec 64}
    (h : limW env (a :: l) p) : limW env [a] p ∨ limW env l p := by
  obtain ⟨q, hq, rest⟩ := h
  rcases List.mem_cons.mp hq with rfl | hq
  · exact .inl ⟨q, List.mem_singleton_self _, rest⟩
  · exact .inr ⟨q, hq, rest⟩

/-- **A leaf of the walk from `ExecError::new`'s return**: at the error exit (7658), slot `o`
copied to the result, frame scratch `lim2` written besides, RSP `R`; or at a directive under the
`Ok` niche's condition (`WalkMem.okAt`, `WalkMem.nicheAt`), which `NewErrAt` rules out. -/
def exitLeafOk (o : Nat) (lim2 : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  (decide (lf.stop = .at 7658) && copiesAt lf.S.mem 1 0 104 (o + 8) &&
      writesWithin lf.S ((1, 0, 104) :: lim2) && frameFree true [] lim2 &&
      lf.S.reg .rsp == some (.ptr 0 8)) ||
    ((decide ((okAt o, true) ∈ lf.conds) || decide ((nicheAt o, false) ∈ lf.conds)) &&
      match lf.stop with
      | .at _ => true
      | _ => false)

/-- **`On.err_exit`, the leaf also writing frame scratch** `lim` (`frameFree`), the error at any
frame slot `oo`. -/
theorem On.err_exit_scr {m m' : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S ((1, 0, 104) :: lim) = true)
    (hff : frameFree true [] lim = true) {d0 : DataMem} {f : Nat → Option UInt8}
    {pc t oo : Nat} {eb : List Region} (hnew : NewErrAt d0 (c.slot oo) f pc eb)
    (ht : WordAt d0 (c.slot oo + 24#64) 4 t) (h5 : t ≠ 5)
    (hres : ∀ i < 104, m'.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d0.get? (c.slot oo + BitVec.ofNat 64 i)) :
    On c s L m' ∧ KeepsLocals c true m m' ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
        Step c s0 s eb0 m0 m') ∧ ErrAt m'.dmem c.res eb := by
  set env := c.env m [] [] ret with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1 : env.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hnw := h.frame_noWrap
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem m'.dmem (limW env ((1, 0, 104) :: lim)) :=
    hm.sameOutside_within hwf hww
  have hok := h.spills_ok (ex := []) (ro := []) (ret := ret) hff
  have hmemR : (c.res, walkResBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwR : NoWrap c.res walkResBytes := h.fixed_noWrap hmemR
  have hres' : ∀ p, limW env [(1, 0, 104)] p → InRange c.res walkResBytes p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton.mp hq] at hb h1 h2
    have hb' : (c.res, walkResBytes) = (b, sz) := Option.some.inj (hb1.symm.trans hb)
    have hbr : b = c.res := (congrArg Prod.fst hb').symm
    rw [hbr] at h1 h2
    have hnwR' := hnwR
    unfold NoWrap at hnwR'
    rw [inRange_iff hnwR']
    have : walkResBytes = 104 := rfl
    simp only at h1 h2
    omega
  have hapRF : Apart (c.R - 8#64) frameBytes c.res walkResBytes :=
    h.fixed_apart (i := 0) (j := 1) (a := c.frameReg) (b := (c.res, walkResBytes)) (by decide)
      rfl rfl
  have hrsp' : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have hdf : m'.df = false := hm.df.trans h.df
  have hfix : ∀ p, limW env ((1, 0, 104) :: lim) p → InRegions c.fixedRegs p := fun p hp ↦ by
    rcases limW_cons hp with hp | hp
    · exact ⟨_, hmemR, hres' p hp⟩
    · exact c.frame_or_name (hok p hp).1.1
  refine ⟨h.of_fixed hrsp' hdf hk hs fun p hp ↦ ?_, fun p hp ↦ hs p fun hw ↦ ?_,
    fun hst ↦ hst.then_fixed h hk hs hfix, ErrAt.of_copy hnew ht h5 fun i hi ↦ hres i hi⟩
  · refine ⟨hfix p hp, ?_⟩
    rcases limW_cons hp with hp | hp
    · exact ⟨h.res_not_heldReads (hres' p hp),
        fun hl ↦ h.res_not_frame (hres' p hp) (local_inFrame (hl := false) hnw (.inl hl))⟩
    · exact (hok p hp).1.2
  · rcases limW_cons hw with hw | hw
    · exact not_inRange_of_apart hapRF hnw hnwR (local_inFrame hnw hp) (hres' p hw)
    · exact (hok p hw).2 hp

/-- **A fault in frame slot `of`, `ExecError::new` into frame slot `oo` with the program from slot
`op`, then the error exit**: the call leaf's facts (`hw1`, `h1`), the fault's tag `ft` at slot `of`
at the call (`htag`: the walk wrote it, or a callee did before), the call's return `i1` and the walk
to the error exit (`hw2`, from `sNone` or `BitDecompose.alignW`, its leaf copying slot `oo` to the
result and writing at most frame scratch `lim2` besides) given. -/
theorem fault_exitT (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)}
    {ft i1 oo of op : Nat}
    (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 104)] = true) (hooF : oo + 8 + 104 ≤ frameBytes)
    (hof : of + 8 + 72 ≤ frameBytes)
    (hap : oo + 104 ≤ of ∨ of + 72 ≤ oo)
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
      S1.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
      S1.reg .rsi = some (.load 0 (op + 8) 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htag : ∀ m1 : MachineData, Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 m1 →
      WordAt m1.dmem (c.slot of) 4 ft)
    (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot op) 8 c.ph.program.toNat)
    {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : bd = [] ∨ bd = BitDecompose.alignW) {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    (hlv : lv.all (exitLeafOk oo lim2) = true) :
    Eventually (step1 Host.exe) (FaultPost c k s L st0.data) st0 := by
  have hnw := hon0.frame_noWrap
  set env := c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb0' : env.base 0 = c.R - 8#64 := Env.base_eq hb0
  have hwf : env.WFRo := hon0.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env sNone st0.data := hon0.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  obtain ⟨hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ := h1
  refine walk_then hpl hw1 hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  -- At `ExecError::new`'s call.
  have hk1 : Kept st0.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st0.data.dmem st1.data.dmem (limW env lim) :=
    hm1.sameOutside_within hwf hww1
  have hok1 := hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec) hff1
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans hon0.df
  have hrdi : reg st1.data .rdi = c.slot oo := (hm1.regs .rdi _ hrdi1).trans (hslot oo)
  have hrcx : reg st1.data .rcx = c.slot of := (hm1.regs .rcx _ hrcx1).trans (hslot of)
  have hrsi : reg st1.data .rsi = c.ph.program := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1]
    show env.load 0 (op + 8) 8 = _
    rw [load_of_wordAt (o := op + 8) hb0' (by rw [slot_eq c op]; exact hprog)]
    simp
  have P := hon0.errNewPre hrsp hdf1 hk1 hs1 (fun p hp ↦ ⟨(hok1 p hp).1.1, (hok1 p hp).1.2.1⟩)
    (oo := oo) (of := of) hrdi hooF hrcx hof hap hrsi
  refine call_leafS (env := env) hpc1 (hS s.σ) P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h ↦ .done _ (.inr h)
  -- Back from `ExecError::new`: the loop's state with the runtime's new state.
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (reg st1.data .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    intro p hp
    rw [hrdi] at hp
    have hl := limW_of_slot (env := env) hb0 hnw (o := oo) (n := errBytes) hooF (by decide) hp
    have hok := (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
      (lim := [(0, oo + 8, oo + 8 + 104)]) (hl := true) hoo p hl).1
    have hf : InRange (c.R - 8#64) frameBytes p := by
      obtain ⟨h1, h2⟩ := slot_range hnw (o := oo) (n := errBytes) hooF (by decide) hp
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [inRange_iff hnw']
      have : frameBytes = 2696 := rfl
      have : errBytes = 104 := rfl
      omega
    exact ⟨hf, hok.2⟩
  obtain ⟨σ', tb', eb, hon2, hstep2, hnew, hfresh, hkeep2⟩ :=
    hon0.of_errNew hrsp hdf1 hk1 hs1 (fun p hp ↦ (hok1 p hp).1) hout hpost hrsp2' hbaby
  set s2 : LS := { s with σ := σ', tb := tb' } with hs2
  -- The locals, so far.
  have kl1 : KeepsLocals c true st0.data st1.data := fun p hp ↦ hs1 p fun hw ↦ (hok1 p hw).2 hp
  have kl2 : KeepsLocals c true st1.data st2.data := fun p hp ↦
    hkeep2 p (local_inFrame hnw hp) fun hin ↦ by
      rw [hrdi] at hin
      have hl := limW_of_slot (env := env) hb0 hnw (o := oo) (n := errBytes) hooF
        (by decide) hin
      exact (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
        (lim := [(0, oo + 8, oo + 8 + 104)]) (hl := true) hoo p hl).2 hp
  -- The fault's tag `ft` at slot `of`, which `ExecError::new` copies.
  have htag1 : WordAt st1.data.dmem (c.slot of) 4 ft := htag st1.data hm1
  have htag2 : WordAt st2.data.dmem (c.slot oo + 24#64) 4 ft := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
    have hw := wordAt_copy (d := st1.data.dmem) (d' := st2.data.dmem) (a := c.slot of)
      (a' := c.slot oo + 24#64) (o := 0) (n := 4) (v := ft) (fun i hi ↦ by
        rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← hrdi]
        exact hf i (by have : faultBytes = 72 := rfl; omega) |>.trans (by rw [hrcx]))
      (by rw [BitVec.add_zero]; exact htag1)
    rwa [BitVec.add_zero] at hw
  -- Back at i1: the walk to the error exit.
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1₂ : env2.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 (handlerS [] [] [] [] [] [] bd) st2.data :=
    hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (by
      rcases hbd with rfl | rfl
      · exact fun _ h ↦ absurd h List.not_mem_nil
      · exact BitDecompose.alignW_ok hon2) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have hok : ∀ lf ∈ lv, exitLeafOk oo lim2 lf = true := fun lf hlf ↦ List.all_eq_true.mp hlv lf hlf
  refine walk_cases hpl hw2 hwf2 (fun lf hlf ↦ ?_) hpc2 hm2 fun lf hlf st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_
  · have h := hok lf hlf
    simp only [exitLeafOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩ | ⟨-, h⟩
    · rw [hs]; trivial
    · revert h; cases lf.stop <;> simp [Stop.RetOk]
  have h := hok lf hlf
  simp only [exitLeafOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hs, hcopy⟩, hww3⟩, hff3⟩, hrsp3⟩ | ⟨hc, -⟩
  rotate_left
  · -- `ExecError::new`'s `Ok` niche, which its error's capacity below `2^63` rules out.
    exfalso
    obtain ⟨cap, ptr, hcap, hcap63, -⟩ := id hnew
    have hload : env2.load 0 (oo + 8) 8 = BitVec.ofNat 64 cap :=
      load_of_wordAt (o := oo + 8) (Env.base_eq hb0₂) (by rw [slot_eq c oo, ← hrdi]; exact hcap)
    have h1 : (okAt oo).eval env2 = true := by
      rcases hc with hc | hc
      · exact mem_of_allOf hc3 hc
      · have := mem_of_allOf hc3 hc
        simp only [nicheAt, SBool.eval, Bool.not_eq_false'] at this
        exact this
    simp only [okAt, SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h1
    rw [show env2.load 0 (oo + 8) 8 = _ from hload] at h1
    have h2 := congrArg BitVec.toNat (beq_iff_eq.mp h1)
    simp only [BitVec.toNat_ofNat, Width.bits] at h2
    omega
  rw [hs] at hpc3
  refine .done _ (.inl ⟨hpc3, ?_⟩)
  have hmap : ∀ i < 104,
      (env2.mem0.get? (env2.base 0 + BitVec.ofNat 64 (oo + 8 + i))).isSome := fun i hi ↦ by
    rw [Env.base_eq hb0₂]
    exact (hon2.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by have : frameBytes = 2696 := rfl; omega))).1
  have hres : ∀ i < 104, st3.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      st2.data.dmem.get? (c.slot oo + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := Match.copy_bytes hm3 hcopy hb1₂ (by decide) hmap i hi
    rw [Nat.zero_add] at this
    rw [this, c.slot_add oo i, Nat.add_assoc, Env.base_eq hb0₂]
    rfl
  rw [hrdi] at hnew
  obtain ⟨hon3, kl3, hlift, herr⟩ := On.err_exit_scr hon2 hm3 hrsp3 hww3 hff3 hnew htag2 hft5 hres
  exact ⟨kl1.trans (kl2.trans kl3), s2, eb, hon3, hlift hstep2, herr, hfresh, rfl, rfl⟩

/-- **A fault, `ExecError::new` into frame slot `oo` with the fault at slot `of` and the program
from slot `op`, then the error exit**: the call's return `i1` and the walk to the error exit
(`hw2`, from `sNone` or `BitDecompose.alignW`, its leaf copying slot `oo` to the result and writing
at most frame scratch `lim2` besides) given. -/
theorem fault_exitG (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {tv : Sym}
    {ft i1 oo of op : Nat}
    (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 104)] = true) (hooF : oo + 8 + 104 ≤ frameBytes)
    (hof : of + 8 + 72 ≤ frameBytes)
    (hap : oo + 104 ≤ of ∨ of + 72 ≤ oo)
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
      S1.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
      S1.reg .rsi = some (.load 0 (op + 8) 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (of + 8 + t) S1.mem == some (tv, t)) = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htv : ∀ r, tv.eval (c.env st0.data [] [] r) = BitVec.ofNat 64 ft) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot op) 8 c.ph.program.toNat)
    {bd : List (Sym × Nat)} {lim2 : List (Nat × Nat × Nat)}
    (hbd : bd = [] ∨ bd = BitDecompose.alignW) {cuts : List Nat} {lv : List Leaf}
    (hw2 : run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv)
    (hlv : lv.all (exitLeafOk oo lim2) = true) :
    Eventually (step1 Host.exe) (FaultPost c k s L st0.data) st0 := by
  have hb0 : (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec).regions[0]? =
      some (c.R - 8#64, frameBytes) := rfl
  obtain ⟨hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, htag⟩ := h1
  refine fault_exitT hpl hS hbaby hoo hooF hof hap hw1 ⟨hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩
    hon0 hpc (fun m1 hm1 ↦ ?_) hft5 hprog hbd hw2 hlv
  -- The fault's tag `ft`, which the walk wrote to slot `of`.
  refine wordAt_of_digits (by omega) fun t ht ↦ ?_
  have e : c.slot of + BitVec.ofNat 64 t = c.R - 8#64 + BitVec.ofNat 64 (of + 8 + t) := by
    rw [c.slot_add of t, Nat.add_assoc]
  have hf : findWrite 0 (of + 8 + t) S1.mem = some (tv, t) := by
    have := List.all_eq_true.mp htag t (List.mem_range.mpr ht)
    simpa using this
  rw [e, hm1.mem 0 _ _ hb0 (of + 8 + t) (by omega)]
  unfold memByte
  have htv' : tv.eval (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) =
      BitVec.ofNat 64 ft := htv _
  rw [hf]
  simp only [htv', Sym.byteOf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show ft < 2 ^ 64 by omega), Nat.pow_mul]

/-- **A fault, `ExecError::new` into slot `144` with the fault at slot `464`, then the error
exit**: `fault_exitG`'s instance. -/
theorem fault_exit_at (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {tv : Sym}
    {ft i1 : Nat}
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some (.load 0 48 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (472 + t) S1.mem == some (tv, t)) = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htv : ∀ r, tv.eval (c.env st0.data [] [] r) = BitVec.ofNat 64 ft) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat)
    {bd : List (Sym × Nat)} {S3 : SState} {lim2 : List (Nat × Nat × Nat)}
    (hbd : bd = [] ∨ bd = BitDecompose.alignW)
    (hw2 : run ExecuteMem.code jt [7658] i1 (handlerS [] [] [] [] [] [] bd) =
      some [⟨[], S3, .at 7658⟩])
    (h3 : copiesAt S3.mem 1 0 104 152 = true ∧ writesWithin S3 ((1, 0, 104) :: lim2) = true ∧
      frameFree true [] lim2 = true ∧ S3.reg .rsp = some (.ptr 0 8)) :
    Eventually (step1 Host.exe) (FaultPost c k s L st0.data) st0 :=
  fault_exitG hpl hS hbaby (oo := 144) (of := 464) (op := 40) (by decide) (by decide) (by decide)
    (by decide)
    hw1 h1 hon0 hpc htv hft hft5 hprog (lim2 := lim2) hbd hw2 (by
      obtain ⟨h1, h2, h3, h4⟩ := h3
      have h1' : copiesAt S3.mem 1 0 104 (144 + 8) = true := h1
      simp only [List.all_cons, List.all_nil, Bool.and_true, exitLeafOk, decide_true, h1', h2, h3,
        h4, beq_self_eq_true, Bool.and_self, Bool.true_or])

#guard_axioms On.err_exit_scr
#guard_axioms fault_exitT
#guard_axioms fault_exitG
#guard_axioms fault_exit_at

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase
