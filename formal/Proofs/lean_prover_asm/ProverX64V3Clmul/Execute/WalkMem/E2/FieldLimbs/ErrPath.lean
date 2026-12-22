module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Entry
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the value's cell past `MAX_CELLS`

At 902 the value's cell `fp + value` is at or past `MAX_CELLS`: `ExecError::new` makes the
`OutOfMemory` error (its tag `6` at slot `464`) into slot `144` (`wErr`), then the error is copied
to the walk's result and the handler jumps to the error exit (`wErrRet`, 7658). `err_step`: from
`AtCell` at 902, `HintPost`'s error branch, or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec ErrNewPost NewErrAt errBytes faultBytes
  execErrorNewLabel)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)
open ProverAsm.Model.Execute (RHint maxCells Fault runHint)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- The `Ok` niche's test after `ExecError::new`: slot `144`'s first word is not `-1`. -/
def nicheC : SBool := .not (.cmp .eq .W64 (.load 0 152 8) (.lit 18446744073709551615))

/-- **`ExecError::new` for `OutOfMemory`, then the error exit**: from the loop at `s` (`On`) at
`i0`, a walk from `sNone` to the call of `ExecError::new` into slot `144` with the fault's tag `6`
at slot `464` and the program from slot `q` (`h1`), then from its return `i1` a walk that copies
slot `144` to the result and jumps to the error exit (7658) unless the result is `Ok`'s niche
(`h3`), which the error's capacity below `2^63` rules out. The machine reaches the error exit with
the locals kept and the loop in a state of the call's runtime, the error at the result, its blocks
new; or a stop. -/
theorem oom_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 i1 j q : Nat} {S1 S3 S4 : SState}
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
      S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some (.load 0 (q + 8) 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 [(0, 0, 8), (0, 472, 476)] = true ∧
      frameFree true [] [(0, 0, 8), (0, 472, 476)] = true)
    (hw2 : run ExecuteMem.code jt [7658, j] i1 sNone =
      some [⟨[(nicheC, true)], S3, .at 7658⟩, ⟨[(nicheC, false)], S4, .at j⟩])
    (h3 : copiesAt S3.mem 1 0 104 152 = true ∧ writesWithin S3 [(1, 0, 104)] = true ∧
      S3.reg .rsp = some (.ptr 0 8))
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (hprog : WordAt st0.data.dmem (c.slot q) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7658) ∧
      KeepsLocals c true st0.data st.data ∧ ∃ (s' : LS) (eb : List Region), On c s' L st.data ∧
        Step c s s' eb st0.data st.data ∧ ErrAt st.data.dmem c.res eb ∧
        (∀ b ∈ eb, b ∉ s'.blocks) ∧ s'.ks = s.ks ∧ s'.es = s.es) ∨ AtStop st) st0 := by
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
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ := h1
  refine walk_then hpl hw1 hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  -- At `ExecError::new`'s call.
  have hk1 : Kept st0.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st0.data.dmem st1.data.dmem (limW env [(0, 0, 8), (0, 472, 476)]) :=
    hm1.sameOutside_within hwf hww1
  have hok1 := hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec) hff1
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans hon0.df
  have hrdi : reg st1.data .rdi = c.slot 144 := (hm1.regs .rdi _ hrdi1).trans (hslot 144)
  have hrcx : reg st1.data .rcx = c.slot 464 := (hm1.regs .rcx _ hrcx1).trans (hslot 464)
  have hrsi : reg st1.data .rsi = c.ph.program := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1]
    show env.load 0 (q + 8) 8 = _
    rw [load_of_wordAt (o := q + 8) hb0' (by rw [slot_eq c q]; exact hprog)]
    simp
  have P := hon0.errNewPre hrsp hdf1 hk1 hs1 (fun p hp ↦ ⟨(hok1 p hp).1.1, (hok1 p hp).1.2.1⟩)
    (oo := 144) (of := 464) hrdi (by decide) hrcx (by decide) (by decide) hrsi
  refine call_leafS (env := env) hpc1 (hS s.σ) P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h ↦ .done _ (.inr h)
  -- Back from `ExecError::new`: the loop's state with the runtime's new state.
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (reg st1.data .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    intro p hp
    rw [hrdi] at hp
    have hl := limW_of_slot (env := env) hb0 hnw (o := 144) (n := errBytes) (by decide) (by decide) hp
    have hok := (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
      (lim := [(0, 152, 256)]) (hl := true) (by decide) p hl).1
    have hf : InRange (c.R - 8#64) frameBytes p := by
      obtain ⟨h1, h2⟩ := slot_range hnw (o := 144) (n := errBytes) (by decide) (by decide) hp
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
      have hl := limW_of_slot (env := env) hb0 hnw (o := 144) (n := errBytes) (by decide)
        (by decide) hin
      exact (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
        (lim := [(0, 152, 256)]) (hl := true) (by decide) p hl).2 hp
  -- The fault's tag `6`, which the walk wrote to slot `464` and `ExecError::new` copied.
  have htag1 : WordAt st1.data.dmem (c.slot 464) 4 6 := by
    refine wordAt_of_digits (by decide) fun t ht ↦ ?_
    have e : c.slot 464 + BitVec.ofNat 64 t = c.R - 8#64 + BitVec.ofNat 64 (472 + t) := by
      rw [c.slot_add 464 t]
    rw [e, hm1.mem 0 _ _ hb0 (472 + t) (by have : frameBytes = 2696 := rfl; omega)]
    unfold memByte
    rw [hmem1]
    interval_cases t <;> rfl
  have htag2 : WordAt st2.data.dmem (c.slot 144 + 24#64) 4 6 := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
    have hw := wordAt_copy (d := st1.data.dmem) (d' := st2.data.dmem) (a := c.slot 464)
      (a' := c.slot 144 + 24#64) (o := 0) (n := 4) (v := 6) (fun i hi ↦ by
        rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← hrdi]
        exact hf i (by have : faultBytes = 72 := rfl; omega) |>.trans (by rw [hrcx]))
      (by rw [BitVec.add_zero]; exact htag1)
    rwa [BitVec.add_zero] at hw
  -- Back at `i1`: the walk to the error exit.
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1₂ : env2.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 sNone st2.data := hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨cap, ptr, hcap, hcap63, -⟩ := id hnew
  have hload : env2.load 0 152 8 = BitVec.ofNat 64 cap :=
    load_of_wordAt (o := 152) (Env.base_eq hb0₂) (by rw [slot_eq c 144, ← hrdi]; exact hcap)
  obtain ⟨hcopy, hww3, hrsp3⟩ := h3
  refine walk_then hpl hw2 hwf2 ⟨trivial, trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ .done _ (.inl ⟨hpc3, ?_⟩),
      fun st3 ⟨_, ⟨hc3, _⟩, _⟩ ↦ ?_, trivial⟩
  rotate_right
  · -- `j`: `ExecError::new`'s `Ok` niche, which its error's capacity below `2^63` rules out.
    exfalso
    have hc : (BitVec.ofNat 64 cap == BitVec.ofNat 64 18446744073709551615) = true := by
      have := hc3
      simp only [nicheC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false'] at this
      rwa [show env2.load 0 152 8 = _ from hload] at this
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  -- 7658: the result written, the locals kept, the loop's state the call's.
  have hmap : ∀ i < 104,
      (env2.mem0.get? (env2.base 0 + BitVec.ofNat 64 (152 + i))).isSome := fun i hi ↦ by
    rw [Env.base_eq hb0₂]
    exact (hon2.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by have : frameBytes = 2696 := rfl; omega))).1
  have hres : ∀ i < 104, st3.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      st2.data.dmem.get? (c.slot 144 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := Match.copy_bytes hm3 hcopy hb1₂ (by decide) hmap i hi
    rw [Nat.zero_add] at this
    rw [this, c.slot_add 144 i, Env.base_eq hb0₂]
    rfl
  rw [hrdi] at hnew
  obtain ⟨hon3, kl3, hlift, herr⟩ := hon2.err_exit hm3 hrsp3 hww3 hnew htag2 (by decide) hres
  exact ⟨kl1.trans (kl2.trans kl3), s2, eb, hon3, hlift hstep2, herr, hfresh, rfl, rfl⟩

/-- **The cell past `MAX_CELLS`**: from `AtCell` at 902, the error exit with `ExecError::new`'s
`OutOfMemory` at the result, or a stop. -/
theorem err_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value base len : Nat}
    (H : HintPre c s L i n hp sp (.fieldLimbs value base len) sid m) {st0 : MachineState}
    (hA : AtCell k m (s.r.fp + value) st0) (hpc : st0.pc = Host.addrOf (k + 902))
    (hge : maxCells ≤ s.r.fp + value) :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have hrun : runHint s.mem s.r (.fieldLimbs value base len) sid = .error .outOfMemory := by
    rw [runHint_fieldLimbs]
    simp [show ¬ (s.r.fp + value < maxCells) by omega]
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, -, hrsp1, hww1, hff1⟩ := err_leaf
  obtain ⟨hcopy, hww3, hrsp3⟩ := errRet_leaf
  refine (oom_exit hpl hS hbaby wErr ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1⟩ wErrRet
    ⟨hcopy, hww3, hrsp3⟩ hon0 hpc (q := 72) (by rw [hd0]; exact H.iter.2.2.2.2.2.1)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
