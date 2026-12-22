module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Entry
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model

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

omit [Host] in
/-- Region `0`'s byte `o + 8` is the slot `o`'s. -/
theorem slot_eq (c : Ctx) (o : Nat) : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by
  simpa using (c.slot_add o 0).symm

omit [Host] in
/-- A slot's `n` bytes are a range of region `0` in `limW`. -/
theorem limW_of_slot {env : Env} (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes))
    (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    {p : BitVec 64} (hp : InRange (c.slot o) n p) : limW env [(0, o + 8, o + 8 + n)] p := by
  obtain ⟨h1, h2⟩ := slot_range hnw hle hn hp
  exact ⟨(0, o + 8, o + 8 + n), List.mem_singleton_self _, c.R - 8#64, frameBytes, hb0, h1, by
    simp only; omega⟩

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
  have hnw := hon0.frame_noWrap
  set env := c.env st0.data [] [] (Host.addrOf (k + 909)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb0' : env.base 0 = c.R - 8#64 := Env.base_eq hb0
  have hwf : env.WFRo := hon0.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env sNone st0.data := hon0.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  -- The model fails: the cell is past `MAX_CELLS`.
  have hrun : runHint s.mem s.r (.fieldLimbs value base len) sid = .error .outOfMemory := by
    rw [runHint_fieldLimbs]
    simp [show ¬ (s.r.fp + value < maxCells) by omega]
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrdx1, hrsp1, hww1, hff1⟩ := err_leaf
  refine walk_then hpl wErr hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  -- At `ExecError::new`'s call.
  have hk1 : Kept st0.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st0.data.dmem st1.data.dmem (limW env [(0, 0, 8), (0, 472, 476)]) :=
    hm1.sameOutside_within hwf hww1
  have hok1 := hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + 909)).toBitVec) hff1
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans hon0.df
  have hrdi : reg st1.data .rdi = c.slot 144 := (hm1.regs .rdi _ hrdi1).trans (hslot 144)
  have hrcx : reg st1.data .rcx = c.slot 464 := (hm1.regs .rcx _ hrcx1).trans (hslot 464)
  have hrsi : reg st1.data .rsi = c.ph.program := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1]
    show env.load 0 80 8 = _
    rw [load_of_wordAt (o := 80) hb0' (by
      rw [slot_eq c 72]; show WordAt st0.data.dmem _ 8 _; rw [hd0]; exact H.iter.2.2.2.2.2.1)]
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
    have hok := (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + 909)).toBitVec)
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
  sorry

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
