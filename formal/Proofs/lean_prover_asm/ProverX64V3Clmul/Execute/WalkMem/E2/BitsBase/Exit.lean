module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.ErrPath
public import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `bits_base` failures (x86-64): to the error exit

`fault_exitAt`: from the loop at `s` (`On`), a walk that builds a fault of tag `ft` at slot `464`
and calls `ExecError::new` into slot `144`, then a walk from its return that copies the error to
the result and jumps to the error exit (7658). The machine reaches the error exit with the locals
kept and the loop in a state of the call's runtime, the error at the result, its blocks new; or a
stop. `fault_exit` is the call returning to 7571 (`wRet`).

`oom_exit` (`wOom`, 7096) and `heapErr_exit` (`wHeapErr`, 7551) are its two instances.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec ErrNewPost NewErrAt errBytes faultBytes
  execErrorNewLabel)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **The error exit after a fault**: the error at the result, owning new blocks `eb`, the locals
kept since `m0`, the loop in a state `s'` of the call's runtime; or a stop. -/
def FaultPost (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 7658) ∧ KeepsLocals c true m0 st.data ∧
    ∃ (s' : LS) (eb : List Region), On c s' L st.data ∧ Step c s s' eb m0 st.data ∧
      ErrAt st.data.dmem c.res eb ∧ (∀ b ∈ eb, b ∉ s'.blocks) ∧ s'.ks = s.ks ∧ s'.es = s.es) ∨
    AtStop st

/-- **A fault, `ExecError::new`, then the error exit**: from the loop at `s` (`On`) at `i0`, a walk
from `sNone` to the call of `ExecError::new` into slot `144` with the fault at slot `464`, its tag
`tv` (of value `ft`, not `Stop`'s `5`), the program from slot `40`, its writes in `lim` (off the
locals); from its return `i1`, a walk that copies slot `144` to the result and jumps to the error
exit (7658). -/
theorem fault_exitAt (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 i1 : Nat} {S1 S3 : SState} {lim : List (Nat × Nat × Nat)}
    {tv : Sym} {ft : Nat}
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (hw3 : run ExecuteMem.code jt [7658] i1 sNone = some [⟨[], S3, .at 7658⟩])
    (h3 : copiesAt S3.mem 1 0 104 152 = true ∧ writesWithin S3 [(1, 0, 104)] = true ∧
      S3.reg .rsp = some (.ptr 0 8))
    (h1 : S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some (.load 0 48 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (472 + t) S1.mem == some (tv, t)) = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htv : ∀ r, tv.eval (c.env st0.data [] [] r) = BitVec.ofNat 64 ft) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat) :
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
  obtain ⟨hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, htag⟩ := h1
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
  have hrdi : reg st1.data .rdi = c.slot 144 := (hm1.regs .rdi _ hrdi1).trans (hslot 144)
  have hrcx : reg st1.data .rcx = c.slot 464 := (hm1.regs .rcx _ hrcx1).trans (hslot 464)
  have hrsi : reg st1.data .rsi = c.ph.program := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1]
    show env.load 0 48 8 = _
    rw [load_of_wordAt (o := 48) hb0' (by rw [slot_eq c 40]; exact hprog)]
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
  -- The fault's tag `ft`, which the walk wrote to slot `464` and `ExecError::new` copied.
  have htag1 : WordAt st1.data.dmem (c.slot 464) 4 ft := by
    refine wordAt_of_digits (by omega) fun t ht ↦ ?_
    have e : c.slot 464 + BitVec.ofNat 64 t = c.R - 8#64 + BitVec.ofNat 64 (472 + t) := by
      rw [c.slot_add 464 t]
    have hf : findWrite 0 (472 + t) S1.mem = some (tv, t) := by
      have := List.all_eq_true.mp htag t (List.mem_range.mpr ht)
      simpa using this
    rw [e, hm1.mem 0 _ _ hb0 (472 + t) (by have : frameBytes = 2696 := rfl; omega)]
    unfold memByte
    have htv' : tv.eval env = BitVec.ofNat 64 ft := htv _
    rw [hf]
    simp only [htv', Sym.byteOf, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ft < 2 ^ 64 by omega), Nat.pow_mul]
  have htag2 : WordAt st2.data.dmem (c.slot 144 + 24#64) 4 ft := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
    have hw := wordAt_copy (d := st1.data.dmem) (d' := st2.data.dmem) (a := c.slot 464)
      (a' := c.slot 144 + 24#64) (o := 0) (n := 4) (v := ft) (fun i hi ↦ by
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
  obtain ⟨hcopy, hww3, hrsp3⟩ := h3
  refine walk_then hpl hw3 hwf2 ⟨trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ (.inl ⟨hpc3, ?_⟩), trivial⟩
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
  obtain ⟨hon3, kl3, hlift, herr⟩ := hon2.err_exit hm3 hrsp3 hww3 hnew htag2 hft5 hres
  exact ⟨kl1.trans (kl2.trans kl3), s2, eb, hon3, hlift hstep2, herr, hfresh, rfl, rfl⟩

/-- **A fault, `ExecError::new` returning to 7571, then the error exit** (`wRet`): `fault_exitAt`. -/
theorem fault_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {tv : Sym}
    {ft : Nat}
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel 7571⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some (.load 0 48 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (472 + t) S1.mem == some (tv, t)) = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htv : ∀ r, tv.eval (c.env st0.data [] [] r) = BitVec.ofNat 64 ft) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (FaultPost c k s L st0.data) st0 :=
  fault_exitAt hpl hS hbaby hw1 wRet ret_leaf h1 hon0 hpc htv hft hft5 hprog

/-- **The run past `MAX_CELLS`** (7096): `OutOfMemory`, then the error exit. -/
theorem oom_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hon0 : On c s L st0.data)
    (hpc : st0.pc = Host.addrOf (k + 7096))
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (FaultPost c k s L st0.data) st0 :=
  fault_exit hpl hS hbaby wOom oom_leaf hon0 hpc (fun _ ↦ rfl) (by decide) (by decide) hprog

/-- **`heap_base`'s error** (7551): its fault's tag `ft` in EAX, then the error exit. -/
theorem heapErr_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hon0 : On c s L st0.data)
    (hpc : st0.pc = Host.addrOf (k + 7551)) {ft : Nat}
    (hrax : (reg st0.data .rax).toNat % 2 ^ 32 = ft) (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (FaultPost c k s L st0.data) st0 := by
  refine fault_exit hpl hS hbaby wHeapErr heapErr_leaf hon0 hpc (fun r ↦ ?_)
    (by rw [← hrax]; exact Nat.mod_lt _ (by decide)) hft5 hprog
  show UnOp.apply .trunc .W32 (st0.data.regs.get64 .rax) = _
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : ft < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (a := _ % 2 ^ 32) (by omega), Nat.mod_eq_of_lt this]
  exact hrax


#guard_axioms fault_exitAt
#guard_axioms fault_exit

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase
