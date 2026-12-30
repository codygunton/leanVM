module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `ExecError::new`, then the error exit

The prefix fails four ways: `a1` or `a3` past `MAX_CELLS` (`OutOfMemory`, tag `6`, at 3400 and
4849) and the pointer or the product with no logarithm (`WildPointer`, tag `1` and `p`'s limbs, at
7346 and 7844). Each spills the fault to `464(%rsp)` and calls `ExecError::new(144(%rsp), program,
pc, &fault)`; back from it a walk copies the error's 104 bytes to the walk's result and jumps to
the error exit (7658), the `OutOfMemory` ones unless the result is `Ok`'s niche `-1`, which the
error's capacity below `2^63` rules out.

- `ErrCallLeaf`: the call leaf's facts, which each walk's module checks.
- `errRetLeaf`: a return walk's leaf: at 7658 with the copy, or on the niche's branch.
- `err_exit`: from the loop at `s` (`On`) at the call leaf, the error exit with the error at the
  result, the locals kept; or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec NewErrAt errBytes faultBytes
  execErrorNewLabel)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

@[expose] public section

/-- The `Ok` niche's test after `ExecError::new`: slot `144`'s first word is not `-1`. -/
def nicheC : SBool := .not (.cmp .eq .W64 (.load 0 152 8) (.lit 18446744073709551615))

/-- **The call leaf of `ExecError::new`**: RSP `R - 8`, RDI slot `144`, RCX slot `464`, RSI the
program from slot `q`; writes in `lim`, spills (`frameFree`); the fault's tag `t` at slot `464`; the pc in EDX. -/
structure ErrCallLeaf (S : SState) (q t : Nat) (lim : List (Nat × Nat × Nat)) : Prop where
  rsp : S.reg .rsp = some (.ptr 0 0)
  rdi : S.reg .rdi = some (.ptr 0 152)
  rcx : S.reg .rcx = some (.ptr 0 472)
  rsi : S.reg .rsi = some (.load 0 (q + 8) 8)
  within : writesWithin S lim = true
  free : frameFree false [] lim = true
  tag : ∀ i < 4, findWrite 0 (472 + i) S.mem = some (.lit t, i)
  dx : dxOk S = true

/-- **A return walk's leaf**: at the error exit, slot `144`'s 104 bytes copied to the result (its
only writes), RSP `R`; or at a cut on the niche's branch. -/
def errRetLeaf (lf : Leaf) : Bool :=
  (decide (lf.stop = .at 7658) && copiesAt lf.S.mem 1 0 104 152 &&
    writesWithin lf.S [(1, 0, 104)] && decide (lf.S.reg .rsp = some (.ptr 0 8))) ||
  ((match lf.stop with | .at _ => true | _ => false) && decide ((nicheC, false) ∈ lf.conds))

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

omit [Host] in
/-- Region `0`'s byte `o + 8` is the slot `o`'s. -/
theorem slot_eq (c : Ctx) (o : Nat) : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by
  simpa using (c.slot_add o 0).symm

omit [Host] in
/-- A local's byte is a frame byte. -/
theorem local_inFrame (hnw : NoWrap (c.R - 8#64) frameBytes) {hl : Bool} {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) :
    InRange (c.R - 8#64) frameBytes p := by
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have hle := localRanges_le hl r hr
  have hnw' := hnw
  unfold NoWrap at hnw'
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
  omega

omit [Host] in
/-- A slot's `n` bytes are a range of region `0` in `limW`. -/
theorem limW_of_slot {env : Env} (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes))
    (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    {p : BitVec 64} (hp : InRange (c.slot o) n p) : limW env [(0, o + 8, o + 8 + n)] p := by
  obtain ⟨h1, h2⟩ := slot_range hnw hle hn hp
  exact ⟨(0, o + 8, o + 8 + n), List.mem_singleton_self _, c.R - 8#64, frameBytes, hb0, h1, by
    simp only; omega⟩

/-- **A frame slot 16-aligned**: slot `o` (`o % 16 = 0`) of the loop's frame, RSP `R` 16-aligned,
as a walk's alignment fact on region `0`'s offset `o + 8`. -/
theorem On.slot_align {m : MachineData} (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {o : Nat} (ho : o % 16 = 0) (hle : o + 16 ≤ frameBytes) :
    ((alignFactAt 0 (o + 8) 16).1.eval (c.env m ex ro ret)).toNat < (alignFactAt 0 (o + 8) 16).2 := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have ht := slot_toNat h.frame_noWrap (c := c) (o := o) (by omega)
  have hR := h.align
  obtain ⟨hS, -⟩ := h.stackN
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  show (BinOp.apply .and .W64 ((Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (c.env m ex ro ret))
    (BitVec.ofNat 64 15)).toNat < 1
  rw [eval_ptr hb0 (o + 8), slot_eq c o]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, ht, hR8]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The return walks' entry states: none, or the error's slot `144` 16-aligned (`vmovaps`). -/
def errRetS (al : Bool) : SState :=
  if al then handlerS [] [] [] [] [] [] [alignFactAt 0 152 16] else sNone

/-- **`ExecError::new`, then the error exit**: from the loop at `s` (`On`) at `st0`, a call leaf
`st1` of `ExecError::new` (`ErrCallLeaf`, the program from slot `q`, the fault's tag `t` not `5`,
its bytes `byteOf t`), back at `i1` a walk from `errRetS al` whose leaves are ``errRetLeaf`s. The machine
reaches the error exit with the locals kept and the loop in a state of the call's runtime, the
error at the result, its blocks new; or a stop.

Not an instance of `WalkMem.fault_exitG`: this starts at the call leaf (the walk to it is the
caller's, `hm1`), its spills may write the hint loop's locals (`frameFree false`, so it keeps only
`KeepsLocals c false`), and states the loop's other fields kept (`s'.mem = s.mem`, …), which
`FaultPost` drops. -/
theorem err_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {q t : Nat} {lim : List (Nat × Nat × Nat)} {S1 : SState}
    (hL : ErrCallLeaf S1 q t lim) (ht5 : t ≠ 5)
    (htb : ∀ i < 4, Sym.byteOf (BitVec.ofNat 64 t) i = UInt8.ofNat (t / 256 ^ i)) (ht : t < 2 ^ 32)
    {i1 : Nat} {cuts : List Nat} {lv : List Leaf} {al : Bool} (hw2 : run ExecuteMem.code jt cuts i1 (errRetS al) = some lv)
    (hlv : ((run ExecuteMem.code jt cuts i1 (errRetS al)).getD []).all errRetLeaf = true)
    {st0 st1 : MachineState} (hon0 : On c s L st0.data)
    (hm1 : Match (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) S1 st1.data)
    (hpc1 : Stop.Ok (c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec) k st1
      (.call execErrorNewLabel i1))
    (hprog : WordAt st0.data.dmem (c.slot q) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7658) ∧
      KeepsLocals c false st0.data st.data ∧ ∃ (s' : LS) (eb : List Region), On c s' L st.data ∧
        Step c s s' eb st0.data st.data ∧ ErrFor c st.data.dmem eb t ∧
        (∀ b ∈ eb, b ∉ s'.blocks) ∧ s'.mem = s.mem ∧ s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧
        s'.rh = s.rh ∧ s'.hk = s.hk) ∨ FailStop c.Wide st) st1 := by
  have hnw := hon0.frame_noWrap
  set env := c.env st0.data [] [] (Host.addrOf (k + i1)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb0' : env.base 0 = c.R - 8#64 := Env.base_eq hb0
  have hwf : env.WFRo := hon0.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  -- At `ExecError::new`'s call.
  have hk1 : Kept st0.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st0.data.dmem st1.data.dmem (limW env lim) :=
    hm1.sameOutside_within hwf hL.within
  have hok1 := hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec) hL.free
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hL.rsp]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans hon0.df
  have hrdi : reg st1.data .rdi = c.slot 144 := (hm1.regs .rdi _ hL.rdi).trans (hslot 144)
  have hrcx : reg st1.data .rcx = c.slot 464 := (hm1.regs .rcx _ hL.rcx).trans (hslot 464)
  have hrsi : reg st1.data .rsi = c.ph.program := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hL.rsi]
    show env.load 0 (q + 8) 8 = _
    rw [E1.load_of_wordAt (off := q + 8) (by rw [hb0', slot_eq c q]; exact hprog)]
    simp
  have P := hon0.errNewPre hrsp hdf1 hk1 hs1 (fun p hp ↦ ⟨(hok1 p hp).1.1, (hok1 p hp).1.2.1⟩)
    (oo := 144) (of := 464) hrdi (by decide) hrcx (by decide) (by decide) hrsi
  refine ((hS.part s.σ).at _).leaf (env := env) hpc1 P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h ↦ .done _ (.inr (h.imp (hon0.wide hk1 hs1 (fun p hp ↦ (hok1 p hp).1.2.1) hrsi)))
  -- Back from `ExecError::new`: the loop's state with the runtime's new state.
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (reg st1.data .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    intro p hp
    rw [hrdi] at hp
    have hl := limW_of_slot (env := env) hb0 hnw (o := 144) (n := errBytes) (by decide) (by decide) hp
    have hok := (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
      (lim := [(0, 152, 256)]) (hl := false) (by decide) p hl).1
    have hf : InRange (c.R - 8#64) frameBytes p := by
      obtain ⟨h1, h2⟩ := slot_range hnw (o := 144) (n := errBytes) (by decide) (by decide) hp
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
      have : frameBytes = 2696 := rfl
      have : errBytes = 104 := rfl
      omega
    exact ⟨hf, hok.2⟩
  obtain ⟨σ', tb', eb, hon2, hstep2, hnew, hfresh, hkeep2⟩ :=
    hon0.of_errNew hrsp hdf1 hk1 hs1 (fun p hp ↦ (hok1 p hp).1) hout hpost hrsp2' hbaby
  set s2 : LS := { s with σ := σ', tb := tb' } with hs2
  -- The locals, so far.
  have kl1 : KeepsLocals c false st0.data st1.data := fun p hp ↦ hs1 p fun hw ↦ (hok1 p hw).2 hp
  have kl2 : KeepsLocals c false st1.data st2.data := fun p hp ↦
    hkeep2 p (local_inFrame hnw hp) fun hin ↦ by
      rw [hrdi] at hin
      have hl := limW_of_slot (env := env) hb0 hnw (o := 144) (n := errBytes) (by decide)
        (by decide) hin
      exact (hon0.spills_ok (ex := []) (ret := (Host.addrOf (k + i1)).toBitVec)
        (lim := [(0, 152, 256)]) (hl := false) (by decide) p hl).2 hp
  -- The fault's tag `t`, which the walk wrote to slot `464` and `ExecError::new` copied.
  have htag1 : WordAt st1.data.dmem (c.slot 464) 4 t := by
    refine wordAt_of_digits (by omega) fun j hj ↦ ?_
    have e : c.slot 464 + BitVec.ofNat 64 j = c.R - 8#64 + BitVec.ofNat 64 (472 + j) := by
      rw [c.slot_add 464 j]
    rw [e, hm1.mem 0 _ _ hb0 (472 + j) (by have : frameBytes = 2696 := rfl; omega)]
    unfold memByte
    rw [hL.tag j hj]
    show some (Sym.byteOf (BitVec.ofNat 64 t) j) = _
    rw [htb j hj]
  have htag2 : WordAt st2.data.dmem (c.slot 144 + 24#64) 4 t := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
    have hw := wordAt_copy (d := st1.data.dmem) (d' := st2.data.dmem) (a := c.slot 464)
      (a' := c.slot 144 + 24#64) (o := 0) (n := 4) (v := t) (fun i hi ↦ by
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
  have hm2 : Match env2 (errRetS al) st2.data := by
    cases al
    · exact hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    · exact hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
        (fun q hq ↦ by
          rw [List.mem_singleton.mp hq]
          exact On.slot_align hon2 (o := 144) (by decide) (by decide))
        (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  rw [hw2] at hlv
  obtain ⟨cap, ptr, hcap, hcap63, -⟩ := id hnew
  have hload : env2.load 0 152 8 = BitVec.ofNat 64 cap :=
    E1.load_of_wordAt (off := 152) (by rw [Env.base_eq hb0₂, slot_eq c 144, ← hrdi]; exact hcap)
  refine walk_cases hpl hw2 hwf2 (fun lf hlf ↦ ?_) hpc2 hm2 fun lf hlf st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_
  · have h := List.all_eq_true.mp hlv lf hlf
    unfold errRetLeaf at h
    cases hst : lf.stop <;> simp_all [Stop.RetOk]
  have h := List.all_eq_true.mp hlv lf hlf
  simp only [errRetLeaf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hstop7, hcopy⟩, hww3⟩, hrsp3⟩ | ⟨-, hn⟩
  swap
  · -- The niche: `ExecError::new`'s `Ok`, which its error's capacity below `2^63` rules out.
    exfalso
    have hc : nicheC.eval env2 = false := mem_of_allOf hc3 hn
    have hc' : (BitVec.ofNat 64 cap == BitVec.ofNat 64 18446744073709551615) = true := by
      have := hc
      simp only [nicheC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false'] at this
      rwa [show env2.load 0 152 8 = _ from hload] at this
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc')
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  -- 7658: the result written, the locals kept, the loop's state the call's.
  rw [hstop7] at hpc3
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (limW env2 [(1, 0, 104)]) :=
    hm3.sameOutside_within hwf2 hww3
  have hmemR : (c.res, walkResBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwR : NoWrap c.res walkResBytes := hon2.fixed_noWrap hmemR
  have hres : ∀ p, limW env2 [(1, 0, 104)] p → InRange c.res walkResBytes p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton.mp hq] at hb h1 h2
    have hb' : (c.res, walkResBytes) = (b, sz) := Option.some.inj (hb1₂.symm.trans hb)
    have hbr : b = c.res := (congrArg Prod.fst hb').symm
    rw [hbr] at h1 h2
    have hnwR' := hnwR
    unfold NoWrap at hnwR'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwR']
    have : walkResBytes = 104 := rfl
    simp only at h1 h2
    omega
  have hapRF : Apart (c.R - 8#64) frameBytes c.res walkResBytes :=
    hon2.fixed_apart (i := 0) (j := 1) (a := c.frameReg) (b := (c.res, walkResBytes)) (by decide)
      rfl rfl
  have kl3 : KeepsLocals c false st2.data st3.data := fun p hp ↦ hs3 p fun hw ↦
    not_inRange_of_apart hapRF hnw hnwR (local_inFrame hnw hp) (hres p hw)
  have hrsp3' : rspOf st3.data = c.R := by
    show st3.data.regs.get64 .rsp = _
    rw [hm3.regs .rsp _ hrsp3]
    exact (eval_ptr hb0₂ 8).trans (BitVec.sub_add_cancel _ _)
  have hdf3 : st3.data.df = false := hm3.df.trans hon2.df
  have hmap : ∀ i < 104,
      (env2.mem0.get? (env2.base 0 + BitVec.ofNat 64 (152 + i))).isSome := fun i hi ↦ by
    rw [Env.base_eq hb0₂]
    exact (hon2.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by have : frameBytes = 2696 := rfl; omega))).1
  refine .done _ (.inl ⟨hpc3, KeepsLocals.trans kl1 (KeepsLocals.trans kl2 kl3), s2, eb,
    hon2.of_res hrsp3' hdf3 hk3 (hs3.mono hres),
    hstep2.then_fixed hon2 hk3 hs3 (fun p hp ↦ ⟨_, hmemR, hres p hp⟩),
    ErrFor.of_copy hnew (by rw [hrdi]; exact htag2) ht5 (hon0.pcIs_dx hm1 hL.dx) fun i hi ↦ ?_, hfresh,
    rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hcp := Match.copy_bytes hm3 hcopy hb1₂ (by decide) hmap i hi
  rw [Nat.zero_add] at hcp
  rw [hcp, hrdi, c.slot_add 144 i, Env.base_eq hb0₂]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
