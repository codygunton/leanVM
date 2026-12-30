module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Stage
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkEnt
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Entry
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the entry

From `OpPre` of `Deref { o1, o2, o3, mode }` at the entry (3387), `pEnt` computes `a1 = fp + o1`
(R9 `o1`, `fp` at `48(%rsp)`), spills `o3` (R8) and the mode's byte (R10B), and checks `a1`:

- `a1 ≥ MAX_CELLS`: `ExecError::new` for `OutOfMemory`, the error exit (`E3.OpErr`);
- `used ≤ a1`: `Mem::grow(ma, a1)` (6710), back at 6715, on to the read (3410);
- else the read (3410).

At 3410, `AtRead`: `PSt` with the `Mem` `ensure a1`, `a1` covered, R15 and R14 `a1`, RBX (`o2`'s and
`o3`'s word) and R13 as at the entry.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Op maxCells)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load reg_of_word)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (aSym aSym_eval oom_eval grow_eval aTrunc_eval spill_word)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 o2 o3 : Nat}
  {mode : DerefMode}

/-- **At the read** (3410): `PSt`, `a1` in range and covered, the `Mem` `ensure a1`, R15 and R14
`a1`, RBX and R13 the entry's. -/
structure AtRead (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (o1 o3 : Nat) (mode : DerefMode)
    (s : LS) (m : MachineData) : Prop where
  pst : PSt c s0 L m0 o3 mode s m
  lt : a1Of s0 o1 < maxCells
  used : a1Of s0 o1 < s.mem.used
  mem : s.mem = s0.mem.ensure (a1Of s0 o1)
  r15 : reg m .r15 = BitVec.ofNat 64 (a1Of s0 o1)
  r14 : reg m .r14 = BitVec.ofNat 64 (a1Of s0 o1)
  rbx : reg m .rbx = reg m0 .rbx
  r13 : reg m .r13 = reg m0 .r13

/-! ## Words and spills -/

omit [Host] in
/-- An 8-byte word is its two 4-byte halves. -/
theorem word_halves {d : DataMem} {a : BitVec 64} {v x y : Nat} (h : WordAt d a 8 v)
    (hx : WordAt d a 4 x) (hy : WordAt d (a + 4#64) 4 y) : v = x + 2 ^ 32 * y := by
  rw [← h.2, ← hx.2, ← hy.2, show (8 : Nat) = 4 + 4 from rfl, Pool.GPowers.wordOf_add]
  rfl

omit [Host] in
/-- **A leaf's one-byte spill**: where the leaf's newest write to region `0`'s byte `o + 8` is
`v`'s low byte, a value below `256`, slot `o` holds it. -/
theorem spill_byte {m m' : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    [Kraken.Labels] {S : SState} (hm : Match (c.env m ex ro ret) S m') {o : Nat}
    (hle : o + 8 + 1 ≤ frameBytes) {v : Sym} (hw : findWrite 0 (o + 8) S.mem = some (v, 0))
    (hv : (v.eval (c.env m ex ro ret)).toNat < 256) :
    WordAt m'.dmem (c.slot o) 1 (v.eval (c.env m ex ro ret)).toNat := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hB := hm.bytesAt_write hb0 hle (n := 1) (fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    simpa using hw)
  refine wordAt_of_digits (by simpa using hv) fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  have := hB 0 (by simp)
  rw [slot_eq c o] at this
  simpa [Sym.byteOf] using this

omit [Host] in
/-- `Mem::ensure` of a covered cell. -/
theorem ensure_of_lt {x : ProverAsm.Model.Execute.Mem GPow} {a : Nat} (h : a < x.used) :
    x.ensure a = x := by
  unfold ProverAsm.Model.Execute.Mem.ensure
  split
  · omega
  · rfl

omit [Host] in
/-- The low byte of a register below `256`. -/
theorem trunc8_eval [Kraken.Labels] {env : Env} {r : Reg64} (h : (env.regs r).toNat < 256) :
    (Sym.un .trunc .W8 (.reg r)).eval env = env.regs r := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W8 (env.regs r)).toNat = _
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

/-! ## The entry -/

/-- **The handler's entry**: from `OpPre` of `Deref { o1, o2, o3, mode }` at 3387, the error exit
for `a1 ≥ MAX_CELLS`, or `AtRead` at 3410; or a stop. -/
theorem prefix_entry (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hg : MemGrowSpec c.rt c.S) (hbaby : BabyBlocksPos)
    (h : OpPre c s0 L (.deref o1 o2 o3 mode) m0) {R : MachineState → Prop}
    (hstop : ∀ st, FailStop (OpFails c s0 (.deref o1 o2 o3 mode) ∧ c.Wide) st → Eventually (step1 Host.exe) R st)
    (herr : ∀ st, E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st → Eventually (step1 Host.exe) R st)
    (hread : ∀ st : MachineState, st.pc = Host.addrOf (k + 3410) → ∀ s,
      AtRead c s0 L m0 o1 o3 mode s st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 3387)⟩ := by
  -- The op's fields and the dispatch's registers.
  have hf : derefFields m0.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s0.r.pc)) o1 o2 o3 mode :=
    h.fields
  obtain ⟨-, -, -, -, -, h10, h9, hbx, h8, -, -⟩ := h.regs
  have hr9 : reg m0 .r9 = BitVec.ofNat 64 o1 := reg_of_word h9 hf.2.1
  have ho1 : o1 < 2 ^ 32 := E1.wordAt_lt hf.2.1
  have hfp : s0.r.fp < 2 ^ 32 := E1.wordAt_lt h.on.held.fp
  have ho2 : o2 < 2 ^ 32 := E1.wordAt_lt hf.2.2.1
  have hrbx : (reg m0 .rbx).toNat = o2 + 2 ^ 32 * o3 := word_halves hbx hf.2.2.1 (by
    rw [BitVec.add_assoc]; exact hf.2.2.2)
  have hr8 : (reg m0 .r8).toNat = o3 := by
    rw [h8, BitVec.toNat_ushiftRight, hrbx, Nat.shiftRight_eq_div_pow]
    omega
  have hr10 : (reg m0 .r10).toNat = derefModeByte mode := wordAt_unique h10 hf.1
  have hmode256 : derefModeByte mode < 256 := by cases mode <;> decide
  -- The walk's environment.
  set env := c.env m0 [] [] (Host.addrOf (k + 3401)).toBitVec with henv
  have hwf : env.WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone m0 :=
    h.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have h9e : env.regs .r9 = BitVec.ofNat 64 o1 := hr9
  have h0e : env.load 0 56 8 = BitVec.ofNat 64 s0.r.fp := slot_load (o := 48) h.iter.2.2.2.2.1
  obtain ⟨hS0, hL⟩ := ent_leaves
  obtain ⟨hww, hff, ⟨hsp8, hsp10⟩, hrsp, h14, h15, hrbx1, hr131⟩ := hS0 _ (List.mem_singleton_self _)
  -- Past the check: `PSt` at the entry's state, the registers.
  have past : ∀ st' : MachineState, Match env pEnt.S0 st'.data → a1Of s0 o1 < maxCells →
      PSt c s0 L m0 o3 mode s0 st'.data ∧ reg st'.data .r15 = BitVec.ofNat 64 (a1Of s0 o1) ∧
        reg st'.data .r14 = BitVec.ofNat 64 (a1Of s0 o1) ∧ reg st'.data .rbx = reg m0 .rbx ∧
        reg st'.data .r13 = reg m0 .r13 := by
    intro st' hm' hlt
    have h32 : a1Of s0 o1 < 2 ^ 32 := by unfold a1Of maxCells at *; omega
    obtain ⟨hon', hkeep, hstep⟩ := h.on.leaf hwf hm' hrsp hww hff
    refine ⟨⟨h.on, h.iter, hon', hstep, hkeep,
      h.on.slot_kept hwf hm' hww (by simp) (o := 1264) (n := 8) (by decide) (by decide)
        (by decide) h.count, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have := spill_word hm' (o := 112) (by decide) hsp8
      rwa [show (Sym.reg .r8).eval env = reg m0 .r8 from rfl, hr8] at this
    · have hv : (Sym.un .trunc .W8 (.reg .r10)).eval env = reg m0 .r10 :=
        trunc8_eval (show (reg m0 .r10).toNat < 256 by omega)
      have := spill_byte hm' (o := 448) (by decide) hsp10 (by rw [hv]; omega)
      rwa [hv, hr10] at this
    · exact (hm'.regs .r15 _ h15).trans (aTrunc_eval h9e h0e hfp ho1 h32)
    · exact (hm'.regs .r14 _ h14).trans (aSym_eval h9e h0e hfp ho1)
    · exact hm'.regs .rbx _ hrbx1
    · exact hm'.regs .r13 _ hr131
  -- `used`, as the walk loads it.
  have hused : env.load 2 736 8 = BitVec.ofNat 64 s0.mem.used :=
    E3.mem_load (o := 736) h.on.held.mem.mem.used
  have hu64 : s0.mem.used < 2 ^ 64 := by
    have := E1.wordAt_lt h.on.held.mem.mem.used; simpa using this
  refine walk_then hpl pEnt hwf ⟨trivial, trivial, rfl, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      trivial⟩
  · -- `used ≤ a1`: `Mem::grow`.
    have hlt : a1Of s0 o1 < maxCells := by
      have := (oom_eval h9e h0e hfp ho1).symm.trans (congrArg (! ·) hc.2.1)
      simpa using this
    have h32 : a1Of s0 o1 < 2 ^ 32 := by unfold a1Of maxCells at *; omega
    have hle : s0.mem.used ≤ a1Of s0 o1 := by
      have := (grow_eval hused (aTrunc_eval h9e h0e hfp ho1 h32) hu64 (by omega)).symm.trans hc.1
      simpa using this
    obtain ⟨P1, h15', h14', hbx', h13'⟩ := past st1 hm1 hlt
    obtain ⟨gw, -, grsp, grdi, grsi, gregs, rmem, rrsp, rregs⟩ := grow_leaves
    set env1 := c.env st1.data [] [] (Host.addrOf (k + 6715)).toBitVec with henv1
    have hwf1 : env1.WFRo := P1.on.env_wf (by simp) (by simp) (by simp)
    have hm1' : Match env1 sNone st1.data :=
      P1.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl pGrow hwf1 ⟨rfl, trivial⟩ hpc1 hm1' ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    have hb2 : env1.regions[2]? = some (c.ma, memBytes) := rfl
    have hrdi : reg st2.data .rdi = c.ma := by
      show st2.data.regs.get64 .rdi = _
      rw [hm2.regs .rdi _ grdi]
      have := eval_ptr hb2 0
      simpa using this
    have hrsiN : (reg st2.data .rsi).toNat = a1Of s0 o1 := by
      rw [show reg st2.data .rsi = _ from (hm2.regs .rsi _ grsi).trans h15',
        E1.toNat_ofNat_lt (by omega)]
    have hr2 : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st2.data r = reg st1.data r :=
      fun r hr ↦ hm2.regs r _ (gregs r hr)
    refine P1.memCall hwf1 hm2 grsp gw hpc2 ((hg s0.σ s0.hm s0.mem s0.tb).at _)
      (fun hP ↦ ⟨by rw [hrdi]; exact hP, by rw [hrsiN]; exact h32, by rw [hrsiN]; exact hle⟩)
      (x' := s0.mem.grow (a1Of s0 o1)) (fun m' hQ ↦ by rw [hrdi, hrsiN] at hQ; exact hQ) hbaby
      (fun _ h ↦ hstop _ (.inl h)) fun st3 hpc3 σ' hm' tb' P3 _ hsv _ ↦ ?_
    have hr3 : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st3.data r = reg st1.data r :=
      fun r hr ↦ (hsv.1 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans
        (hr2 r hr)
    -- Back at 6715: on to the read.
    set env3 := c.env st3.data [] [] 0 with henv3
    have hwf3 : env3.WFRo := P3.on.env_wf (by simp) (by simp) (by simp)
    have hm3 : Match env3 sNone st3.data :=
      P3.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl pGrowRet hwf3 ⟨trivial, trivial⟩ hpc3 hm3
      ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
    have hr4 : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st4.data r = reg st1.data r :=
      fun r hr ↦ (hm4.regs r _ (rregs r hr)).trans (hr3 r hr)
    have hens : s0.mem.ensure (a1Of s0 o1) = s0.mem.grow (a1Of s0 o1) := by
      unfold ProverAsm.Model.Execute.Mem.ensure; simp only [hle, ↓reduceIte]
    refine hread st4 hpc4 _ ⟨P3.noWrite hwf3 hm4 rrsp rmem, hlt, ?_, hens.symm, ?_, ?_, ?_, ?_⟩
    · show a1Of s0 o1 < (s0.mem.grow (a1Of s0 o1)).used
      simp [ProverAsm.Model.Execute.Mem.grow, ProverAsm.Model.Execute.Mem.reserve]
    · rw [hr4 .r15 (by simp)]; exact h15'
    · rw [hr4 .r14 (by simp)]; exact h14'
    · rw [hr4 .rbx (by simp)]; exact hbx'
    · rw [hr4 .r13 (by simp)]; exact h13'
  · -- `a1 < used`: the read.
    have hlt : a1Of s0 o1 < maxCells := by
      have := (oom_eval h9e h0e hfp ho1).symm.trans (congrArg (! ·) hc.2.1)
      simpa using this
    have h32 : a1Of s0 o1 < 2 ^ 32 := by unfold a1Of maxCells at *; omega
    have hgt : a1Of s0 o1 < s0.mem.used := by
      have := (grow_eval hused (aTrunc_eval h9e h0e hfp ho1 h32) hu64 (by omega)).symm.trans hc.1
      simpa using this
    obtain ⟨P1, h15', h14', hbx', h13'⟩ := past st1 hm1 hlt
    exact hread st1 hpc1 s0 ⟨P1, hlt, hgt, (ensure_of_lt hgt).symm, h15', h14', hbx', h13'⟩
  · -- `a1 ≥ MAX_CELLS`: `ExecError::new`, the error exit.
    have hge : maxCells ≤ a1Of s0 o1 := by
      have := (oom_eval h9e h0e hfp ho1).symm.trans (congrArg (! ·) hc.1)
      simpa using this
    have hrun := runOp_deref_oom c.plan s0.ks s0.mem s0.r o1 o2 o3 mode hge
    refine (err_exit hpl hS hbaby hL (by decide) (by decide) (by decide) (al := false) pOomRet
      oomRet_leaves (st0 := ⟨m0, Host.addrOf (k + 3387)⟩) h.on hm1 hpc1
      h.iter.2.2.2.2.2.1).bind ?_
    rintro st (⟨hpc3, kl, s', eb, hon, hstep, herrAt, hfresh, -⟩ | hst)
    · exact herr st ⟨fun p hp ↦ kl p (.inl hp), hpc3, s', eb, .outOfMemory, hon, hstep, herrAt,
        hfresh, hrun⟩
    · exact hstop st (hst.with ⟨_, hrun⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
