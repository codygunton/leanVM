module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.Run
public import ProverX64V3Clmul.Execute.WalkMem.Kit
public import ProverAsm.Runtime.X64.Reserve

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the entry

From the handler's entry (`.LBB484_584`, 3490) in `OpPre` for `Op::Set { o, k }`, the walk `wEnt`
computes `a = fp + o` (R9 the op's `o`, `fp` at `48(%rsp)`) and checks it against `MAX_CELLS`:

- `a ≥ MAX_CELLS`: directive 3653, memory as at the entry (`set_entry`'s `hoom`);
- else `k`'s lanes (RBX, RBP, R14) spilled to `1024(%rsp)`, `1032`, `1040`, R15 `a`, and either
  `a ≥ used` (directive 6716, `Mem::grow`) or `a < used` (3673, the lookup): `EntSt`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Op maxCells)
open LeanVM.Parameters (E)

@[expose] public section

/-! ## The entry's arithmetic -/

section
variable [Kraken.Labels] {env : Env} {fp o : Nat}

/-- **`a = fp + o`**, both below `2^32`. -/
theorem aSym_eval (h9 : env.regs .r9 = BitVec.ofNat 64 o)
    (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp) (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) :
    aSym.eval env = BitVec.ofNat 64 (fp + o) := by
  apply BitVec.eq_of_toNat_eq
  simp only [aSym, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add, h9, h0]
  rw [E1.toNat_ofNat_lt (by omega), E1.toNat_ofNat_lt (by omega), E1.toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The check `a ≥ MAX_CELLS`.** -/
theorem oom_eval (h9 : env.regs .r9 = BitVec.ofNat 64 o)
    (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp) (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) :
    (SBool.not (.cmp .ult .W64 aSym (.lit 268435456))).eval env = !decide (fp + o < maxCells) := by
  show (!CmpOp.apply .ult .W64 (aSym.eval env) (BitVec.ofNat 64 268435456)) = _
  rw [aSym_eval h9 h0 hfp ho]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt (show fp + o < 2 ^ 64 by omega), E1.toNat_ofNat_lt (show 268435456 < 2 ^ 64 by decide)]
  rfl

/-- `a`'s low 32 bits: `a`, below `2^32`. -/
theorem aTrunc_eval (h9 : env.regs .r9 = BitVec.ofNat 64 o)
    (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp) (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32)
    (ha : fp + o < 2 ^ 32) : (Sym.un .trunc .W32 aSym).eval env = BitVec.ofNat 64 (fp + o) := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (aSym.eval env)).toNat = _
  rw [aSym_eval h9 h0 hfp ho]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  rw [E1.toNat_ofNat_lt (by omega)]
  omega

/-- **The check `used ≤ a`** (`cmp %r15, 736(%rax)`; `jbe`), `used` the `Mem`'s word at `736`. -/
theorem grow_eval {t : Sym} {a u : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 u)
    (ht : t.eval env = BitVec.ofNat 64 a) (hu64 : u < 2 ^ 64) (ha64 : a < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 (.load 2 736 8) t) (.cmp .eq .W64 (.load 2 736 8) t)).eval env =
      decide (u ≤ a) := by
  have e1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 a) = decide (u < a) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hu64, Nat.mod_eq_of_lt ha64]
  have e2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 a) = decide (u = a) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [E1.toNat_ofNat_lt hu64, E1.toNat_ofNat_lt ha64] at this
    · rintro rfl; rfl
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) (t.eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) (t.eval env)) = _
  rw [hu, ht, e1, e2, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  omega

end

/-! ## A spilled word -/

section
variable [Host] {c : Ctx}

/-- **A leaf's spill**: where the leaf's newest writes to region `0`'s `[o + 8, o + 16)` are `v`'s
bytes, slot `o` holds `v`'s value. -/
theorem spill_word {m m' : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {S : SState} (hm : Match (c.env m ex ro ret) S m') {o : Nat} (hle : o + 8 + 8 ≤ frameBytes)
    {v : Sym} (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (v, i)) :
    WordAt m'.dmem (c.slot o) 8 (v.eval (c.env m ex ro ret)).toNat := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hB := hm.bytesAt_write hb0 hle hw
  have ha : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  rw [ha]
  exact ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
    have := hB i (by simpa using hi)
    simpa using this

end

/-! ## The entry -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData} {o : Nat} {kv : E}

/-- **Past the entry**, the cell `a` in range: the loop still at `s` (`On`), the locals kept and the
run a step from the entry `m0` with nothing handed; the bytecode count's slot as at the entry; R15
`a`; RBX, RBP, R14 `k`'s lanes, spilled to `1024(%rsp)`, `1032`, `1040`. -/
structure EntSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (a : Nat) (kv : E)
    (m : MachineData) : Prop where
  on : On c s L m
  keeps : KeepsLocals c false m0 m
  step : Step c s s [] m0 m
  count : WordAt m.dmem (c.slot 1264) 8 (s.r.bytecodeCount s.r.pc - 1)
  lt : a < maxCells
  r15 : reg m .r15 = BitVec.ofNat 64 a
  lanes : (reg m .rbx).toNat = kv.c0.lane.toNat ∧ (reg m .rbp).toNat = kv.c1.lane.toNat ∧
    (reg m .r14).toNat = kv.c2.lane.toNat
  spills : WordAt m.dmem (c.slot 1024) 8 kv.c0.lane.toNat ∧
    WordAt m.dmem (c.slot 1032) 8 kv.c1.lane.toNat ∧ WordAt m.dmem (c.slot 1040) 8 kv.c2.lane.toNat

/-- **The handler's entry**: from `OpPre` of `Set { o, k }`, the machine reaches directive 3653
with memory as at the entry and `a ≥ MAX_CELLS`, or `EntSt` at `Mem::grow`'s call (6716, `a ≥ used`)
or at the lookup (3673, `a < used`). -/
theorem set_entry (hpl : Placed ExecuteMem.code k) (h : OpPre c s L (.set o kv) m)
    {R : MachineState → Prop}
    (hoom : ∀ st : MachineState, st.pc = Host.addrOf (k + 3653) → On c s L st.data →
      st.data.dmem = m.dmem → maxCells ≤ s.r.fp + o → Eventually (step1 Host.exe) R st)
    (hgo : ∀ st : MachineState, (st.pc = Host.addrOf (k + 6716) ∧ s.mem.used ≤ s.r.fp + o ∨
      st.pc = Host.addrOf (k + 3673) ∧ s.r.fp + o < s.mem.used) →
      EntSt c s L m (s.r.fp + o) kv st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3490)⟩ := by
  -- The op's fields and the dispatch's registers.
  have hf : setFields m.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc)) o kv := h.fields
  obtain ⟨-, -, -, -, -, -, h9, hbx, -, hbp, h14⟩ := h.regs
  have hr9 : reg m .r9 = BitVec.ofNat 64 o := reg_of_word h9 hf.1
  have ho : o < 2 ^ 32 := E1.wordAt_lt hf.1
  have hfp : s.r.fp < 2 ^ 32 := E1.wordAt_lt h.on.held.fp
  have hlanes : (reg m .rbx).toNat = kv.c0.lane.toNat ∧ (reg m .rbp).toNat = kv.c1.lane.toNat ∧
      (reg m .r14).toNat = kv.c2.lane.toNat :=
    ⟨wordAt_unique hbx hf.2.1, wordAt_unique hbp hf.2.2.1, wordAt_unique h14 hf.2.2.2⟩
  -- The walk's environment.
  have hwf : (c.env m [] [] 0).WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env m [] [] 0) sNone m :=
    h.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have h9e : (c.env m [] [] 0).regs .r9 = BitVec.ofNat 64 o := hr9
  have h0e : (c.env m [] [] 0).load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    slot_load (o := 48) h.iter.2.2.2.2.1
  obtain ⟨hmem0, hrsp0, -, h15, hrsp1, hrax1⟩ := ent_leaves
  obtain ⟨hw1, hok1, hsbx, hsbp, hs14, hrbx1, hrbp1, hr141, hrdx1⟩ := ent_spills
  -- The leaves past the check, at 6716 and 3673.
  have past : ∀ st' : MachineState, Match (c.env m [] [] 0) wEnt.S1 st'.data →
      s.r.fp + o < maxCells → EntSt c s L m (s.r.fp + o) kv st'.data := by
    intro st' hm' hlt
    obtain ⟨hon', hkeep, hstep⟩ := h.on.leaf hwf hm' hrsp1 hw1 hok1
    have hcount := h.on.slot_kept hwf hm' hw1 (by simp) (o := 1264) (n := 8) (by decide) (by decide)
      (by decide) h.count
    have hreg : ∀ (r : Reg64), wEnt.S1.reg r = some (.reg r) → reg st'.data r = reg m r :=
      fun r hr ↦ hm'.regs r _ hr
    refine ⟨hon', hkeep, hstep, hcount, hlt, ?_, ?_, ?_⟩
    · refine (hm'.regs .r15 _ h15).trans ?_
      exact aTrunc_eval h9e h0e hfp ho (by unfold maxCells at hlt; omega)
    · rw [hreg .rbx hrbx1, hreg .rbp hrbp1, hreg .r14 hr141]
      exact hlanes
    · refine ⟨?_, ?_, ?_⟩
      · have := spill_word hm' (o := 1024) (by decide) hsbx
        rwa [show (Sym.reg .rbx).eval (c.env m [] [] 0) = reg m .rbx from rfl, hlanes.1] at this
      · have := spill_word hm' (o := 1032) (by decide) hsbp
        rwa [show (Sym.reg .rbp).eval (c.env m [] [] 0) = reg m .rbp from rfl, hlanes.2.1] at this
      · have := spill_word hm' (o := 1040) (by decide) hs14
        rwa [show (Sym.reg .r14).eval (c.env m [] [] 0) = reg m .r14 from rfl, hlanes.2.2] at this
  -- `used`, as the walk loads it, and `a`'s low 32 bits.
  have hused : (c.env m [] [] 0).load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    mem_load (o := 736) h.on.held.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by
    have := E1.wordAt_lt h.on.held.mem.mem.used; simpa using this
  refine walk_then hpl wEnt hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩
  · -- `a ≥ MAX_CELLS`: no store.
    have hc0 : (!decide (s.r.fp + o < maxCells)) = true := (oom_eval h9e h0e hfp ho).symm.trans hc.1
    have hge : maxCells ≤ s.r.fp + o := by simpa using hc0
    have hd : st'.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hmem0
    have hrsp : rspOf st'.data = rspOf m := (hm'.regs .rsp _ hrsp0).trans (hm.regs .rsp _ rfl).symm
    exact hoom st' hpc' (h.on.congr hd hrsp (hm'.df.trans hm.df.symm)) hd hge
  · -- `a ≥ used`: `Mem::grow`.
    have hlt : s.r.fp + o < maxCells := by
      have := (oom_eval h9e h0e hfp ho).symm.trans hc.2.1; simpa using this
    have hle : s.mem.used ≤ s.r.fp + o := by
      have := (grow_eval hused (aTrunc_eval h9e h0e hfp ho (by unfold maxCells at hlt; omega))
        hu64 (by unfold maxCells at hlt; omega)).symm.trans hc.1
      simpa using this
    exact hgo st' (.inl ⟨hpc', hle⟩) (past st' hm' hlt)
  · -- `a < used`: the lookup.
    have hlt : s.r.fp + o < maxCells := by
      have := (oom_eval h9e h0e hfp ho).symm.trans hc.2.1; simpa using this
    have hgt : s.r.fp + o < s.mem.used := by
      have := (grow_eval hused (aTrunc_eval h9e h0e hfp ho (by unfold maxCells at hlt; omega))
        hu64 (by unfold maxCells at hlt; omega)).symm.trans hc.1
      simpa using this
    exact hgo st' (.inr ⟨hpc', hgt⟩) (past st' hm' hlt)

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
