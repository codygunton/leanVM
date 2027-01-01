module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Entry

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the entry

From the handler's entry (`.LBB484_595`, 3590) in `OpPre` for `Op::Jump { oc, od, of }`, the walk
`wEnt` loads the program (RSI) and the pc (EDX) and computes the three cells as `Xor`'s entry does,
each checked against `MAX_CELLS` before the next: `ac = fp + oc` in R14, `ad = fp + od` in RBX,
`af = fp + of` in R8. `jump_entry`: the machine reaches the error's call for the first cell out of
range (3597, 3615, 3795; memory as at the entry, `Xor.EntSt`) or, the three in range, 3806 with
`af` spilled to `112(%rsp)` (`ReadSt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Op maxCells)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (EntSt word8_of_halves sum_eval lt_eval truncB_eval)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **At the reads** (`3806`), the cells `fp + oc`, `fp + od`, `fp + of` in range: the loop still
at `s`, a `Step` from the entry `m0` with nothing handed, the locals kept (the iteration's too), the
bytecode count's slot as at the entry; R14, RBX, R8 the cells, `fp + of` also at `112(%rsp)`. -/
structure ReadSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (oc od of : Nat)
    (m : MachineData) : Prop where
  on : On c s L m
  keeps : KeepsLocals c false m0 m
  step : Step c s s [] m0 m
  count : WordAt m.dmem (c.slot 1264) 8 (s.r.bytecodeCount s.r.pc - 1)
  lt : s.r.fp + oc < maxCells ∧ s.r.fp + od < maxCells ∧ s.r.fp + of < maxCells
  regs : reg m .r14 = BitVec.ofNat 64 (s.r.fp + oc) ∧ reg m .rbx = BitVec.ofNat 64 (s.r.fp + od) ∧
    reg m .r8 = BitVec.ofNat 64 (s.r.fp + of)
  w112 : WordAt m.dmem (c.slot 112) 8 (s.r.fp + of)
  /-- The table's row count is the entry's. -/
  rowsW : ∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt m.dmem (c.slot 1640) 8 n

/-- **The handler's entry**: from `OpPre` of `Jump { oc, od, of }`, the machine reaches the error's
call for the first cell out of range (3597 `fp + oc`, 3615 `fp + od`, 3795 `fp + of`, `EntSt`), or
3806 with the three in range (`ReadSt`). -/
theorem jump_entry (hpl : Placed ExecuteMem.code k) {oc od of : Nat}
    (h : OpPre c s L (.jump oc od of) m) {R : MachineState → Prop}
    (hC : ∀ st : MachineState, st.pc = Host.addrOf (k + 3597) → EntSt c s L m st.data →
      maxCells ≤ s.r.fp + oc → Eventually (step1 Host.exe) R st)
    (hD : ∀ st : MachineState, st.pc = Host.addrOf (k + 3615) → EntSt c s L m st.data →
      s.r.fp + oc < maxCells → maxCells ≤ s.r.fp + od → Eventually (step1 Host.exe) R st)
    (hF : ∀ st : MachineState, st.pc = Host.addrOf (k + 3795) → EntSt c s L m st.data →
      s.r.fp + oc < maxCells → s.r.fp + od < maxCells → maxCells ≤ s.r.fp + of →
      Eventually (step1 Host.exe) R st)
    (hgo : ∀ st : MachineState, st.pc = Host.addrOf (k + 3806) → ReadSt c s L m oc od of st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3590)⟩ := by
  -- The op's fields and the dispatch's registers.
  have hf : opsFields m.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc)) oc od of := h.fields
  obtain ⟨-, -, -, -, -, -, h9, hbx, h8, -, -⟩ := h.regs
  have hr9 : reg m .r9 = BitVec.ofNat 64 oc := reg_of_word h9 hf.1
  have ha : oc < 2 ^ 32 := E1.wordAt_lt hf.1
  have hb : od < 2 ^ 32 := E1.wordAt_lt hf.2.1
  have hc32 : of < 2 ^ 32 := E1.wordAt_lt hf.2.2
  have hfp : s.r.fp < 2 ^ 32 := E1.wordAt_lt h.on.held.fp
  have hrbx : (reg m .rbx).toNat = od + 2 ^ 32 * of := by
    refine word8_of_halves hbx hf.2.1 ?_
    rw [BitVec.add_assoc]
    exact hf.2.2
  have hr8 : reg m .r8 = BitVec.ofNat 64 of := by
    rw [h8]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hrbx, E1.toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  -- The walk's environment.
  have hwf : (c.env m [] [] 0).WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env m [] [] 0) sNone m :=
    h.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have h0e : (c.env m [] [] 0).load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    slot_load (o := 48) h.iter.2.2.2.2.1
  have hprog : (c.env m [] [] 0).load 0 80 8 = c.ph.program := by
    rw [slot_load (o := 72) h.iter.2.2.2.2.2.1]
    simp
  have haE : Set.aSym.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s.r.fp + oc) :=
    Set.aSym_eval hr9 h0e hfp ha
  have hbE : Xor.bSym.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s.r.fp + od) :=
    sum_eval h0e (truncB_eval hrbx hb) hfp hb
  have hcE : Xor.cSym.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s.r.fp + of) :=
    sum_eval h0e hr8 hfp hc32
  have hltA := lt_eval (env := c.env m [] [] 0) haE (by omega)
  have hltB := lt_eval (env := c.env m [] [] 0) hbE (by omega)
  have hltC := lt_eval (env := c.env m [] [] 0) hcE (by omega)
  have hnC : (SBool.not (.cmp .ult .W64 Xor.cSym (.lit 268435456))).eval (c.env m [] [] 0) =
      !decide (s.r.fp + of < maxCells) := by
    show (!_) = _
    rw [hltC]
  -- The leaves with no store: RSP and R15 kept, RSI the program.
  have leaf : ∀ S ∈ [wEnt.S0, wEnt.S2, wEnt.S3], ∀ st' : MachineState,
      Match (c.env m [] [] 0) S st'.data → EntSt c s L m st'.data := by
    intro S hS st' hm'
    obtain ⟨hmem, hrsp, hrsi, h15, -⟩ := ent_leaves S hS
    have hd : st'.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hmem
    have hr : rspOf st'.data = rspOf m := (hm'.regs .rsp _ hrsp).trans (hm.regs .rsp _ rfl).symm
    have hdf : st'.data.df = m.df := hm'.df.trans hm.df.symm
    exact ⟨h.on.congr hd hr hdf, hd, hr, hdf, (hm'.regs .rsi _ hrsi).trans hprog,
      hm'.regs .r15 _ h15, h.on.pcIs_dx hm' (ent_dx S hS)⟩
  obtain ⟨hw1, hok1, h112, hrsp1, h14, hbx1, h81⟩ := ent_go
  refine walk_then hpl wEnt hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩
  · -- 3795: `fp + of` out of range.
    have hcC : (!decide (s.r.fp + of < maxCells)) = true := hnC.symm.trans hc.1
    have hcB : s.r.fp + od < maxCells := by simpa using hltB.symm.trans hc.2.1
    have hcA : s.r.fp + oc < maxCells := by simpa using hltA.symm.trans hc.2.2.1
    exact hF st' hpc' (leaf _ (by simp) st' hm') hcA hcB (by simpa using hcC)
  · -- 3806: the three in range; `fp + of` spilled.
    have hcC : (!decide (s.r.fp + of < maxCells)) = false := hnC.symm.trans hc.1
    have hcB : s.r.fp + od < maxCells := by simpa using hltB.symm.trans hc.2.1
    have hcA : s.r.fp + oc < maxCells := by simpa using hltA.symm.trans hc.2.2.1
    have hcC' : s.r.fp + of < maxCells := by simpa using hcC
    obtain ⟨hon', hkeep, hstep⟩ := h.on.leaf hwf hm' hrsp1 hw1 hok1
    have hcount := h.on.slot_kept hwf hm' hw1 (by simp) (o := 1264) (n := 8) (by decide)
      (by decide) (by decide) h.count
    have hw112 := Set.spill_word hm' (o := 112) (by decide) h112
    rw [hcE, E1.toNat_ofNat_lt (by unfold maxCells at hcC'; omega)] at hw112
    exact hgo st' hpc' ⟨hon', hkeep, hstep, hcount, ⟨hcA, hcB, hcC'⟩,
      ⟨(hm'.regs .r14 _ h14).trans haE, (hm'.regs .rbx _ hbx1).trans hbE,
        (hm'.regs .r8 _ h81).trans hcE⟩, hw112,
      fun _ hn ↦ h.on.slot_kept hwf hm' hw1 (by simp) (o := 1640) (n := 8) (by decide) (by decide) (by decide) hn⟩
  · -- 3615: `fp + od` out of range.
    have hcB : ¬ s.r.fp + od < maxCells := by simpa using hltB.symm.trans hc.1
    have hcA : s.r.fp + oc < maxCells := by simpa using hltA.symm.trans hc.2.1
    exact hD st' hpc' (leaf _ (by simp) st' hm') hcA (by omega)
  · -- 3597: `fp + oc` out of range.
    have hcA : ¬ s.r.fp + oc < maxCells := by simpa using hltA.symm.trans hc.1
    exact hC st' hpc' (leaf _ (by simp) st' hm') (by omega)

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
