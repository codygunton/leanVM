module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Lanes
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the write's start

At `.LBB484_860` (5750, `RoundsDone`, the base in range and in RCX) the handler tests the flags
(`wSt`, `st_ok`): a placed write goes on at 5755; else the output's thirteen cells' limbs in the
layout `outOdd` are copied to `480(%rsp) + 16 i`, the count `two ? 2 : 13` to `112(%rsp)` and the
base to `128(%rsp)`, and the unplaced write's loop starts at 5940 (`start_step`, `LoopAt` with
cell `0` next).

- `placedC_eval`, `nS_eval`, `oddC_eval`: the walk's flag tests, from the entry's flag words
  (`EntSlots`);
- `limbS_eval`: the limbs the walk copies are `cellsOfState`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Out

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load wordAt_low)
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (XRun)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (RoundsDone kWords flagsW readLimbs trunc32_eval)
open ProverAsm.Model.Execute (maxCells keccakOffsets keccakFill)
open LeanVM.Semantics (KeccakFlags KeccakState cellLanes cellsOfState)

@[expose] public section

/-! ## The flag tests -/

section
variable [Kraken.Labels] {env : Env}

/-- A flag byte's bit `0` clear (`testb $1`), the byte `b` with more above it. -/
theorem bit0_eval {o v : Nat} {b : Bool} (h : env.load 0 o 1 = BitVec.ofNat 64 (v % 256 ^ 1))
    (hv : v % 256 = b.toNat) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 o 1) (.lit 1)) (.lit 0)).eval env = !b := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 0 o 1) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = !b
  rw [h, show v % 256 ^ 1 = b.toNat by simpa using hv]
  cases b <;> rfl

/-- **The placed write's test**: bit `0` of `1348(%rsp)` clear, no placed write. -/
theorem placedC_eval {f : KeccakFlags} {pb : Nat}
    (h : env.load 0 1356 1 = BitVec.ofNat 64 ((f.place.isSome.toNat + 2 ^ 8 * pb) % 256 ^ 1)) :
    placedC.eval env = !f.place.isSome :=
  bit0_eval h (by cases f.place.isSome <;> simp)

/-- **The count of cells** (`two ? 2 : 13`), from `1344(%rsp)`'s bit `0`. -/
theorem nS_eval {f : KeccakFlags} {pb : Nat}
    (h : env.load 0 1352 1 = BitVec.ofNat 64
      ((f.two.toNat + 2 ^ 8 * f.place.isSome.toNat + 2 ^ 16 * pb) % 256 ^ 1)) :
    nS.eval env = BitVec.ofNat 64 (if f.two then 2 else 13) := by
  have e := bit0_eval (b := f.two) h (by cases f.two <;> simp <;> omega)
  have e' : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1352 1) (.lit 1)) (.lit 0))).eval
      env = f.two := by
    show (!(SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1352 1) (.lit 1)) (.lit 0)).eval env) = _
    rw [e, Bool.not_not]
  show (if (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1352 1) (.lit 1)) (.lit 0))).eval
      env = true then (Sym.lit 2).eval env else (Sym.lit 13).eval env) = _
  split
  · rename_i hc
    rw [e'] at hc
    rw [hc]
    rfl
  · rename_i hc
    rw [e'] at hc
    simp only [Bool.not_eq_true] at hc
    rw [hc]
    rfl

/-- **The `outOdd` test**: bit `8` of the flags' word at `1416(%rsp)` clear. -/
theorem oddC_eval {f : KeccakFlags}
    (h : env.load 0 1424 4 = BitVec.ofNat 64 (flagsW f % 256 ^ 4)) : oddC.eval env = !f.outOdd := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 0 1424 4) (BitVec.ofNat 64 256))
    (BitVec.ofNat 64 0) = !f.outOdd
  rw [h]
  unfold flagsW
  cases f.odd <;> cases f.outOdd <;> cases f.val <;> cases f.state <;> rfl

omit [Kraken.Labels] in
/-- The lanes a cell's limbs hold are below `25`. -/
theorem cellLanes_lt {odd : Bool} {i l : Nat}
    (h : (cellLanes odd i).1 = some l ∨ (cellLanes odd i).2 = some l) (hi : i < 13) : l < 25 := by
  unfold cellLanes at h
  repeat' split at h
  all_goals simp at h; omega

/-- **The limbs the walk copies** (`limbS`): with the lanes `ys` at `752(%rsp)`, cell `i`'s two
limbs in the layout `odd` (`cellsOfState`). -/
theorem limbS_eval {ys : KeccakState}
    (h : ∀ l (hl : l < 25), env.load 0 (760 + 8 * l) 8 = BitVec.ofNat 64 ys[l].toNat)
    (odd : Bool) {i : Nat} (hi : i < 13) :
    (limbS odd i 0).eval env = BitVec.ofNat 64 (cellsOfState ys odd ⟨i, hi⟩).c0.lane.toNat ∧
      (limbS odd i 1).eval env = BitVec.ofNat 64 (cellsOfState ys odd ⟨i, hi⟩).c1.lane.toNat := by
  have hlane : ∀ l (hl : l < 25), LeanVM.Semantics.Keccak.lane ys l = ys[l] := fun l hl ↦ by
    simp [LeanVM.Semantics.Keccak.lane, Vector.getElem?_eq_getElem hl]
  refine ⟨?_, ?_⟩
  · unfold limbS cellsOfState
    simp only [↓reduceIte]
    cases hc : (cellLanes odd i).1 with
    | none => rfl
    | some l =>
      have hl := cellLanes_lt (.inl hc) hi
      show env.load 0 (760 + 8 * l) 8 = BitVec.ofNat 64 (LeanVM.Semantics.Keccak.lane ys l).toNat
      rw [h l hl, hlane l hl]
  · unfold limbS cellsOfState
    simp only [↓reduceIte, Nat.one_ne_zero]
    cases hc : (cellLanes odd i).2 with
    | none => rfl
    | some l =>
      have hl := cellLanes_lt (.inr hc) hi
      show env.load 0 (760 + 8 * l) 8 = BitVec.ofNat 64 (LeanVM.Semantics.Keccak.lane ys l).toNat
      rw [h l hl, hlane l hl]

end

/-! ## The start -/

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

theorem stLeafOk_ret {lf : Leaf} (h : stLeafOk lf = true) {env : Env} : lf.stop.RetOk env k := by
  cases hs : lf.stop with
  | call l i => simp [stLeafOk, isStop, hs] at h
  | callAt t i => simp [stLeafOk, isStop, hs] at h
  | _ => trivial

/-- **The unplaced write's start** (5750, `RoundsDone`, no placed write, the base `fp + out` in
range and in RCX): at 5940 the loop's state with cell `0` next (`LoopAt`), the output
`keccakF1600 lanes` in the layout `outOdd`, the flags' `written` cells from the base, the fill. -/
theorem start_step (hpl : Placed ExecuteMem.code k) {mo : Vector Nat 4} {tail b8 cap out : Nat}
    {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat} {lanes : KeccakState} {s0 : LS}
    {m0 : MachineData} (h0 : On c s0 L m0) {s : LS} {m : MachineData} {st : MachineState}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data)
    (hpc : st.pc = Host.addrOf (k + 5750)) (hnone : fl.place = none)
    (hlt : s0.r.fp + out < maxCells)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out)) {R : MachineState → Prop}
    (hgo : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 5940) →
      LoopAt c s0 L m0 s (LeanVM.Semantics.keccakF1600 lanes) fl.outOdd
        (E5.Pre.rcOf s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp) fl.written (s0.r.fp + out)
        (keccakFill fl (readLimbs s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp)).lane.toNat
        0 s st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  set ys := LeanVM.Semantics.keccakF1600 lanes with hys
  have hP := hD.done
  have hon := hD.on
  have hb28 : s0.r.fp + out < 2 ^ 28 := hlt
  -- The words `RoundsDone` keeps from the push (off the rounds' ranges).
  have kw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      Rounds.lim0.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st.data.dmem (c.slot o) n v := hD.keep
  have hx : XRun c s0 L m0 s st.data :=
    ⟨hon, hD.step, hD.keeps,
      kw (by decide) (by decide) (by decide) (hP.words (20, 4, s0.r.pc) (by simp [kWords])),
      kw (by decide) (by decide) (by decide)
        (hP.words (72, 8, c.ph.program.toNat) (by simp [kWords])),
      kw (by decide) (by decide) (by decide) (hP.words (1232, 8, s0.r.steps) (by simp [kWords])),
      kw (by decide) (by decide) (by decide)
        (hP.words (1264, 8, s0.r.bytecodeCount s0.r.pc - 1) (by simp [kWords]))⟩
  have h1344 := kw (by decide) (by decide) (by decide) hP.ent.w1344
  have h1348 := kw (by decide) (by decide) (by decide) hP.ent.w1348
  have h1416 := kw (by decide) (by decide) (by decide) hP.ent.flags
  have hfill := kw (by decide) (by decide) (by decide) hP.fill
  -- The walk.
  set env := c.env st.data [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env E5.Pre.sNone st.data := hon.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  have hplc : placedC.eval env = true := by
    rw [placedC_eval (f := fl) (pb := pb) (slot_load (o := 1348) (wordAt_low (n := 1) (m := 3) h1348)),
      hnone]
    rfl
  have hodd : oddC.eval env = !fl.outOdd :=
    oddC_eval (slot_load (o := 1416) (wordAt_low (n := 4) (m := 4) h1416))
  have hn : nS.eval env = BitVec.ofNat 64 fl.written := by
    rw [nS_eval (f := fl) (pb := pb) (slot_load (o := 1344) (wordAt_low (n := 1) (m := 3) h1344))]
    simp only [LeanVM.Semantics.KeccakFlagBits.written, hnone]
  have hlanes : ∀ l (hl : l < 25), env.load 0 (760 + 8 * l) 8 = BitVec.ofNat 64 ys[l].toNat :=
    fun l hl ↦ by
      have := slot_load (c := c) (m := st.data) (ex := []) (ro := []) (ret := 0) (o := 752 + 8 * l)
        (hD.at752 l hl)
      rwa [show 752 + 8 * l + 8 = 760 + 8 * l by omega] at this
  obtain ⟨lv, hw, hok⟩ := st_ok
  have hokL : ∀ lf ∈ lv, stLeafOk lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  refine walk_cases hpl hw hwf (fun lf hlf ↦ stLeafOk_ret (hokL lf hlf)) hpc hm
    fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  have hl := hokL lf hlf
  unfold stLeafOk at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq, beq_iff_eq] at hl
  rcases hl with ⟨⟨⟨-, hpl0⟩, -⟩, -⟩ |
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hst, -⟩, hww⟩, hsf⟩, hrsp⟩, hrbp⟩, hr13⟩, hrcx1⟩, hw136⟩, hw120⟩, hcl⟩
  · -- A placed write: not this one.
    have := (E2.cond_of hcs hpl0).symm.trans hplc
    simp at this
  rw [hst] at hpc1
  -- The layout the walk copied: `outOdd`'s.
  have hnot : ∀ b, (oddC.not, b) ∈ lf.conds → (!fl.outOdd) = !b := fun b hb ↦ by
    have := E2.cond_of hcs hb
    simp only [SBool.eval] at this
    rw [hodd] at this
    rw [← this, Bool.not_not]
  have hcells : cellsOk fl.outOdd lf.S = true := by
    rcases hcl with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, hc⟩) | ⟨⟨h1, h2⟩, hc⟩
    · have e1 := (E2.cond_of hcs h1).symm.trans hodd
      have e2 := hnot true h2
      cases hb : fl.outOdd <;> simp_all
    · have e1 := (E2.cond_of hcs h1).symm.trans hodd
      have e2 := hnot false h2
      cases hb : fl.outOdd <;> simp_all
    · have e1 := (E2.cond_of hcs h1).symm.trans hodd
      cases hb : fl.outOdd <;> simp_all
    · have e1 := (E2.cond_of hcs h1).symm.trans hodd
      cases hb : fl.outOdd <;> simp_all
  -- The leaf's writes: frame spills only (`limSt`), off the loop's words.
  obtain ⟨hx1, keep1⟩ := hx.slotLeaf h0 hwf hm1 hrsp hww hsf (by decide) (by decide)
  have hwle : fl.written ≤ 13 := by
    simp only [LeanVM.Semantics.KeccakFlagBits.written, hnone]; split <;> omega
  refine hgo st1 hpc1 ⟨hx1, ⟨hP.same.1, rfl, hP.same.2.2.1, hP.same.2.2.2, rfl⟩, rfl,
    ⟨hP.bound.1, ?_⟩,
    hP.bound.2.2, ⟨Nat.zero_le _, hwle⟩, hlt, fun i hi ↦ ?_, ?_, ?_,
    keep1 (by decide) (by decide) (by decide) hfill, ?_, ?_, ?_, fun i hi ↦ ?_, fun t ht ↦ ?_, rfl⟩
  · have := hP.bound.2.1; omega
  · -- Cell `i`'s limbs at `480 + 16 i`, `488 + 16 i`.
    have hci := List.all_eq_true.mp hcells i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hci
    obtain ⟨e0, e1⟩ := limbS_eval hlanes fl.outOdd hi
    have hfb : frameBytes = 2696 := rfl
    refine ⟨leaf_word hm1 (o := 480 + 16 * i) (by omega) ?_ e0 (UInt64.toNat_lt _),
      leaf_word hm1 (o := 488 + 16 * i) (by omega) ?_ e1 (UInt64.toNat_lt _)⟩
    · rw [show 480 + 16 * i + 8 = 488 + 16 * i by omega]; exact hci.1
    · rw [show 488 + 16 * i + 8 = 496 + 16 * i by omega]; exact hci.2
  · exact leaf_word hm1 (o := 112) (by decide) hw120 hn (by omega)
  · have hc : (Sym.reg .rcx).eval env = BitVec.ofNat 64 (s0.r.fp + out) := hrcx
    exact leaf_word hm1 (o := 128) (by decide) hw136 (trunc32_eval hc (by omega)) (by omega)
  · exact hm1.regs .rbp _ hrbp
  · refine (hm1.regs .r13 _ hr13).trans ?_
    exact (eval_ptr hb0 (488 + 8)).trans (WalkMem.slot_eq c 488)
  · have hc : (Sym.reg .rcx).eval env = BitVec.ofNat 64 (s0.r.fp + out) := hrcx
    exact (hm1.regs .rcx _ hrcx1).trans (trunc32_eval hc (by omega))
  · -- The reads' counts and the written cells' zeros, kept from 5750.
    exact keep1 (by have : frameBytes = 2696 := rfl; omega) (by decide)
      (by simp only [limSt, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]; omega) (hD.cn i (by omega))
  · have h := hD.cn (17 + t) (by omega)
    rw [getD_of_length_le _ (by rw [E5.Pre.rcOf_length]; omega),
      show 2208 + 4 * (17 + t) = 2276 + 4 * t by omega] at h
    exact keep1 (by have : frameBytes = 2696 := rfl; omega) (by decide)
      (by simp only [limSt, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]; omega) h

end

#guard_axioms start_step

end ProverX64V3Clmul.Execute.WalkMem.E5.Out
