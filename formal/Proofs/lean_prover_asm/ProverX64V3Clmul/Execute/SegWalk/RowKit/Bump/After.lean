module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Pend

/-!
# An opcode handler's row piece (x86-64): a bump after a bump

A handler that bumps two cells before its row (`Deref`'s `bump(a2)`, `bump(a3)`) runs the kit's
bump twice. The kit's bump starts from a piece's entry (`RC.Pre`, `RC.BPre`); at the first bump's
end (`tagOf`, `qTag`) the state is again a piece's entry, at that cut's machine, the segment's
machine `sB s c`:

- `RC.after`: the piece's context there;
- `RC.Loc.after`: its own precondition, at any cut over the frame, the segment and the GOT slot
  (`rs0`) whose dirty frame bytes are the handler's writes `fw`; `RC.Pre.after` with the
  handler's step from its entry;
- `RC.BLoc.next`, `RC.BPre.next`: the second bump's precondition at the first's end (`fit_bump`,
  `sB_nbump`).

A row after the second bump (`DC` over `RC.after`) ends with the handler's `OpStep` from its
entry, as after one bump: `Pre.step` runs from the handler's entry, not the piece's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (slot_fst_congr slot_count_read fit_read)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Hints (GPow)
open Bump

/-! ## The model: a bump raises one count -/

public section

variable {T : Type}

/-- **`bump`'s slots are `read`'s**: the two differ only in `abandoned`. -/
theorem slot_bump_read (s : SegMem T) (c k : Nat) :
    ((s.bump c).2.slot k).1 = ((s.read c).2.2.slot k).1 := by
  cases hc : s.own c
  · rw [SegMem.bump_other _ _ hc, ReadK.read_not_own hc]
    unfold ReadK.readOver ReadK.afterOver
    dsimp only
    have h1 : ((s.ensure c).over c).2.own c = false := by
      unfold SegMem.own; rw [over_segOwn]; exact hc
    have h2 : ((s.ensure c).over c).2.abandon.own c = false := h1
    split <;>
      refine slot_fst_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [SegMem.setSlot, h1, h2, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · rw [SegMem.bump_own_eq _ _ hc, ReadK.read_own hc]
    exact slot_fst_congr rfl rfl rfl rfl rfl rfl rfl

/-- **A bump raises its cell's count by one** and keeps every other slot's. -/
theorem slot_count_bump (s : SegMem T) (c k : Nat) :
    ((s.bump c).2.slot k).1.count = (s.slot k).1.count + if k = c then 1 else 0 := by
  rw [slot_bump_read, slot_count_read]

/-- A bump keeps the counts below the bound with one fewer to go. -/
theorem fit_bump {j : Nat} {s : SegMem GPow} (h : CountsFit (j + 1) s) (c : Nat) :
    CountsFit j (sB s c) := by
  intro k
  rw [sB, slot_count_bump]
  have := h k
  split <;> omega

/-- A bump raises `nbump` by one. -/
theorem sB_nbump (s : SegMem GPow) (c : Nat) : (sB s c).seg.nbump = s.seg.nbump + 1 := by
  cases h : s.own c
  · rw [sB_other s h]
    exact congrArg (· + 1) (sC_pending s c).2.1
  · rw [sB_own s h]
    rfl

end

/-! ## The piece's context at a cut -/

@[expose] public section

/-- **The piece's context at a cut**: the handler's and its writes, the segment's machine `sc` at
the cut's machine `d`, in the runtime `σ`, the tables `h` and `TABLE` `tb`. -/
def RC.after (r : RC) (sc : SegMem GPow) (d : MachineData) (σ : RtState) (h : SegHdrs)
    (tb : Option GPowHdr) : RC :=
  { r with s := sc, m := d, σ := σ, h := h, tb := tb }

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- A frame byte is not the callees' outer memory. -/
theorem Loc.frame_not_O (P : r.Loc) {p : BitVec 64}
    (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) : ¬ r.O p := by
  have := out_frame P (p - (r.c.R - 8#64)).toNat hp
  rwa [base_off] at this

/-- **A frame word at a cut**: a word of the cut's at the frame's `o` (region 0's `o + 8`), its
value `x`. -/
theorem At.frameWord {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {o n : Nat} {v : Sym} (hw : ⟨0, o + 8, n, v⟩ ∈ B.words) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxl : x < 256 ^ n) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n x := by
  obtain ⟨hg, -⟩ := hA.p
  refine wordAt_of_digits hxl fun i hi ↦ ?_
  have h := hA.m.known _ (show _ ∈ B.S.known from hw) i hi
  rw [Env.base_eq (env_gh (k := k) hrs hg (d := st.data)).1,
    FrameAddress.sub8_add r.c.R (o + 8 + i) (by omega), show o + 8 + i - 8 = o + i by omega,
    BitVec.ofNat_add, ← BitVec.add_assoc,
    show (B.envAt k g st.data).mem0 = st.data.dmem from rfl] at h
  rw [h, Sym.byteOf, hx, Nat.pow_mul]

/-- **The piece's state at a cut is a piece's own entry** (`RC.after`): at a cut over the frame,
the segment and the GOT slot (`rs0`), RSP `R`, R15 the entry's, the kit's words (`baseWords`),
whose dirty frame bytes are the handler's writes `fw`, the machine on its segment as `sc` with the
entry's rows. -/
theorem Loc.after (P : r.Loc) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hr15 : B.S.reg .r15 = some (.var 15))
    (hbw : ∀ w ∈ baseWords, w ∈ B.words) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st)
    (hfw : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p →
      InLim (B.envAt k g st.data) B.dirty p → r.fw p)
    {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr}
    (hS : r.Seg σc hc sc tbc st.data) (hrows : sc.seg.rows = r.s.seg.rows) :
    (r.after sc st.data σc hc tbc).Loc := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hr : rspOf st.data = r.c.R := rsp_at hrs hrsp hA
  obtain ⟨hra, hro⟩ := Seg.rows P hS hrows
  obtain ⟨hF, hlk⟩ := Seg.frameOk P hS
  obtain ⟨-, b1, -⟩ := base_gh (k := k) hrs hg (d := st.data)
  have hpc : (BitVec.ofNat 64 r.c.pc).toNat = r.c.pc :=
    FrameAddress.toNat_ofNat_of_wordAt P.pcW (by decide)
  have hkeep : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p → ¬ r.fw p →
      st.data.dmem.get? p = r.c.m0.dmem.get? p := fun p hp hn ↦ by
    have hO : ¬ r.O p := P.frame_not_O hp
    have hU : ¬ Unm r.m p := not_isNone_of_isSome (mapped_byte P.fr.mapped hp)
    rw [hA.frame p fun h ↦ by
      rcases h with h | (h | h) | h | h
      · exact hn (hfw p hp h)
      · exact hO h
      · exact hU h
      · exact hO h
      · exact hU h]
    exact P.mid.keep p hp hn
  have hsegW : WordAt st.data.dmem r.c.R 8 r.c.sa.toNat := by
    have := At.frameWord hrs hA (o := 0) (n := 8) (v := .ptr 1 0) (hbw _ (by simp [baseWords]))
      (x := r.c.sa.toNat) (by
        show ((B.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      (lt_of_lt_of_eq r.c.sa.isLt (by norm_num))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hpendW : WordAt st.data.dmem (r.c.R + 176#64) 8 (r.c.sa + 48#64).toNat :=
    At.frameWord hrs hA (o := 176) (n := 8) (v := .ptr 1 48) (hbw _ (by simp [baseWords]))
      (by show ((B.envAt k g st.data).base 1 + BitVec.ofInt 64 48).toNat = _; rw [b1]; rfl)
      (lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
  have hfixW : WordAt st.data.dmem (r.c.R + 488#64) 8 (r.c.sa + 24#64).toNat :=
    At.frameWord hrs hA (o := 488) (n := 8) (v := .ptr 1 24) (hbw _ (by simp [baseWords]))
      (by show ((B.envAt k g st.data).base 1 + BitVec.ofInt 64 24).toNat = _; rw [b1]; rfl)
      (lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
  have hpcW : WordAt st.data.dmem (r.c.R + 12#64) 4 r.c.pc :=
    At.frameWord hrs hA (o := 12) (n := 4) (v := .var 33) (hbw _ (by simp [baseWords]))
      (by show (g 33).toNat = _; rw [hg.pc, hpc]) (FrameAddress.wordAt_lt P.pcW)
  exact {
    mid := {
      rsp := hr
      df := hdf
      keep := hkeep
      r15 := ((hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15)).trans P.mid.r15 }
    rows := hra
    on := Seg.on (r := r) P hS hr hdf
    fr := hF
    lk := hlk
    off := hro
    own := hS.own.trans P.own
    ownPaged := P.ownPaged
    align := P.align
    segW := hsegW
    pendW := hpendW
    fixW := hfixW
    pcW := hpcW }

/-- **The piece's state at a cut is a piece's entry** (`RC.after`): its own (`Loc.after`), the
handler's entry, the machine stepped from it (`SegStep.trans`). -/
theorem Pre.after (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hr15 : B.S.reg .r15 = some (.var 15))
    (hbw : ∀ w ∈ baseWords, w ∈ B.words) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st)
    (hfw : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p →
      InLim (B.envAt k g st.data) B.dirty p → r.fw p)
    {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr}
    (hS : r.Seg σc hc sc tbc st.data) (hrows : sc.seg.rows = r.s.seg.rows) :
    (r.after sc st.data σc hc tbc).Pre := by
  have hr : rspOf st.data = r.c.R := rsp_at hrs hrsp hA
  obtain ⟨hR0, hla0, hbl0⟩ := P.entry
  have hstep : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n
      r.c.gh r.c.tb r.c.W σc hc sc tbc r.c.m0 st.data :=
    (SegStep.trans hla0 hbl0 P.step hS.step P.own fun p h1 h2 ↦
        absurd (by unfold scratchRet at h1 ⊢; rw [P.mid.rsp, ← hR0]; exact h1) h2).mono
      fun p hp ↦ hp.elim id fun h ↦ h.elim
        (fun h ↦ .inl (by unfold scratchRet at h ⊢; rw [hR0, ← P.mid.rsp]; exact h))
        fun h ↦ .inr h.1
  exact { P.toLoc.after hrs hrsp hr15 hbw hA hfw hS hrows with
    op := P.op
    step := hstep
    entry := ⟨hR0, hla0, hbl0⟩ }

/-- **A bump after a bump**, the pieces' own preconditions: at the first bump's end (`tagOf`,
`qTag c`), the second bump's own precondition for `c'` in the piece's context there (`RC.after`,
the machine `sB s c`), the counts' room for two bumps and `nbump`'s at the first's entry. -/
theorem BLoc.next {c : Nat} (B : r.BLoc c) {D : List (Nat × Nat × Nat)} {i : Nat}
    {regs : List (Reg64 × Sym)} {ws : List Write}
    (hrsp : (tagOf D i regs ws).S.reg .rsp = some (.ptr 0 8))
    (hr15 : (tagOf D i regs ws).S.reg .r15 = some (.var 15)) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k (tagOf D i regs ws) (r.qTag c) g st)
    (hfw : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p →
      InLim ((tagOf D i regs ws).envAt k g st.data) (tagOf D i regs ws).dirty p → r.fw p)
    {c' : Nat} (hlt : c' < maxCells) (hfit : CountsFit 2 r.s) (hnb : r.s.seg.nbump + 2 < 2 ^ 8) :
    ∃ σc hc tbc, (r.after (sB r.s c) st.data σc hc tbc).BLoc c' := by
  obtain ⟨-, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  refine ⟨σc, hc, tbc, ⟨B.pre.after rfl hrsp hr15 (fun w hw ↦ List.mem_append_left _ hw) hA hfw hS
    (sB_rows r.s c), hlt, fit_bump hfit c c', ?_⟩⟩
  show (sB r.s c).seg.nbump + 1 < 2 ^ 8
  rw [sB_nbump]
  omega

/-- **A bump after a bump**: at the first bump's end (`tagOf`, `qTag c`), the second bump's
precondition for `c'` in the piece's context there (`RC.after`, the machine `sB s c`), the
counts' room for two bumps and `nbump`'s at the first's entry. -/
theorem BPre.next {c : Nat} (B : r.BPre c) {D : List (Nat × Nat × Nat)} {i : Nat}
    {regs : List (Reg64 × Sym)} {ws : List Write}
    (hrsp : (tagOf D i regs ws).S.reg .rsp = some (.ptr 0 8))
    (hr15 : (tagOf D i regs ws).S.reg .r15 = some (.var 15)) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k (tagOf D i regs ws) (r.qTag c) g st)
    (hfw : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p →
      InLim ((tagOf D i regs ws).envAt k g st.data) (tagOf D i regs ws).dirty p → r.fw p)
    {c' : Nat} (hlt : c' < maxCells) (hfit : CountsFit 2 r.s) (hnb : r.s.seg.nbump + 2 < 2 ^ 8) :
    ∃ σc hc tbc, (r.after (sB r.s c) st.data σc hc tbc).BPre c' := by
  obtain ⟨-, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  refine ⟨σc, hc, tbc, ⟨B.pre.after rfl hrsp hr15 (fun w hw ↦ List.mem_append_left _ hw) hA hfw hS
    (sB_rows r.s c), hlt, fit_bump hfit c, ?_⟩⟩
  show (sB r.s c).seg.nbump + 1 < 2 ^ 8
  rw [sB_nbump]
  omega

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
