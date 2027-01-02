module

public import ProverX64V3Clmul.Ntt.DeepMsg.Resize
public import ProverX64V3Clmul.Ntt.DeepMsg.Seg3
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool: the loop over the tasks, to a task's source

- `AtHead`: the head of the loop (134) for task `i`. `loop_run` comes there from the lines sized (97), and `back_run` from the sink's return (227), or goes to the end of the loop (290).
- `head_run`: from the head, by a division of 64 or 32 bits, to the call of `run_layers` with the message as its source (`AtSrc`), where a task is one replica; or to the copy of the replicas (`AtCopy`).
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun scratchF_congr)
open ProverX64V3Clmul.Ntt.Deep (wenv wenv_wf1 regs_get slots_leaf load_addr ofInt_zero toNat_ofNat_lt slotsOk)

set_option Elab.async false

@[expose] public section

/-- The replicas of the message in a task. -/
def MsgArgs.reps (x : MsgArgs) : Nat := 2 ^ (x.lt - x.lm)

/-- **The loop's head for task `i`** (134). -/
structure AtHead [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 134)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  regs : Regs x (reg st.data)
  loop : Loop x m0 (cellOf D c) tk line st.data.dmem

/-- The first `j` replicas of the message in the lines at `p`. -/
def Copies (x : MsgArgs) (p : BitVec 64) (j : Nat) (d : DataMem) : Prop :=
  ∀ j' < j, KsAt d (p + BitVec.ofNat 64 (8 * (j' * x.msg.length))) x.msg

/-- **At 196 the source is ready**: the message, for a task of one replica, or else the lines, with the replicas. -/
structure AtSrc [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 196)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  r15 : reg st.data .r15 = BitVec.ofNat 64 x.chunk
  regs : Regs x (reg st.data)
  loop : Loop x m0 (cellOf D c) tk line st.data.dmem
  src : (x.lm = x.lt ∧ reg st.data .rcx = x.mp) ∨ (reg st.data .rcx = 0 ∧ Copies x line.1 x.reps st.data.dmem)

/-- **At 158, `j` replicas are in the lines.** The task waits in the frame. -/
structure AtCopy [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 158)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  r13 : reg st.data .r13 = line.1 + BitVec.ofNat 64 (8 * (j * x.msg.length))
  rbp : reg st.data .rbp = BitVec.ofNat 64 (x.chunk - j * x.msg.length)
  r14 : reg st.data .r14 = BitVec.ofNat 64 x.msg.length
  r15 : reg st.data .r15 = BitVec.ofNat 64 x.chunk
  task : WordAt st.data.dmem (fr m0 32) 8 (BitVec.ofNat 64 i).toNat
  loop : Loop x m0 (cellOf D c) tk line st.data.dmem
  rows : Copies x line.1 j st.data.dmem

/-- The division's results, for task `i`. -/
def divV (x : MsgArgs) (i j : Nat) : BitVec 64 :=
  if j = 0 then BitVec.ofNat 64 (x.chunk * i / x.msg.length) else BitVec.ofNat 64 (x.chunk * i % x.msg.length)

end

public section

/-! ## The numbers -/

section
variable {x : MsgArgs}

theorem MsgArgs.Shape.len_pos (h : x.Shape) : 0 < x.msg.length := by
  rw [h.len]
  exact Nat.mul_pos (Nat.two_pow_pos _) h.pos

theorem MsgArgs.Shape.chunk_reps (h : x.Shape) : x.chunk = x.reps * x.msg.length := by
  rw [h.len, MsgArgs.chunk, MsgArgs.reps, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel h.reps, Nat.mul_comm]

theorem MsgArgs.reps_pos (x : MsgArgs) : 0 < x.reps := Nat.two_pow_pos _

theorem MsgArgs.Shape.len_le (h : x.Shape) : x.msg.length ≤ x.chunk := by
  rw [h.chunk_reps]
  exact Nat.le_mul_of_pos_left _ x.reps_pos

/-- A task is not longer than the message only where it is one replica. -/
theorem MsgArgs.Shape.one (h : x.Shape) (hle : x.chunk ≤ x.msg.length) : x.lm = x.lt ∧ x.chunk = x.msg.length := by
  refine ⟨?_, Nat.le_antisymm hle h.len_le⟩
  have h1 : x.reps * x.msg.length ≤ 1 * x.msg.length := by rw [← h.chunk_reps, Nat.one_mul]; exact hle
  have h2 := Nat.le_of_mul_le_mul_right h1 h.len_pos
  have h3 := h.reps
  refine Nat.le_antisymm h3 (Classical.byContradiction fun hlt => ?_)
  have : 2 ^ 1 ≤ x.reps := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem MsgArgs.Shape.tasks_mul (h : x.Shape) : x.tasks * x.chunk = x.p.numNtts * 2 ^ x.p.logD := by
  rw [MsgArgs.tasks, MsgArgs.chunk, Nat.mul_comm x.p.numNtts, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel h.le,
    Nat.mul_comm]

/-- A task's words are in the domain. -/
theorem MsgArgs.Shape.task_le (h : x.Shape) {i : Nat} (hi : i < x.tasks) : x.chunk * i + x.chunk ≤ 2 ^ 60 := by
  refine Nat.le_trans ?_ h.fits
  rw [← h.tasks_mul, ← Nat.mul_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hi

theorem MsgArgs.Shape.rem (h : x.Shape) (i : Nat) : x.chunk * i % x.msg.length = 0 := by
  rw [h.chunk_reps, Nat.mul_right_comm, Nat.mul_mod_left]

theorem MsgArgs.Shape.tasks_lt (h : x.Shape) : x.tasks < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by have := h.dim; omega)

end

/-! ## The loop's state where the code writes the frame -/

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d d' : DataMem} {st : MachineState} {i : Nat} {line : BitVec 64 × Nat}
  {tk : List (BitVec 64 × Nat)}

omit [Host] in
/-- The loop's words are off the slots that the loop writes. -/
theorem bodyW_off {cell p : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ bodyW x m0 cell p) :
    (w.1 + 8 ≤ 32 ∨ 40 ≤ w.1) ∧ (w.1 + 8 ≤ 56 ∨ 64 ≤ w.1) ∧ (w.1 + 8 ≤ 72 ∨ 80 ≤ w.1) ∧
      (w.1 + 8 ≤ 96 ∨ 104 ≤ w.1) := by
  simp only [bodyW, headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The loop's state stays** where only the frame is written, and there only the slots 32, 56, 72 and 96. -/
theorem Cx.loop_keep (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (h : Loop x m0 (cellOf D c) tk line d) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (fr m0 0) 248))
    (hf : ∀ o, 15 ≤ o → o < 248 → ¬ (32 ≤ o ∧ o < 40) → ¬ (56 ≤ o ∧ o < 64) → ¬ (72 ≤ o ∧ o < 80) →
      ¬ (96 ≤ o ∧ o < 104) → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Loop x m0 (cellOf D c) tk line d' := by
  obtain ⟨len, h1, h2⟩ := h.scr
  refine ⟨⟨fun w hw => (h.frame.words w hw).of_agree fun j hj => ?_, fun j hj => ?_⟩,
    (hf 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.flag,
    ⟨len, scratchF_congr h1 (fun q hq => hs q fun h => C.cell_stk hq (C.frame_stk h)) fun a ha =>
      hk _ (h1.2.2.2.2.2.2.2.1 a ha), h2⟩, h.tok⟩
  · have a := bodyW_at hw
    have b := bodyW_off hw
    rw [fr_add]
    exact hf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have e := hf (240 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h.frame.ret j hj)

/-- A task of the claim. -/
theorem Cx.task_lt (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hi : i < c.stop) : i < x.tasks := by
  have h1 := C.co.2.1
  rw [C.at_.tasks] at h1
  omega

/-- There is no output buffer. -/
theorem Cx.no_out (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) : d.get? (x.out + BitVec.ofNat 64 8) = some 2 := by
  have h := C.at_.words.out 0 (by decide)
  have e := C.glob.region (r := (x.out, 16)) (by simp [MsgArgs.rs]) 8 (show 8 < 16 by decide)
  rw [off, BitVec.add_zero] at h
  exact e.trans h

/-- The message, now. -/
theorem Cx.msg_at (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) : KsAt d x.mp x.msg :=
  ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree C.at_.words.msg fun j hj =>
    C.glob.region (r := (x.mp, 8 * x.msg.length)) (by simp [MsgArgs.rs]) j hj

/-! ## To the head -/

/-- **From the lines sized to the head**, for the claim's first task. -/
theorem loop_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line) {len : Nat}
    (Z : Sized k x c m0 (cellOf D c) line len st) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ AtHead k D x c m0 c.start (γ.tok c.worker) line s) st := by
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 248), (x.out, 16), (cellOf D c, scratchCellBytes)] [1, 2]
    (fun _ => 0) 0 := ⟨_, rfl⟩
  have ho : (x.out, 16) ∈ x.rs := by simp [MsgArgs.rs]
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact C.frame_reg
      · exact (C.region ho).1
      · exact ⟨C.cell_map, C.cell_nw⟩
    · simp only [List.length_cons, List.length_nil] at h2
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact C.frame_apart (show 0 < 16 by decide) (C.region ho).2
      · exact C.frame_apart (show 0 < scratchCellBytes by decide) fun q => C.cell_stk
  have hr : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 248) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ (32, BitVec.ofNat 64 c.start) :: headW x m0 (cellOf D c) →
      E.load 0 o 8 = v := fun h => by
    rw [hE]
    exact Frame.load Z.frame rfl h
  have l32 : E.load 0 32 8 = BitVec.ofNat 64 c.start := fl (by simp)
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 c.stop := (fl (by simp [headW, proW])).trans C.pre.stop
  have l16 : E.load 0 16 8 = cellOf D c := fl (by simp [headW])
  have lp : E.load 2 16 8 = line.1 := by
    rw [hE]
    exact load_addr Z.scr.2.2.1
  have hm : Match E sL st.data := by
    subst hE
    have h : Match (wenv st.data [(fr m0 0, 248), (x.out, 16), (cellOf D c, scratchCellBytes)] [1, 2] (fun _ => 0) 0)
        (initRo [1, 2] [248, 16, 40] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] [] [(.load 0 16 8, 2, 0)]) st.data :=
      match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨Z.rsp.trans (fr_add m0 0 8).symm, Z.regs.r13.trans (ofInt_zero _),
        trivial⟩ trivial trivial ⟨l16.trans (ofInt_zero _), trivial⟩
    refine h.withKnownBytes (r := 1) (off := 8) (n := 1) (v := .lit 2) fun j hj => ?_
    obtain rfl : j = 0 := by omega
    refine (C.no_out).trans ?_
    show some (2 : UInt8) = some (Sym.byteOf (BitVec.ofNat 64 2) 0)
    decide
  have hle : len ≤ line.2 := Z.scr.2.2.2.1.2
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := Z.scr.2.2.2.2.2.2.1
  have hcp := C.at_.shape.chunk_pos
  have hen := Z.enough
  have hstop : c.stop < 2 ^ 64 := by rw [← C.pre.hi]; exact (reg m0 .rdx).isLt
  have hco := C.co.1
  have hshort : cShortM.eval E = false := by
    show ((!(low .W64 (E.regs .rbp)).ult (low .W64 (E.regs .rbx))) &&
      !(low .W64 (E.regs .rbp) == low .W64 (E.regs .rbx))) = false
    rw [low_W64, low_W64, hr, hr, Z.regs.rbp, Z.rbx, ← Bool.not_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true']
    rintro ⟨h6, h7⟩
    have h6 : decide ((BitVec.ofNat 64 x.chunk).toNat < (BitVec.ofNat 64 (8 * len)).toNat) = false := h6
    have h6 := of_decide_eq_false h6
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at h6
    rw [show x.chunk = 8 * len by omega, beq_self_eq_true] at h7
    cases h7
  have hempty : cEmptyM.eval E = false := by
    show (!(low .W64 (E.load 0 32 8)).ult (low .W64 (E.load 0 64 8))) = false
    rw [low_W64, low_W64, l32, l64]
    show (!decide ((BitVec.ofNat 64 c.start).toNat < (BitVec.ofNat 64 c.stop).toNat)) = false
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt hstop, decide_eq_true hco]
    rfl
  obtain ⟨o1, o2, o3, o4, hrs⟩ := wL_ok
  subst hE
  refine go C.at_.code wL_run hwf ⟨trivial, trivial, trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_)
    Z.pc hm ⟨?_, ?_, ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_region ho hq
    · exact rd_wr (jWr_cell hq)
  · rcases r with _ | _ | _ | r
    · cases hp
      exact jWr_stk (C.frame_stk hq)
    · exact absurd (by simp) hr
    · exact absurd (by simp) hr
    · simp at hp
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (hshort.symm.trans h1) (by decide)
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (hempty.symm.trans h1) (by decide)
  · rintro s ⟨hm', -, hpc'⟩
    have hk : Kept st.data.dmem s.data.dmem := hm'.kept_ro hwf
    have hs : SameOutside st.data.dmem s.data.dmem (InRange (fr m0 0) 248) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm' hwf o3 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact hin
    have wrote : ∀ (o : Nat) (v : Sym) (a : BitVec 64), (o, v) ∈ loopS → o + 8 ≤ 248 → v.eval _ = a →
        WordAt s.data.dmem (fr m0 o) 8 a.toNat := fun o v a hw ho ha => by
      have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm'.bytesAt_write hb0 ho (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp o1 _ hw)))
      rwa [fr_add, Nat.zero_add, ha] at h
    have keep : ∀ o, o < 248 → ¬ (15 ≤ o ∧ o < 16) → ¬ (24 ≤ o ∧ o < 32) → ¬ (104 ≤ o ∧ o < 112) →
        ¬ (56 ≤ o ∧ o < 64) → ¬ (72 ≤ o ∧ o < 80) → ¬ (96 ≤ o ∧ o < 104) →
        s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h1 h2 h3 h4 h5 h6 h7 => by
      have h := ProverX64V3Clmul.Ntt.GatheredRun.keep_byte hm' hb0 o4 h1 fun ab hab => by
        simp only [loopS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      rwa [fr_add, Nat.zero_add] at h
    refine .done _ ⟨hk, hs.mono fun q hq => jWr_stk (C.frame_stk hq), hpc', (regs_get hm' hrs List.mem_cons_self).trans
      (fr_add m0 0 8), hm'.df.trans Z.df, (regs_get hm' hrs (r := .rbx) (v := .load 0 32 8) (by simp)).trans l32,
      ⟨(regs_get hm' hrs (r := .rbp) (v := .reg .rbp) (by simp)).trans ((hr _).trans Z.regs.rbp),
        (regs_get hm' hrs (r := .r13) (v := .ptr 1 0) (by simp)).trans (ofInt_zero _).symm⟩,
      ⟨⟨fun w hw => ?_, fun j hj => ?_⟩, ?_, ⟨len, scratchF_congr Z.scr
        (fun q hq => hs q fun h => C.cell_stk hq (C.frame_stk h)) fun a ha => hk _ (Z.scr.2.2.2.2.2.2.2.1 a ha), hen⟩, ht⟩⟩
    · have hoff := bodyW_off hw
      have hat := bodyW_at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact wrote 24 (.load 2 16 8) _ (by simp [loopS]) (by decide) lp
      rcases List.mem_cons.mp hw with rfl | hw
      · exact wrote 104 (.reg .rbp) _ (by simp [loopS]) (by decide) ((hr _).trans Z.regs.rbp)
      refine (Z.frame.words w (List.mem_cons_of_mem _ hw)).of_agree fun j hj => ?_
      have hb : (w.1 + 8 ≤ 24 ∨ 32 ≤ w.1) ∧ (w.1 + 8 ≤ 104 ∨ 112 ≤ w.1) := by
        simp only [headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> simp
      rw [fr_add]
      exact keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have h := keep (240 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (Z.frame.ret j hj)
    · have e := hm'.mem 0 _ 248 hb0 15 (by decide)
      unfold memByte at e
      rw [show findWrite 0 15 wL.S2.mem = some (.lit 2, 0) from
        ProverX64V3Clmul.Runtime.wroteAt_get o2 0 (by decide), fr_add] at e
      refine e.trans ?_
      show some (Sym.byteOf (BitVec.ofNat 64 2) 0) = some 2
      decide

/-- **From the sink's return**: to the head for the next task, or to the end of the loop. -/
theorem back_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hi : c.start < i) (hi' : i ≤ c.stop)
    (hpc : st.pc = Host.addrOf (k + 227)) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (i - 1)) (hR : Regs x (reg st.data))
    (hL : Loop x m0 (cellOf D c) tk line st.data.dmem) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ ((i < c.stop ∧ AtHead k D x c m0 i tk line s) ∨
        (i = c.stop ∧ s.pc = Host.addrOf (k + 290) ∧ rspOf s.data = fr m0 8 ∧ s.data.df = false ∧
          Loop x m0 (cellOf D c) tk line s.data.dmem))) st := by
  have hstop : c.stop < 2 ^ 64 := by rw [← C.pre.hi]; exact (reg m0 .rdx).isLt
  have hrs : ∀ p ∈ [(x.out, 16)], p ∈ x.rs ∧ 0 < p.2 := fun p hp => by
    rw [List.mem_singleton] at hp
    subst hp
    simp [MsgArgs.rs]
  have hro : ∀ r, 0 < r → r ≤ [(x.out, 16)].length → r ∈ [1] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.mem_singleton]
    omega
  have hwf := C.wf_read hrs hro (vars := fun _ => 0) (ret := 0)
  have l64 : (wenv st.data [(fr m0 0, 248), (x.out, 16)] [1] (fun _ => 0) 0).load 0 64 8 = BitVec.ofNat 64 c.stop :=
    (hL.frame.load rfl (by simp [bodyW, headW, proW])).trans C.pre.stop
  have hnext : nextM.eval (wenv st.data [(fr m0 0, 248), (x.out, 16)] [1] (fun _ => 0) 0) = BitVec.ofNat 64 i := by
    show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hbx, ← BitVec.ofNat_add, show i - 1 + 1 = i by omega]
  have hlast : cLastM.eval (wenv st.data [(fr m0 0, 248), (x.out, 16)] [1] (fun _ => 0) 0) = decide (i = c.stop) := by
    show (low .W64 (nextM.eval _) == low .W64 (Env.load _ 0 64 8)) = _
    rw [low_W64, low_W64, hnext, l64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rwa [toNat_ofNat_lt (by omega), toNat_ofNat_lt hstop] at this
  have hm : Match (wenv st.data [(fr m0 0, 248), (x.out, 16)] [1] (fun _ => 0) 0) sR st.data := by
    have h : Match (wenv st.data [(fr m0 0, 248), (x.out, 16)] [1] (fun _ => 0) 0)
        (initRo [1] [248, 16] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]) st.data :=
      match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, hR.r13.trans (ofInt_zero _), trivial⟩
        trivial trivial trivial
    refine h.withKnownBytes (r := 1) (off := 8) (n := 1) (v := .lit 2) fun j hj => ?_
    obtain rfl : j = 0 := by omega
    refine (C.no_out).trans ?_
    show some (2 : UInt8) = some (Sym.byteOf (BitVec.ofNat 64 2) 0)
    decide
  obtain ⟨ok, hrg⟩ := wR_ok
  have fin : ∀ s : MachineState, Match (wenv st.data [(fr m0 0, 248), (x.out, 16)] [1] (fun _ => 0) 0) wR.S0 s.data →
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ rspOf s.data = fr m0 8 ∧
        s.data.df = false ∧ reg s.data .rbx = BitVec.ofNat 64 i ∧ Regs x (reg s.data) ∧
        Loop x m0 (cellOf D c) tk line s.data.dmem := fun s hm' => by
    obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm' hwf rfl ok
    refine ⟨u1, u2.mono fun q hq => jWr_stk (C.frame_stk hq), (regs_get hm' hrg List.mem_cons_self).trans
      (fr_add m0 0 8), hm'.df.trans hdf, (regs_get hm' hrg (r := .rbx) (v := nextM) (by simp)).trans hnext,
      ⟨(regs_get hm' hrg (r := .rbp) (v := .reg .rbp) (by simp)).trans hR.rbp,
        (regs_get hm' hrg (r := .r13) (v := .ptr 1 0) (by simp)).trans (ofInt_zero _).symm⟩,
      C.loop_keep hL u1 u2 fun o h1 h2 h3 h4 h5 h6 => ?_⟩
    have h := u4 o h2 (by omega) fun w hw => by
      rw [List.mem_singleton] at hw
      subst hw
      exact h5
    rwa [fr_add, Nat.zero_add] at h
  refine go C.at_.code wR_run hwf ⟨trivial, trivial, trivial⟩ (C.rd_read hrs) (C.wr_read hro) hpc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', ⟨h1, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := fin s hm'
    have h1 : cLastM.eval _ = true := h1
    rw [hlast, decide_eq_true_iff] at h1
    exact .done _ ⟨a1, a2, .inr ⟨h1, hpc', a3, a4, a7⟩⟩
  · rintro s ⟨hm', ⟨h1, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := fin s hm'
    have h1 : cLastM.eval _ = false := h1
    rw [hlast, decide_eq_false_iff_not] at h1
    exact .done _ ⟨a1, a2, .inl ⟨by omega, hpc', a3, a4, a5, a6, a7⟩⟩

/-! ## The head -/

/-- **From the head to the source**: the message, or the copy of its replicas. -/
theorem head_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hi : i < c.stop)
    (H : AtHead k D x c m0 i tk line st) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
        (AtSrc k D x c m0 i tk line s ∨ AtCopy k D x c m0 i tk line 0 s)) st := by
  have hsh := C.at_.shape
  have ht := hsh.task_le (C.task_lt hi)
  have hcp := hsh.chunk_pos
  have hmp := hsh.len_pos
  have hml := hsh.len_le
  have hrem := hsh.rem i
  have hrs : ∀ p ∈ [(x.a2, 8), (x.a0, 8)], p ∈ x.rs ∧ 0 < p.2 := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [MsgArgs.rs]
  have hro : ∀ r, 0 < r → r ≤ [(x.a2, 8), (x.a0, 8)].length → r ∈ [1, 2] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> simp
  have hwf := C.wf_read hrs hro (vars := divV x i) (ret := 0)
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 248), (x.a2, 8), (x.a0, 8)] [1, 2] (divV x i) 0 := ⟨_, rfl⟩
  have hr : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 248) := by rw [hE]; rfl
  have hv0 : E.vars 0 = BitVec.ofNat 64 (x.chunk * i / x.msg.length) := by rw [hE]; rfl
  have hv1 : E.vars 1 = BitVec.ofNat 64 0 := by
    rw [hE]
    show BitVec.ofNat 64 (x.chunk * i % x.msg.length) = _
    rw [hrem]
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) line.1 → E.load 0 o 8 = v := fun h => by
    rw [hE]
    exact H.loop.frame.load rfl h
  have l40 : E.load 0 40 8 = BitVec.ofNat 64 x.msg.length := fl (by simp [bodyW, headW, proW])
  have l88 : E.load 0 88 8 = x.mp := fl (by simp [bodyW, headW, proW])
  have l24 : E.load 0 24 8 = line.1 := fl (by simp [bodyW])
  have lm : E.load 1 0 8 = BitVec.ofNat 64 x.msg.length := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a2) (r := 8) (by simp [MsgArgs.rs]) C.at_.words.block
      (by decide))
  have lc : E.load 2 0 8 = BitVec.ofNat 64 x.chunk := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a0) (r := 8) (by simp [MsgArgs.rs]) C.at_.words.task
      (by decide))
  have hm : Match E sH st.data := by
    have a1 : E.load 0 168 8 = x.a2 := fl (by simp [bodyW, headW, proW])
    have a2 : E.load 0 160 8 = x.a0 := fl (by simp [bodyW, headW, proW])
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨H.rsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
      ⟨a1.trans (ofInt_zero _), a2.trans (ofInt_zero _), trivial⟩
  have hstart : startM.eval E = BitVec.ofNat 64 (x.chunk * i) := by
    show BinOp.apply .mul .W64 (E.load 2 0 8) (E.regs .rbx) = _
    rw [lc, hr, H.rbx, ProverX64V3Clmul.Trace.mul_apply]
  have tc : (BitVec.ofNat 64 x.chunk).toNat = x.chunk := toNat_ofNat_lt (by omega)
  have tm : (BitVec.ofNat 64 x.msg.length).toNat = x.msg.length := toNat_ofNat_lt (by omega)
  have ts : (BitVec.ofNat 64 (x.chunk * i)).toNat = x.chunk * i := toNat_ofNat_lt (by omega)
  have hlt : (BitVec.ofNat 64 x.chunk).ult (BitVec.ofNat 64 x.msg.length) = decide (x.chunk < x.msg.length) := by
    show decide ((BitVec.ofNat 64 x.chunk).toNat < (BitVec.ofNat 64 x.msg.length).toNat) = _
    rw [tc, tm]
  have heq : (BitVec.ofNat 64 x.chunk == BitVec.ofNat 64 x.msg.length) = decide (x.chunk = x.msg.length) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rwa [tc, tm] at this
  have hone : cOneM.eval E = decide (x.chunk ≤ x.msg.length) := by
    show ((low .W64 (E.load 2 0 8)).ult (low .W64 (E.load 1 0 8)) ||
      (low .W64 (E.load 2 0 8) == low .W64 (E.load 1 0 8))) = _
    rw [low_W64, low_W64, lc, lm, hlt, heq, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hmany : cManyM.eval E = !decide (x.chunk ≤ x.msg.length) := by
    show ((!(low .W64 (E.load 2 0 8)).ult (low .W64 (E.load 1 0 8))) &&
      !(low .W64 (E.load 2 0 8) == low .W64 (E.load 1 0 8))) = _
    rw [low_W64, low_W64, lc, lm, hlt, heq, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have hzero : cZeroM.eval E = false := by
    show (low .W64 (BinOp.apply .and .W64 (E.load 1 0 8) (E.load 1 0 8)) == low .W64 (BitVec.ofNat 64 0)) = false
    rw [lm]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    refine beq_eq_false_iff_ne.mpr fun e => ?_
    have := congrArg BitVec.toNat e
    rw [tm] at this
    exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hmp)
  have hnow : cNoWordsM.eval E = false := by
    show (low .W64 (BinOp.apply .and .W64 (E.regs .rbp) (E.regs .rbp)) == low .W64 (BitVec.ofNat 64 0)) = false
    rw [hr, H.regs.rbp]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    refine beq_eq_false_iff_ne.mpr fun e => ?_
    have := congrArg BitVec.toNat e
    rw [tc] at this
    exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hcp)
  have hoff : cOffM.eval E = false := by
    show (low .W64 (E.load 0 40 8)).ult (low .W64 (E.vars 1)) = false
    rw [low_W64, low_W64, hv1]
    exact decide_eq_false (Nat.not_lt_zero _)
  have hrest : restM.eval E = BitVec.ofNat 64 x.msg.length := by
    show BinOp.apply .sub .W64 (E.load 0 40 8) (E.vars 1) = _
    rw [l40, hv1, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (Nat.zero_le _) (by omega), Nat.sub_zero]
  have hpast : x.chunk ≤ x.msg.length → cPastM.eval E = false := fun h => by
    show ((!(low .W64 (E.load 2 0 8)).ult (low .W64 (restM.eval E))) &&
      !(low .W64 (E.load 2 0 8) == low .W64 (restM.eval E))) = false
    rw [low_W64, low_W64, lc, hrest, hlt, heq, decide_eq_true (show x.chunk = x.msg.length by omega)]
    simp
  have hsrc : srcM.eval E = x.mp := by
    show BinOp.apply .add .W64 (E.load 0 88 8) (BinOp.apply .mul .W64 (E.vars 1) (BitVec.ofNat 64 8)) = _
    rw [l88, hv1, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply]
    exact BitVec.add_zero _
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hp8 : (Sym.ptr 0 8).eval E = fr m0 8 := by rw [hE]; exact fr_add m0 0 8
  -- the two ends, for either division
  have one : ∀ {S : SState} {s : MachineState}, Match E S s.data → s.pc = Host.addrOf (k + 196) →
      x.chunk ≤ x.msg.length → slotsOk 248 0 [] S = true → regsOk [(.rsp, .ptr 0 8), (.rbx, .reg .rbx),
        (.rbp, .reg .rbp), (.r13, .reg .r13), (.r15, .load 2 0 8), (.rcx, srcM)] S = true →
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
        (AtSrc k D x c m0 i tk line s ∨ AtCopy k D x c m0 i tk line 0 s) := fun {S s} hm' hpc h1 ok hrg => by
    obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm' (by rw [hE]; exact hwf) hb0 ok
    rw [hE0] at u1 u2 u4
    refine ⟨u1, u2.mono fun q hq => jWr_stk (C.frame_stk hq), .inl ⟨hpc, (regs_get hm' hrg List.mem_cons_self).trans hp8,
      hm'.df.trans (hdE.trans H.df), (regs_get hm' hrg (r := .rbx) (v := .reg .rbx) (by simp)).trans ((hr _).trans H.rbx),
      (regs_get hm' hrg (r := .r15) (v := .load 2 0 8) (by simp)).trans lc,
      ⟨(regs_get hm' hrg (r := .rbp) (v := .reg .rbp) (by simp)).trans ((hr _).trans H.regs.rbp),
        (regs_get hm' hrg (r := .r13) (v := .reg .r13) (by simp)).trans ((hr _).trans H.regs.r13)⟩,
      C.loop_keep H.loop u1 u2 fun o h1 h2 h3 h4 h5 h6 => ?_,
      .inl ⟨(hsh.one h1).1, (regs_get hm' hrg (r := .rcx) (v := srcM) (by simp)).trans hsrc⟩⟩⟩
    have h := u4 o h2 (by omega) fun w hw => absurd hw List.not_mem_nil
    rwa [fr_add, Nat.zero_add] at h
  have many : ∀ {S : SState} {s : MachineState}, Match E S s.data → s.pc = Host.addrOf (k + 158) →
      slotsOk 248 0 [(32, .reg .rbx)] S = true → regsOk [(.rsp, .ptr 0 8), (.rbp, .reg .rbp),
        (.r13, .load 0 24 8), (.r14, .load 1 0 8), (.r15, .load 2 0 8)] S = true →
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
        (AtSrc k D x c m0 i tk line s ∨ AtCopy k D x c m0 i tk line 0 s) := fun {S s} hm' hpc ok hrg => by
    obtain ⟨u1, u2, u3, u4⟩ := slots_leaf hm' (by rw [hE]; exact hwf) hb0 ok
    rw [hE0] at u1 u2 u4
    refine ⟨u1, u2.mono fun q hq => jWr_stk (C.frame_stk hq), .inr ⟨hpc, (regs_get hm' hrg List.mem_cons_self).trans hp8,
      hm'.df.trans (hdE.trans H.df), ((regs_get hm' hrg (r := .r13) (v := .load 0 24 8) (by simp)).trans l24).trans ?_,
      ((regs_get hm' hrg (r := .rbp) (v := .reg .rbp) (by simp)).trans ((hr _).trans H.regs.rbp)).trans ?_,
      (regs_get hm' hrg (r := .r14) (v := .load 1 0 8) (by simp)).trans lm,
      (regs_get hm' hrg (r := .r15) (v := .load 2 0 8) (by simp)).trans lc, ?_,
      C.loop_keep H.loop u1 u2 fun o h1 h2 h3 h4 h5 h6 => ?_, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩⟩
    · rw [Nat.zero_mul, Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · rw [Nat.zero_mul, Nat.sub_zero]
    · have h := u3 (32, .reg .rbx) (by simp) (by decide)
      rwa [fr_add, Nat.zero_add, show (Sym.reg .rbx).eval E = BitVec.ofNat 64 i from (hr _).trans H.rbx] at h
    · have h := u4 o h2 (by omega) fun w hw => by
        rw [List.mem_singleton] at hw
        subst hw
        exact h3
      rwa [fr_add, Nat.zero_add] at h
  have hRd := C.rd_read hrs
  have hWr := C.wr_read hro
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := wH_ok
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := wOne_ok
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := wMany_ok
  subst hE
  refine go C.at_.code wH_run hwf ⟨trivial, trivial, trivial, trivial⟩ hRd hWr H.pc hm ⟨?_, ?_, ?_, trivial⟩
  · -- the message has words
    rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (hzero.symm.trans h1) (by decide)
  · -- the 32-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, ⟨hs, -⟩, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs : (low .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (startM.eval _) (Env.load _ 1 0 8))
      (BitVec.ofNat 64 32)) == low .W64 (BitVec.ofNat 64 0)) = true := hs
    have h32 : x.chunk * i < 2 ^ 32 ∧ x.msg.length < 2 ^ 32 := by
      rw [hstart, lm] at hs
      have hsc : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
      simp only [BinOp.apply, low_W64, ext_W64, hsc, beq_iff_eq] at hs
      have := congrArg BitVec.toNat hs
      change ((BitVec.ofNat 64 (x.chunk * i) ||| BitVec.ofNat 64 x.msg.length) >>> 32).toNat = (0#64).toNat at this
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, ts, tm, Nat.shiftRight_eq_div_pow] at this
      have h1 : x.chunk * i ≤ x.chunk * i ||| x.msg.length := Nat.left_le_or
      have h2 : x.msg.length ≤ x.chunk * i ||| x.msg.length := by rw [Nat.or_comm]; exact Nat.left_le_or
      simp at this
      omega
    have h14 : m1.regs.get64 .r14 = BitVec.ofNat 64 x.msg.length := (hm1.regs _ _ a2).trans lm
    have hax : m1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 (x.chunk * i)) :=
      (hm1.regs _ _ a1).trans (by
        show UnOp.apply .trunc .W32 (startM.eval _) = _
        rw [hstart])
    have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv => by
      rw [toNat_low, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    have hlowt : (low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (x.chunk * i)))).toNat = x.chunk * i := by
      simp only [UnOp.apply]
      rw [toNat_low, toNat_ext, toNat_low, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inl rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code code_181) hm1
      (by rw [hm1.regs _ _ a3]; rfl) (by
        rw [h14]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [hlow _ h32.2] at this
        exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hmp))
      (by
        show divV x i 0 = _
        rw [divV, ite_eq_left rfl, udivW, hax, h14, hlowt, hlow _ h32.2])
      (by
        show divV x i 1 = _
        rw [divV, ite_eq_right (by decide), umodW, hax, h14, hlowt, hlow _ h32.2])) fun st2 ⟨hpc2, hm2⟩ => ?_
    refine go C.at_.code w32_run hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hRd hWr hpc2 hm2
      ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hnow.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (many hm' hpc' d3 d4)
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hoff.symm.trans h1) (by decide)
    · rintro s ⟨-, ⟨h1, -, h2, -⟩, -⟩
      have h2 := hmany.symm.trans h2
      rw [Bool.not_eq_false', decide_eq_true_iff] at h2
      exact absurd ((hpast h2).symm.trans h1) (by decide)
    · rintro s ⟨hm', ⟨-, -, h2, -⟩, hpc'⟩
      have h2 := hmany.symm.trans h2
      rw [Bool.not_eq_false', decide_eq_true_iff] at h2
      exact .done _ (one hm' hpc' h2 c3 c4)
  · -- the 64-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, -, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have h14 : m1.regs.get64 .r14 = BitVec.ofNat 64 x.msg.length := (hm1.regs _ _ b2).trans lm
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 (x.chunk * i) := (hm1.regs _ _ b1).trans hstart
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inr rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code code_149) hm1
      (by rw [hm1.regs _ _ b3]; rfl) (by
        rw [h14, low_W64]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [tm] at this
        exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hmp))
      (by
        show divV x i 0 = _
        rw [divV, ite_eq_left rfl, udivW, hax, h14, low_W64, low_W64, tm, ts])
      (by
        show divV x i 1 = _
        rw [divV, ite_eq_right (by decide), umodW, hax, h14, low_W64, low_W64, tm, ts])) fun st2 ⟨hpc2, hm2⟩ => ?_
    refine go C.at_.code w64_run hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hRd hWr hpc2 hm2
      ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hoff.symm.trans h1) (by decide)
    · rintro s ⟨-, ⟨h1, -, h2, -⟩, -⟩
      have h2 := hone.symm.trans h2
      rw [decide_eq_true_iff] at h2
      exact absurd ((hpast h2).symm.trans h1) (by decide)
    · rintro s ⟨hm', ⟨-, -, h2, -⟩, hpc'⟩
      have h2 := hone.symm.trans h2
      rw [decide_eq_true_iff] at h2
      exact .done _ (one hm' hpc' h2 c1 c2)
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hnow.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (many hm' hpc' d1 d2)

end

end

#guard_axioms loop_run
#guard_axioms back_run
#guard_axioms head_run

end ProverX64V3Clmul.Ntt.DeepMsg
