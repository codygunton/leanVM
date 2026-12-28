module

public import ProverAsm.Witness.X64.FromCommitted.Tasks
public import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Heavy

/-!
# `from_committed`: after the tasks

`Ran c σ1 l2 …`: what the tasks do from a state before them (`AtTasks`), by the pool's dispatch or in the caller itself: a step of the runtime
that dispatches, no new block, memory changed only in what a dispatch may write, the extent and `16` bytes of the frame; the extent holds
the model's bytes. `AtTail c σ2 l2 ext sv s`: the state at directive `331`. `AtTasks.after`: the first gives the second.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- The extent's bytes after the tasks, `d` the memory before them. -/
def Fn.extByte (c : Fn) (ext : BitVec 64) (d : DataMem) (q : BitVec 64) : UInt8 :=
  fromCommittedVal (2 ^ c.sh.nLog) c.w ext (decodeCommitted (reg c.m .r8) (25 * 2 ^ c.sh.nLog) d) q

/-- **The tasks' effect** from `s` to `e`, the runtime from `σ1` to `σ2`, the workers' lines after them `l2`, `S1` bytes of stack used. -/
structure Ran (c : Fn) (σ1 σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (S1 : Nat) (ext : BitVec 64) (s e : MachineData) : Prop where
  rt : DispatchRt c.rt σ1 σ2 c.pool c.wp c.cell c.T c.sc [] l2 s e
  new : NewLiveIn σ1 σ2 c.T c.sc.lines l2 []
  kept : KeptOff (RtMem σ1 c.T c.sc.lines s.dmem) s.dmem e.dmem
  hole : HoleKept s e
  same : SameOutside s.dmem e.dmem (fun q ↦ DispatchMem S1 σ1 c.pool c.wp c.T c.sc s q ∨ (0 < c.w ∧ InRange ext (2560000 * c.w) q) ∨
    InRange (c.fr + 24#64) 16 q)
  vals : ∀ q, 0 < c.w → InRange ext (2560000 * c.w) q → e.dmem.get? q = some (c.extByte ext s.dmem q)
  rsp : rspOf e = rspOf s
  r15 : e.regs.get64 .r15 = s.regs.get64 .r15
  df : e.df = false

/-- **At directive `331`.** -/
structure AtTail (c : Fn) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (ext sv : BitVec 64) (s : MachineData) : Prop where
  past : Past c σ2 l2 s (InRange c.it 1)
  new : NewLiveIn c.σ σ2 c.T c.sc.lines l2 (c.blocks ext sv)
  live : ∀ b ∈ c.blocks ext sv, b ∈ σ2.live ∧ b ∉ c.σ.live ∧ ∀ i < c.T, b ≠ lineBlock (l2 i)
  rsp : rspOf s = c.fr + 8#64
  r15 : s.regs.get64 .r15 = BitVec.ofNat 64 c.w
  df : s.df = false
  itOne : WordAt s.dmem c.it 1 1
  words : ∀ q ∈ c.words ext sv, WordAt s.dmem (c.fr + BitVec.ofNat 64 q.1) 8 q.2.toNat
  extOk : ext ≠ 0 ∧ ext.toNat % 8 = 0
  vals : ∀ q, 0 < c.w → InRange ext (2560000 * c.w) q → s.dmem.get? q = some (c.extByte ext c.m.dmem q)

end

public section

variable [Kraken.Labels] {c : Fn} {σ1 σ2 : RtState} {l l2 : Nat → BitVec 64 × Nat} {ext sv : BitVec 64} {s e : MachineData} {S1 : Nat}

omit [Kraken.Labels] in
/-- The function's stack, byte by byte. -/
theorem Fn.stk_iff (h : StackOk c.m c.S) (h224 : 224 ≤ c.S) {q : BitVec 64} :
    c.fr.toNat + 224 = (rspOf c.m).toNat ∧ (rspOf c.m).toNat + 8 ≤ 2 ^ 64 ∧
      (scratchRet c.m c.S q ↔ (rspOf c.m).toNat ≤ q.toNat + c.S ∧ q.toNat < (rspOf c.m).toNat + 8) ∧
      (scratch c.m c.S q ↔ (rspOf c.m).toNat ≤ q.toNat + c.S ∧ q.toNat < (rspOf c.m).toNat) := by
  unfold StackOk at h
  have e1 : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨?_, by omega, ?_, ?_⟩
  · unfold Fn.fr
    rw [BitVec.toNat_sub, show (224#64 : BitVec 64).toNat = 224 from rfl]; omega
  · unfold scratchRet
    rw [Sym.inRange_iff (by rw [e1]; omega), e1]; omega
  · unfold scratch
    rw [Sym.inRange_iff (by rw [e1]; omega), e1]; omega

/-- Two blocks live together at `σ1`, one of the function's and one of the entry's, are not the same. -/
theorem AtTasks.fresh (h : AtTasks c σ1 ext sv s) {b : BitVec 64 × Nat} (hb : b ∈ c.blocks ext sv) : b ∉ c.σ.live := fun hn ↦ by
  have hla := h.past.rt.1.2.1
  have hp := hla.2.1
  unfold LiveDisjoint at hp
  rw [h.live, List.pairwise_append] at hp
  have ha := hp.2.2 b hb b hn
  have hpos := (hla.2.2 b (h.live ▸ List.mem_append_left _ hb)).2.2.2.2.1
  unfold Apart at ha
  omega

/-- What a write off the workers' memory leaves: `IN_TASK`, the committed column, the frame's words. -/
theorem AtTasks.ext_mem (h : AtTasks c σ1 ext sv s) (hw : 0 < c.w) {q : BitVec 64} (hq : InRange ext (2560000 * c.w) q) : c.Disp q := by
  have hb : (ext, 2560000 * c.w) ∈ c.blocks ext sv := by simp [Fn.blocks, hw]
  exact rtMem_disp (h.past.new (h.live ▸ List.mem_append_left _ hb) (.inl (h.fresh hb)) hq)

/-- The committed column's bytes that the tasks read. -/
theorem Fn.Pre.col_le (hc : c.Pre) : 8 * (25 * 2 ^ c.sh.nLog) ≤ 2 ^ 64 := by
  have h1 := hc.noWrap Fn.Pre.col_mem
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h25, -⟩ := hc
  have h2 : 25 * 2 ^ c.sh.nLog ≤ c.col.size := h25
  unfold NoWrap at h1
  simp only at h1
  omega

/-- They are data memory at the entry. -/
theorem Fn.Pre.col_mapped (hc : c.Pre) : Mapped c.m.dmem (NativeRustcX64.reg c.m .r8) (8 * c.col.size) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hk, -⟩ := hc
  intro i hi
  rw [hk.2 i (by rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_K, Array.length_toList]; exact hi)]
  rfl

/-- **The head keeps them.** -/
theorem AtTasks.column (h : AtTasks c σ1 ext sv s) (hc : c.Pre) {p : BitVec 64} (hp : InRange (reg c.m .r8) (8 * (25 * 2 ^ c.sh.nLog)) p) :
    s.dmem.get? p = c.m.dmem.get? p := by
  have h25 : 25 * 2 ^ c.sh.nLog ≤ c.col.size := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h25, -⟩ := hc
    exact h25
  have hp' : InRange (reg c.m .r8) (8 * c.col.size) p := by unfold InRange at *; omega
  have h2 : 0 < 2 ^ c.sh.nLog := Nat.two_pow_pos _
  refine h.past.same p fun hx ↦ ?_
  rcases hx with (hx | hx) | hx
  · exact (hc.reg Fn.Pre.col_mem hp').1 (by unfold scratch scratchRet InRange at *; omega)
  · exact hc.rs_disp Fn.Pre.col_mem hp' (LocalJob.mapped_at hc.col_mapped hp') hx
  · exact not_both_of_apart (hc.itApart Fn.Pre.col_mem (by show 1 < 8 * c.col.size; omega)) (hc.noWrap Fn.Pre.it_mem)
      (hc.noWrap Fn.Pre.col_mem) hx hp'

/-- **After the tasks.** -/
theorem AtTasks.after (hc : c.Pre) (hS : S1 + 224 ≤ c.S) (h : AtTasks c σ1 ext sv s) (r : Ran c σ1 σ2 l2 S1 ext s e) :
    AtTail c σ2 l2 ext sv e := by
  have hst := hc.2.2.1.1
  have hsk := fun q ↦ Fn.stk_iff hst (q := q) (by omega)
  have hf := (hsk 0).1
  have hf2 := (hsk 0).2.1
  have efr : (c.fr + 8#64).toNat = c.fr.toNat + 8 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
  have hlow := hst.1
  have es : (rspOf s - BitVec.ofNat 64 S1).toNat = c.fr.toNat + 8 - S1 := by
    rw [h.rsp, BitVec.toNat_sub, BitVec.toNat_ofNat, efr]; omega
  have sc1 : ∀ q, scratch s S1 q → (rspOf c.m).toNat ≤ q.toNat + c.S ∧ q.toNat < c.fr.toNat + 8 := fun q hq ↦ by
    unfold scratch at hq
    rw [Sym.inRange_iff (by rw [es]; omega), es] at hq
    omega
  have e24 : (c.fr + 24#64).toNat = c.fr.toNat + 24 := by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl]; omega
  have sc2 : ∀ q, InRange (c.fr + 24#64) 16 q → c.fr.toNat + 24 ≤ q.toNat ∧ q.toNat < c.fr.toNat + 40 := fun q hq ↦ by
    rw [Sym.inRange_iff (by rw [e24]; omega), e24] at hq
    omega
  -- a byte that the tasks keep
  have keep : ∀ q, ¬ c.Disp q → ¬ scratch s S1 q → ¬ InRange (c.fr + 24#64) 16 q → e.dmem.get? q = s.dmem.get? q := fun q h1 h2 h3 ↦
    r.same q fun hx ↦ by
      rcases hx with hx | ⟨hw, hx⟩ | hx
      · exact (h.past.disp (l := c.sc.lines) hx).elim h2 h1
      · exact h1 (h.ext_mem hw hx)
      · exact h3 hx
  -- no old line is one of the function's blocks
  have noLine : ∀ b ∈ c.blocks ext sv, ¬ ∃ i, i ∈ List.range c.T ∧ lineBlock (c.sc.lines i) = b := by
    rintro b hb ⟨i, hi, rfl⟩
    have hi := List.mem_range.mp hi
    have hpos := (h.past.rt.1.2.1.2.2 _ (h.live ▸ List.mem_append_left _ hb)).2.2.2.2.1
    refine h.fresh hb ((hc.poolReady.1.2.2.2.1 i hi).2.1 ?_)
    unfold lineBlock lineBytes at hpos
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
  have offStk : ∀ q, ¬ scratchRet c.m c.S q → ¬ scratch s S1 q ∧ ¬ InRange (c.fr + 24#64) 16 q := fun q hn ↦
    ⟨fun hx ↦ hn ((hsk q).2.2.1.2 (by have := sc1 q hx; omega)), fun hx ↦ hn ((hsk q).2.2.1.2 (by have := sc2 q hx; omega))⟩
  have P0 : RtAt c.rt c.σ c.m.dmem := ⟨hc.2.2.1.2.1, hc.2.2.1.2.2.1, hc.2.2.1.2.2.2.2.1⟩
  have hP := (h.past.mono (Y := fun q ↦ InRange c.it 1 q ∨ scratch c.m c.S q ∨ (0 < c.w ∧ InRange ext (2560000 * c.w) q)) fun _ h ↦ .inl h).dispatch P0 hc.poolReady (l := c.sc.lines)
    (S1 := S1) r.rt r.kept r.hole (fun q hq ↦ (hsk q).2.2.2.2 (by have := sc1 q hq; omega)) ?_
  · refine ⟨⟨hP.rt, hP.kept, hP.hole, fun q hq ↦ hP.same q fun hx ↦ hq ?_⟩, ?_, ?_, r.rsp.trans h.rsp, r.r15.trans h.r15, r.df, ?_, ?_, h.extOk, ?_⟩
    · rcases hx with hx | hx | hx | ⟨hw, hx⟩
      · exact .inl hx
      · exact .inr hx
      · exact .inl (.inl hx)
      · exact .inl (.inr (h.ext_mem hw hx))
    · -- no other new block
      intro b hb hn
      by_cases hb1 : b ∈ σ1.live ∧ ¬ ∃ i < c.T, b = lineBlock (c.sc.lines i)
      · rw [h.live] at hb1
        refine .inl ((List.mem_append.mp hb1.1).resolve_right fun hx ↦ ?_)
        exact hn.elim (fun h ↦ h hx) hb1.2
      · refine (r.new b hb ?_).imp_left fun h ↦ (nomatch h)
        by_cases hx : b ∈ σ1.live
        · exact .inr (Classical.byContradiction fun hy ↦ hb1 ⟨hx, hy⟩)
        · exact .inl hx
    · intro b hb
      refine ⟨r.rt.2.1 b (h.live ▸ List.mem_append_left _ hb) (fun hl ↦ ?_) List.not_mem_nil, h.fresh hb, fun i hi e' ↦ ?_⟩
      · exact noLine b hb (List.mem_map.mp hl)
      -- no new line is one of the function's blocks
      have hm := h.live ▸ List.mem_append_left c.σ.live hb
      have hla := h.past.rt.1.2.1
      have hpos := (hla.2.2 _ hm).2.2.2.2.1
      have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := Tramp.Run.inRange_add hpos
      rcases r.rt.2.2.2.2.1 i hi _ (by rw [← e']; exact hin) with (hx | hx | ⟨j, hj, hx⟩) | ⟨_, hx, _⟩
      · exact hla.1 b hm 0 hpos hx
      · exact some_none ((hla.2.2 b hm).1 0 hpos) hx
      · have hj' : 0 < (c.sc.lines j).2 := by
          unfold InRange at hx
          have hx : 0 < (lineBlock (c.sc.lines j)).2 := by omega
          unfold lineBlock lineBytes at hx
          exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
        exact live_not_both hla hm ((h.past.rt.2.2.1.1.2.2.2.1 j hj).2.1 hj')
          (fun e ↦ noLine b hb ⟨j, List.mem_range.mpr hj, e.symm⟩) hin hx
      · cases hx
    · -- `IN_TASK`
      refine h.itOne.of_agree fun i hi ↦ ?_
      have hr := hc.reg Fn.Pre.it_mem (Tramp.Run.inRange_add hi)
      have hm : (c.m.dmem.get? (c.it + BitVec.ofNat 64 i)).isSome := by
        have hit : Mapped c.m.dmem c.it 1 := by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hitz, -⟩ := hc
          exact hitz.1
        exact hit i hi
      obtain ⟨o1, o2⟩ := offStk _ hr.1
      exact keep _ (hc.rs_disp Fn.Pre.it_mem (Tramp.Run.inRange_add hi) hm) o1 o2
    · -- the frame's words
      intro q hq
      have ho : (8 ≤ q.1 ∧ q.1 + 8 ≤ 24) ∨ (40 ≤ q.1 ∧ q.1 + 8 ≤ 232) := by
        simp only [Fn.words, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> simp
      refine (h.words q hq).of_agree fun i hi ↦ ?_
      have ea : (c.fr + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i).toNat = c.fr.toNat + q.1 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      refine keep _ (hc.stk_disp ((hsk _).2.2.1.2 (by rw [ea]; omega))) (fun hx ↦ ?_) fun hx ↦ ?_
      · have := sc1 _ hx; rw [ea] at this; omega
      · have := sc2 _ hx; rw [ea] at this; omega
    · -- the extent
      intro q hw hq
      rw [r.vals q hw hq]
      unfold Fn.extByte
      have hcl : ∀ p, InRange (NativeRustcX64.reg c.m .r8) (8 * (25 * 2 ^ c.sh.nLog)) p → s.dmem.get? p = c.m.dmem.get? p := fun p hp ↦ h.column hc hp
      rw [decodeCommitted_congr _ (hc.col_le) _ _ hcl]
  · intro q hq
    refine r.same q fun hx ↦ hq ?_
    rcases hx with hx | ⟨hw, hx⟩ | hx
    · exact .inl hx
    · exact .inr (.inr (.inr ⟨hw, hx⟩))
    · exact .inr (.inr (.inl ((hsk q).2.2.2.2 (by have := sc2 q hx; omega))))

end

end ProverAsm.Witness.X64.FromCommitted
