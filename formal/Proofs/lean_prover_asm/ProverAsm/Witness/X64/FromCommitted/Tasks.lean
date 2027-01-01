module

public import ProverAsm.Witness.X64.FromCommitted.Past
public import ProverAsm.Witness.X64.FromCommitted.Head.Spec
import ProverAsm.Heavy

/-!
# `from_committed`: before the tasks

`AtTasks c σ1 ext sv s`: the state `s` of the call `c` at directive `213`, before the pool's dispatch, and at `323`, before the caller runs
the tasks: the point against the entry (`Past`), the function's blocks (the extent at `ext`, the slots' buffer at `sv`), the frame's words
and the slots. `head_tasks`: the head's two ends are such states.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Witness.X64.FromCommitted.Head (Slots)

@[expose] public section

section
variable [Kraken.Labels]

/-- The frame's region: `8` bytes below RSP. -/
def Fn.fr (c : Fn) : BitVec 64 := rspOf c.m - 224#64

/-- The blocks that hold an input. -/
def Fn.w (c : Fn) : Nat := (c.inst + 511) / 512

/-- The extent's and the slots' blocks. -/
def Fn.blocks (c : Fn) (ext sv : BitVec 64) : List (BitVec 64 × Nat) :=
  (if 0 < c.w then [(sv, 16 * c.w)] else []) ++ if 0 < c.w then [(ext, 2560000 * c.w)] else []

/-- The frame's words before the tasks, by their offset in the frame's region: the return address and the pushed registers; `IN_TASK`'s
address, the extent, the shape, the result; the job's environment. -/
def Fn.words (c : Fn) (ext sv : BitVec 64) : List (Nat × BitVec 64) :=
  [(224, word c.m.dmem (rspOf c.m)), (176, c.m.regs.get64 .rbx), (184, c.m.regs.get64 .r12), (192, c.m.regs.get64 .r13),
    (200, c.m.regs.get64 .r14), (208, c.m.regs.get64 .r15), (216, c.m.regs.get64 .rbp), (8, c.it),
    (16, BitVec.ofNat 64 (320000 * c.w)), (40, ext), (72, BitVec.ofNat 64 c.sh.nLog), (80, BitVec.ofNat 64 c.sh.depth),
    (160, reg c.m .rdi), (168, BitVec.ofNat 64 (2 ^ c.sh.nLog)), (88, reg c.m .r8), (96, BitVec.ofNat 64 c.col.size),
    (104, c.fr + 168#64), (112, c.fr + 80#64), (120, c.fr + 136#64), (128, c.fr + 88#64), (136, BitVec.ofNat 64 c.w), (144, sv),
    (152, BitVec.ofNat 64 c.w)]

/-- **Before the tasks.** -/
structure AtTasks (c : Fn) (σ1 : RtState) (ext sv : BitVec 64) (s : MachineData) : Prop where
  past : Past c σ1 c.sc.lines s (InRange c.it 1)
  live : σ1.live = c.blocks ext sv ++ c.σ.live
  /-- What the pool uses is as at the entry: the function did not dispatch yet. -/
  pool : ∀ q, PoolByte c.T c.pool c.wp c.cell c.sc c.m.dmem q → s.dmem.get? q = c.m.dmem.get? q
  rsp : rspOf s = c.fr + 8#64
  rbp : s.regs.get64 .rbp = BitVec.ofNat 64 c.inst
  r12 : s.regs.get64 .r12 = BitVec.ofNat 64 9223372036854775808
  r15 : s.regs.get64 .r15 = BitVec.ofNat 64 c.w
  df : s.df = false
  itOne : WordAt s.dmem c.it 1 1
  words : ∀ q ∈ c.words ext sv, WordAt s.dmem (c.fr + BitVec.ofNat 64 q.1) 8 q.2.toNat
  slots : Slots s.dmem sv ext c.w c.w
  extOk : ext ≠ 0 ∧ ext.toNat % 8 = 0

end

end

public section

variable [Kraken.Labels] {c : Fn}

/-- **A byte that a dispatch reads and keeps** is data memory, off the stack, none of the runtime's and not in `IN_TASK`. -/
theorem Fn.Pre.poolByte (h : c.Pre) {q : BitVec 64} (hq : PoolByte c.T c.pool c.wp c.cell c.sc c.m.dmem q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ (c.m.dmem.get? q).isSome ∧ ¬ InRegions c.rs q := by
  have hP := h.poolReady
  have rd : DispatchReads c.pool c.wp c.T c.cell c.m.dmem q → ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ (c.m.dmem.get? q).isSome ∧
      ¬ InRegions c.rs q := fun hx ↦ by
    obtain ⟨h1, h2, -, -, h5⟩ := h.reads (.inl hx)
    exact ⟨h1, h2, PoolReady.reads_mapped hP (.inl hx), h5⟩
  rcases hq with hq | hq | ⟨i, hi, hq⟩ | ⟨i, -, hi, hq⟩
  · exact rd (.inl hq)
  · rcases hq with hq | hq | ⟨hT, hq⟩
    · rcases hq with hq | hq | hq
      · exact rd (.inr (.inl hq))
      · exact rd (.inr (.inr (.inl hq)))
      · exact rd (.inr (.inr (.inr (.inl hq))))
    · exact rd (.inr (.inr (.inr (.inr hq))))
    · refine rd (.inl ⟨hT, .inr (.inl ?_)⟩)
      have : workerBytes ≤ workerBytes * c.T := Nat.le_mul_of_pos_right _ (by omega)
      unfold InRange at *
      omega
  · obtain ⟨k1, -, -, k4, -⟩ := hP.1.2.2.2.1 i hi
    have hr : InRegions (c.sc.regions c.T) q :=
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, -, -, -, hSO, -⟩ := h
    exact ⟨hSO q hr, (k4 q hq).1, LocalJob.mapped_at k1.2.2.2.2.2.2.2.2.1 hq, hS q hr⟩
  · -- a worker's `WORKER_ID` (`WorkerMem`)
    obtain ⟨h1, h2, -, -, h5⟩ := h.reads (.inr (.inl ⟨i, hi, .inr hq⟩))
    exact ⟨h1, h2, (PoolReady.tlsByte hP hi (.inr (.inl hq))).1, h5⟩

/-- **No byte of the hole is data memory** before the tasks. -/
theorem AtTasks.holeUnmapped {σ1 : RtState} {ext sv : BitVec 64} {s : MachineData} (h : AtTasks c σ1 ext sv s) (hc : c.Pre) : HoleUnmapped s.dmem :=
  fun q hq ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hu⟩ := hc
    exact h.past.hole q hq (hu q hq)

end

public section

variable [Host] {c : Fn} {k : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **The head's ends are states before the tasks.** -/
theorem head_tasks (h : c.Pre) (hy : Head.Ok c.head) {i ret : Nat}
    (hA : At2 k c.m 224 c.head.x.Out (Head.Hx c.head) (Head.ends i ret) (Head.PEnd c.head) g st (rtRel c.head.x.own)) :
    ∃ σ1, AtTasks c σ1 (g 33) (g 34) st.data := by
  obtain ⟨⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, h40, -, hrt, hsl⟩, h42⟩ := hA.p
  obtain ⟨σ1, r1, -, r3, r4, r5, r6, r7⟩ := hrt
  have hk : ∀ q, ¬ c.head.x.own q → (c.m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome := hA.kept.off
  have own0 : ∀ {q}, c.head.x.own q → c.σ.own q := fun ho ↦ ho.elim id fun hx ↦ absurd hx (Nat.not_lt_zero _)
  have hlive : σ1.live = c.blocks (g 33) (g 34) ++ c.σ.live := r3
  have bs : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, ((Head.ends i ret).regions g)[r]? = some (b, n) →
      ((Head.ends i ret).envAt k g st.data).base r = b := fun h ↦ Env.base_eq (env := (Head.ends i ret).envAt k g st.data) h
  have e0 : ((Head.ends i ret).envAt k g st.data).base 0 = c.fr := (bs (n := 232) rfl).trans hB.1
  have e10 : ((Head.ends i ret).envAt k g st.data).base 10 = c.it := (bs (n := 1) rfl).trans hB.2.2
  -- what the head wrote
  have fr : SameOutside c.m.dmem st.data.dmem
      (fun q ↦ scratch c.m c.S q ∨ InRange c.it 1 q ∨ c.σ.own q ∨ (c.m.dmem.get? q).isNone) := hA.frame.mono fun q hq ↦ by
    rcases hq with hq | (hq | hq) | hq | hq
    · obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
      have hp' : p ∈ [(0, 0, 224), (10, 0, 1)] := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      have rng : ∀ {n : Nat}, b.toNat ≤ q.toNat → q.toNat < b.toNat + n → InRange b n q := fun h1 h2 ↦ by
        unfold InRange
        rw [BitVec.toNat_sub]
        have := q.isLt
        omega
      rcases hp' with rfl | rfl
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans (show _ = some (g 17, 232) from rfl)))
        have hf := hy.x.fr_toNat
        rw [show g 17 = c.head.x.fr from hB.1] at h1 h2
        exact .inl (hy.x.scratchOf (by simp only at h1; omega) (by simp only at h2; omega))
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans (show _ = some (g 47, 1) from rfl)))
        rw [show g 47 = c.it from hB.2.2] at h1 h2 rng
        exact .inr (.inl (rng (by simp only at h1; omega) h2))
    · exact hq.elim (fun h ↦ .inl (Tail.outLow h).1) fun h ↦ .inr (.inr (.inl (own0 h)))
    · exact .inr (.inr (.inr hq))
    · exact hq.elim (fun h ↦ .inl (Tail.outLow h).1) fun h ↦ .inr (.inr (.inl (own0 h)))
    · exact .inr (.inr (.inr hq))
  have q1 : QuietStep c.rt c.T c.pool c.wp c.cell c.sc [] c.σ σ1 c.m.dmem st.data.dmem := by
    refine ⟨r1, r7, fun b hb _ ↦ by rw [hlive]; exact List.mem_append_right _ hb, fun b hb hn q hq ↦ ?_, fun q hq ↦ (r4 q hq).imp_right .inl,
      fun q hq hm ↦ hk q (fun ho ↦ hq (.inl (own0 ho))) hm, fun q hq ↦ fr q fun hx ↦ ?_, fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h),
      fun _ _ h ↦ (nomatch h), fun _ _ _ h ↦ (nomatch h)⟩
    · rw [r3] at hb
      obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
      exact r5 b ((List.mem_append.mp hb).resolve_right hn) j hj
    · obtain ⟨h1, h2, h3, h4⟩ := h.poolByte hq
      rcases hx with hx | hx | hx | hx
      · exact h1 (by unfold scratch scratchRet InRange at *; omega)
      · exact h4 ⟨_, Fn.Pre.it_mem, hx⟩
      · exact h2 hx
      · exact some_none h3 hx
  have P0 : Past c c.σ c.sc.lines c.m (InRange c.it 1) := .refl ⟨h.2.2.1.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.2.1⟩ h.poolReady
  -- the words
  have w : ∀ {o v : Nat} {s : Sym}, (⟨0, o, 8, s⟩ : Write) ∈ (Head.ends i ret).words →
      (s.eval ((Head.ends i ret).envAt k g st.data)).toNat = v → WordAt st.data.dmem (c.fr + BitVec.ofNat 64 o) 8 v := fun hw hv ↦ by
    have := Tramp.Run.wordAt_of_known (d := st.data.dmem) fun i hi ↦ hA.m.known _ hw i hi
    rw [← e0, ← hv]; exact this
  have rg : ∀ {r : Reg64} {s : Sym}, (Head.ends i ret).S.reg r = some s → st.data.regs.get64 r = s.eval ((Head.ends i ret).envAt k g st.data) :=
    fun hr ↦ hA.m.regs _ _ hr
  have pt : ∀ {o : Nat}, o < 2 ^ 31 → (Sym.ptr 0 o).eval ((Head.ends i ret).envAt k g st.data) = c.fr + BitVec.ofNat 64 o := fun {o} _ ↦ by
    show ((Head.ends i ret).envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
    rw [e0]; rfl
  refine ⟨σ1, P0.quiet q1 (fun _ h ↦ (nomatch h)) (fun q hq hn ↦ r6 q hq hn) (fr.mono fun q hq ↦ ?_), hlive, q1.same, ?_, ?_, ?_, ?_, hdf, ?_, fun q hq ↦ ?_, hsl, hext⟩
  · exact hq.elim .inl fun hq ↦ hq.elim (fun h ↦ .inr (.inr (.inr (.inr h)))) fun hq ↦ hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  · exact (rg (r := .rsp) (s := .ptr 0 8) rfl).trans (pt (by decide))
  · exact (rg (r := .rbp) (s := .var 2) rfl).trans ((hA.fixed.regs .rcx).trans hy.rcx)
  · exact (rg (r := .r12) (s := Head.top) rfl)
  · exact (rg (r := .r15) (s := .var 30) rfl).trans h30
  · refine wordAt_of_digits (by decide) fun j hj ↦ ?_
    have := hA.m.known ⟨10, 0, 1, .lit 1⟩ (show _ ∈ (Head.ends 0 0).words by decide) j hj
    rw [show (Write.mk 10 0 1 (.lit 1)).r = 10 from rfl, e10] at this
    obtain rfl : j = 0 := by omega
    exact this
  · have mem : ∀ {o : Nat} {s : Sym}, (⟨0, o, 8, s⟩ : Write) ∈ (Head.ends 0 0).words → (⟨0, o, 8, s⟩ : Write) ∈ (Head.ends i ret).words := id
    have F := hA.fixed.regs
    simp only [Fn.words, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact w (o := 224) (s := .var 16) (mem (by decide)) (congrArg _ hA.fixed.ret)
    · exact w (o := 176) (s := .var 1) (mem (by decide)) (congrArg _ (F .rbx))
    · exact w (o := 184) (s := .var 12) (mem (by decide)) (congrArg _ (F .r12))
    · exact w (o := 192) (s := .var 13) (mem (by decide)) (congrArg _ (F .r13))
    · exact w (o := 200) (s := .var 14) (mem (by decide)) (congrArg _ (F .r14))
    · exact w (o := 208) (s := .var 15) (mem (by decide)) (congrArg _ (F .r15))
    · exact w (o := 216) (s := .var 7) (mem (by decide)) (congrArg _ (F .rbp))
    · exact w (o := 8) (s := .var 42) (mem (by decide)) (congrArg _ h42)
    · exact w (o := 16) (s := .var 31) (mem (by decide)) (congrArg _ h31)
    · exact w (o := 40) (s := .var 33) (mem (by decide)) rfl
    · exact w (o := 72) (s := .var 4) (mem (by decide)) (congrArg _ ((F .rsi).trans hy.rsi))
    · exact w (o := 80) (s := .var 3) (mem (by decide)) (congrArg _ ((F .rdx).trans hy.rdx))
    · exact w (o := 160) (s := .var 5) (mem (by decide)) (congrArg _ (F .rdi))
    · exact w (o := 168) (s := .var 36) (mem (by decide)) (congrArg _ h36)
    · exact w (o := 88) (s := .var 8) (mem (by decide)) (congrArg _ (F .r8))
    · exact w (o := 96) (s := .var 9) (mem (by decide)) (congrArg _ ((F .r9).trans hy.r9))
    · exact w (o := 104) (s := .ptr 0 168) (mem (by decide)) (congrArg _ (pt (by decide)))
    · exact w (o := 112) (s := .ptr 0 80) (mem (by decide)) (congrArg _ (pt (by decide)))
    · exact w (o := 120) (s := .ptr 0 136) (mem (by decide)) (congrArg _ (pt (by decide)))
    · exact w (o := 128) (s := .ptr 0 88) (mem (by decide)) (congrArg _ (pt (by decide)))
    · exact w (o := 136) (s := .var 40) (mem (by decide)) (congrArg _ h40)
    · exact w (o := 144) (s := .var 34) (mem (by decide)) rfl
    · exact w (o := 152) (s := .var 40) (mem (by decide)) (congrArg _ h40)

#guard_axioms head_tasks

end

end ProverAsm.Witness.X64.FromCommitted
