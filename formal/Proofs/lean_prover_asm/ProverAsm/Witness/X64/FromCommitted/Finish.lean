module

public import ProverAsm.Witness.X64.FromCommitted.After
public import ProverAsm.Witness.X64.FromCommitted.Tail.Spec
import ProverAsm.Heavy

/-!
# `from_committed`: from directive `331` to the return

`AtTail.tail`: the state after the tasks starts the tail, whose return is a state of `Past` with the result in place (`Done`).
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Contract.KeccakGkr

@[expose] public section

section
variable [Kraken.Labels]

/-- The tail's context: the entry's registers, the memory of directive `331`. -/
def Fn.tail (c : Fn) (σ2 : RtState) (ext sv : BitVec 64) (s : MachineData) : Tail.Ctx where
  m0 := { c.m with dmem := s.dmem }
  rt := c.rt
  S := c.S
  S' := c.S'
  σ0 := σ2
  nLog := c.sh.nLog
  depth := c.sh.depth
  written := c.w
  ext := ext
  it := c.it
  sv := sv

/-- The slots' block, which the tail frees. -/
def Fn.slotB (c : Fn) (sv : BitVec 64) : List (BitVec 64 × Nat) := if 0 < c.w then [(sv, 16 * c.w)] else []

end

end

public section

variable [Kraken.Labels] {c : Fn} {σ1 σ2 : RtState} {l l2 : Nat → BitVec 64 × Nat} {ext sv : BitVec 64} {s e : MachineData}
  {X : BitVec 64 → Prop}

/-- **A byte that a dispatch reads and keeps**, seen from a later point: off the stack, off the arguments, nothing that the runtime could
have at the entry. -/
theorem Past.poolByte (P : Past c σ1 l s X) (hc : c.Pre) {q : BitVec 64}
    (hq : PoolByte c.T c.pool c.wp c.cell { c.sc with lines := l } s.dmem q) :
    ¬ scratchRet c.m c.S q ∧ ¬ RtMem c.σ c.T c.sc.lines c.m.dmem q ∧ ¬ InRegions c.rs q := by
  have line : ∀ {i}, i < c.T → InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q → InRegions (c.sc.regions c.T) q :=
    fun {i} hi hx ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
  have rd : DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q → (c.m.dmem.get? q).isSome →
      ¬ scratchRet c.m c.S q ∧ ¬ RtMem c.σ c.T c.sc.lines c.m.dmem q ∧ ¬ InRegions c.rs q := fun hx hm ↦ by
    obtain ⟨h1, h2, -, h4, h5⟩ := hc.reads hx
    refine ⟨h1, ?_, h5⟩
    rintro (hy | hy | ⟨i, hi, hy⟩)
    · exact h2 hy
    · exact some_none hm hy
    · exact h4 (line hi hy)
  rcases hq with hq | hq | ⟨i, hi, hq⟩ | ⟨i, -, hi, hq⟩
  · rcases P.rt.2.2.2.1 q hq with h' | ⟨i, h0, hi, hx⟩
    · exact rd (.inl (.inl h')) (PoolReady.reads_mapped hc.poolReady (.inl (.inl h')))
    · have hst : StartMem c.σ c.T c.sc.tbs q := .inl ⟨i, h0, hi, .inl hx⟩
      refine rd (.inr (.inr ⟨hq.1, hst⟩)) ?_
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := hc
      exact (hSA.2.2.2.2.2 hq.1).1 q (.inl hst)
  · have hp : PoolByte c.T c.pool c.wp c.cell c.sc c.m.dmem q := .inr (.inl hq)
    obtain ⟨h1, h2, h3, h4⟩ := hc.poolByte hp
    refine ⟨h1, ?_, h4⟩
    have hr : DispatchReads c.pool c.wp c.T c.cell c.m.dmem q := by
      rcases hq with hq | hq | ⟨hT, hq⟩
      · rcases hq with hq | hq | hq
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inl hq))
        · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))
      · refine .inl ⟨hT, .inr (.inl ?_)⟩
        have : workerBytes ≤ workerBytes * c.T := Nat.le_mul_of_pos_right _ (by omega)
        unfold InRange at *
        omega
    exact (rd (.inl hr) h3).2.1
  · have hp : PoolByte c.T c.pool c.wp c.cell c.sc c.m.dmem q := .inr (.inr (.inl ⟨i, hi, hq⟩))
    obtain ⟨h1, h2, h3, h4⟩ := hc.poolByte hp
    refine ⟨h1, ?_, h4⟩
    rintro (hy | hy | ⟨j, hj, hy⟩)
    · exact h2 hy
    · exact some_none h3 hy
    · obtain ⟨-, -, k3, k4, -⟩ := hc.poolReady.1.2.2.2.1 i hi
      by_cases hij : i = j
      · subst hij; exact (k4 q hq).2 hy
      · exact k3 j hj hij q (.inl hq) (.inr hy)
  · exact rd (.inr (.inl ⟨i, hi, .inr hq⟩)) (PoolReady.tlsByte hc.poolReady hi (.inr (.inl hq))).1

/-- A mapped byte of an argument's region, but `IN_TASK`, is as at the entry. -/
theorem AtTail.arg (h : AtTail c σ2 l2 ext sv s) (hc : c.Pre) {r : BitVec 64 × Nat} (hr : r ∈ c.rs) (h1 : 1 < r.2) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) (hm : (c.m.dmem.get? q).isSome) : s.dmem.get? q = c.m.dmem.get? q := by
  refine h.past.same q fun hx ↦ ?_
  rcases hx with (hx | hx) | hx
  · exact (hc.reg hr hq).1 (by unfold scratch scratchRet InRange at *; omega)
  · exact hc.rs_disp hr hq hm hx
  · exact not_both_of_apart (hc.itApart hr h1) (hc.noWrap Fn.Pre.it_mem) (hc.noWrap hr) hx hq

/-- A byte that no dispatch writes is not the runtime's at directive `331`, nor in the slots' block, and it is still data memory. -/
theorem AtTail.off (h : AtTail c σ2 l2 ext sv s) {q : BitVec 64} (hq : ¬ RtMem c.σ c.T c.sc.lines c.m.dmem q) :
    ¬ (c.tail σ2 ext sv s).own q := by
  rintro (hx | hx)
  · exact hq (h.past.own hx)
  · have hw : 0 < c.w := Nat.pos_of_ne_zero fun h0 ↦ by
      change InRange sv (16 * c.w) q at hx
      rw [h0] at hx; exact absurd hx (Nat.not_lt_zero _)
    have hb : (sv, 16 * c.w) ∈ c.blocks ext sv := by simp [Fn.blocks, hw]
    exact hq (h.past.new (h.live _ hb).1 (.inl (h.live _ hb).2.1) hx)

theorem AtTail.area (h : AtTail c σ2 l2 ext sv s) (hc : c.Pre) {r : BitVec 64 × Nat} (hr : r ∈ c.rs) (hm : Mapped c.m.dmem r.1 r.2) :
    Tail.Area (c.tail σ2 ext sv s) r.1 r.2 := by
  refine ⟨fun i hi ↦ ?_, hc.noWrap hr, fun l hl i hi hx ↦ ?_, fun i hi ↦ ?_⟩
  · exact h.past.kept _ (fun hx ↦ hc.rs_disp hr (Tramp.Run.inRange_add hi) (hm i hi) (rtMem_disp hx)) (hm i hi)
  · exact (hc.reg hr hx).2.2.1 l hl i hi (Tramp.inRange_one.mpr rfl)
  · exact ⟨(hc.reg hr (Tramp.Run.inRange_add hi)).1,
      h.off fun hx ↦ hc.rs_disp hr (Tramp.Run.inRange_add hi) (hm i hi) (rtMem_disp hx)⟩

/-- **The tail's facts.** -/
theorem AtTail.ok (h : AtTail c σ2 l2 ext sv s) (hc : c.Pre) (hy : Head.Ok c.head) : Tail.Ok (c.tail σ2 ext sv s) := by
  have hrt := hc.2.2.1
  have stk : ∀ {q}, scratchRet c.m c.S q → ¬ RtMem c.σ c.T c.sc.lines c.m.dmem q := fun hq hx ↦ hc.stk_disp hq (rtMem_disp hx)
  have hz : 2560000 * c.w < 2 ^ 63 := hy.sizeLt
  have hr := h.past.rt.1
  have tm : ∀ {t}, t ∈ BlockLanes.Into.tabs → Mapped c.m.dmem (addrOf t.1) t.2.length := fun ht i hi ↦ by
    have := (hy.x.tables _ ht).1.1 i hi
    exact Option.isSome_iff_exists.mpr ⟨_, this⟩
  refine
    { stack := ⟨hrt.1.1, hrt.1.2.1, fun i hi ↦ ?_⟩, align := hy.x.align, big := hy.x.big, rtAt := hr,
      offStack := fun p hp ↦ h.off (stk hp), gotOff := hy.x.gotOff, svLive := fun hw ↦ ?_,
      resArea := h.area hc Fn.Pre.res_mem hy.x.resArea.1, itArea := h.area hc Fn.Pre.it_mem hy.x.itArea.1, resIt := hy.x.resIt,
      tables := fun t ht ↦ ?_, tabOff := fun t ht i hi ↦ ?_, nLog9 := hy.x.nLog9, nLog60 := hy.x.nLog60, depthPos := hy.x.depthPos,
      depthDvd := hy.x.depthDvd, writtenLe := ?_, extLt := by show 320000 * c.w < _; omega }
  · have hs : scratchRet c.m c.S (rspOf c.m - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i) := Tramp.Run.inRange_add hi
    exact h.past.kept _ (stk hs) (hrt.1.2.2 i hi)
  · have hw : 0 < c.w := hw
    exact (h.live _ (by simp [Fn.blocks, Fn.tail, hw])).1
  · have hm := Fn.Pre.tab_mem (c := c) (tabs_sub ht)
    obtain ⟨⟨t1, t2⟩, -, t4, t5⟩ := hy.x.tables t ht
    have hlen : 1 < t.2.length := by
      have : ∀ t ∈ BlockLanes.Into.tabs, 1 < t.2.length := by decide +kernel
      exact this t ht
    exact ⟨⟨fun i hi ↦ (h.arg hc hm hlen (Tramp.Run.inRange_add hi) (tm ht i hi)).trans (t1 i hi), t2⟩,
      (h.area hc hm (tm ht)).1, t4, t5⟩
  · have hm := Fn.Pre.tab_mem (c := c) (tabs_sub ht)
    refine ⟨h.off fun hx ↦ ?_, (hy.x.tabOff t ht i hi).2⟩
    exact hc.rs_disp hm (Tramp.Run.inRange_add hi) (tm ht i hi) (rtMem_disp hx)
  · have h1 : c.inst ≤ 2 ^ c.sh.nLog := hy.instLe
    have h9 : 9 ≤ c.sh.nLog := hy.x.nLog9
    have h2 : 2 ^ c.sh.nLog = 512 * 2 ^ (c.sh.nLog - 9) := by
      rw [show (512 : Nat) = 2 ^ 9 from rfl, ← Nat.pow_add]; congr 1; omega
    show (c.inst + 511) / 512 ≤ 2 ^ c.sh.nLog / 512
    omega

/-- The return address is as at the entry. -/
theorem AtTail.ret (h : AtTail c σ2 l2 ext sv s) : word s.dmem (rspOf c.m) = word c.m.dmem (rspOf c.m) := by
  have hw := h.words (224, word c.m.dmem (rspOf c.m)) (by simp [Fn.words])
  have ea : c.fr + BitVec.ofNat 64 224 = rspOf c.m := by unfold Fn.fr; exact BitVec.sub_add_cancel _ _
  rw [ea] at hw
  have h2 := Tramp.Run.wordAt_of_known (d := s.dmem) (a := rspOf c.m) (o := 0) fun i hi ↦ by
    rw [Nat.zero_add]; exact get?_of_word hw.1 hi
  rw [BitVec.add_zero] at h2
  exact BitVec.eq_of_toNat_eq (h2.2.symm.trans hw.2)

end

public section

variable [Host] {c : Fn} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {ext sv : BitVec 64} {k : Nat} {st : MachineState}

/-- **Directive `331`'s state starts the tail.** -/
theorem AtTail.tailAt (h : AtTail c σ2 l2 ext sv st.data) (hpc : st.pc = Host.addrOf (k + 331)) :
    Tail.TailAt k (c.tail σ2 ext sv st.data) st := by
  refine ⟨hpc, rfl, h.rsp, h.r15, h.df, fun q hq ↦ ?_⟩
  have hw : ∀ q ∈ Tail.frameVals (c.tail σ2 ext sv st.data), q ∈ c.words ext sv := fun q hq ↦ by
    simp only [Tail.frameVals, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (224, word st.data.dmem (rspOf c.m)) ∈ _
      rw [h.ret]; simp [Fn.words]
    all_goals simp [Fn.words, Fn.tail, Tail.Ctx.res]
  exact h.words q (hw q hq)

end

end ProverAsm.Witness.X64.FromCommitted
