module

public import ProverX64V3Clmul.Ntt.RowsDisp.Rec
public import ProverAsm.Runtime.X64.LoneDisp
public import ProverX64V3Clmul.Ntt.Transform.LoRoom
import ProverAsm.Heavy

/-!
# The dispatches of `rows`: the job in this thread

With one task or one thread the code runs the job itself. The claim of all tasks is stated for a dispatch of one worker
(`loneDisp`), which asks for `LoneRoom` at the job's entry `e`.

- `Call.Core.loneRoom`, `Call.Core.lone_byte`: the room, and a byte that the claim uses, from the record.
- `Call.Rec.lone`: the record after the claim.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

public section

section
variable [Host] {stop : MachineState → Prop} {S : Nat} {X : PubSite} {c : Call} {O : BitVec 64 → Prop} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {e : MachineData} {q : BitVec 64}

/-- There is a thread. -/
theorem Pre.T_pos (hp : Pre X c) : 0 < c.T := by
  obtain ⟨_, _, -, -, -, h5, h6⟩ := hp.entry.ready.1.1
  omega

/-- A byte that is not the runtime's to change and in no scratch is off the runtime and worker `0`'s scratch. -/
theorem Call.Core.offRt (L : c.Core O σ ls e.dmem) (h0 : 0 < c.T) (h1 : ¬ c.Gone q)
    (h2 : GotApart q 1) (h3 : ¬ InRegions (c.sc.regions c.T) q) : OffRt σ 1 c.sc.tbs c.sc.off ls q :=
  ⟨fun hx => h1 (L.own q hx), h2, fun i hi hx => by
    have hi : i < c.T := by omega
    exact hx.elim (fun hx => h3 (cell_region hi hx)) fun hx => h1 (L.lines i hi q hx)⟩

/-- A byte of the call's stack is in no GOT slot. -/
theorem Pre.stk_got (hp : Pre X c) (hq : scratchRet c.m0 c.S q) : GotApart q 1 := fun l hl i hi hin => by
  refine hp.entry.rt.2.2.2.2.2 l hl i hi ?_
  rw [BarFix.one hin]
  exact hq

/-- The bytes that the dispatch of one worker takes are of the call's stack. -/
theorem Pre.lone_stk (hp : Pre X c) (hS : S + 1368 ≤ c.S) (hsp : rspOf e = c.fbase) (hq : LoneStk S e q) :
    scratchRet c.m0 c.S q := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  unfold LoneStk at hq
  rw [hsp, g4] at hq
  exact hp.stk_iff.mpr ⟨by omega, by omega⟩

/-- **The room of the claim at the job's entry**, from the record. -/
theorem Call.Core.loneRoom (L : c.Core O σ ls e.dmem) (hp : Pre X c) (hS : S + 1368 ≤ c.S)
    (hsp : rspOf e = c.fbase) : LoneRoom c.rt S c.sc.tbs c.sc.off c.cell σ ls e := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have h0 := hp.T_pos
  have stk : ∀ q, scratchRet c.m0 c.S q → OffRt σ 1 c.sc.tbs c.sc.off ls q ∧ (e.dmem.get? q).isSome := fun q hq =>
    ⟨L.offRt h0 (hp.stk_gone hq) (hp.stk_got hq) fun hx => hp.entry.scr q hx hq,
      L.kept q (hp.stk_gone hq) (hp.stk_some hq)⟩
  refine ⟨L.rt, ProverX64V3Clmul.Ntt.Transform.tls_one L.scratch h0, fun i hi => hp.entry.ready.2.1 i (by omega),
    by rw [hsp, g4]; omega, by rw [hsp, g4]; omega, fun q hq => stk q (hp.lone_stk hS hsp hq), fun q hq => ?_⟩
  have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fixed_reads (c := c) (hq.imp_right .inl)
  obtain ⟨a1, a2, a3, a4⟩ := hp.pool_off (.inl hr)
  have hg := not_gone a2 (hp.reads_some hr) a4
  exact ⟨fun hx => a1 (hp.lone_stk hS hsp hx), L.offRt h0 hg a3 a4, L.kept q hg (hp.reads_some hr)⟩

/-- **A byte that a claim uses is its own**: off the dispatch's bytes, the pool's, the runtime's and the scratches. -/
theorem Call.Core.lone_byte {job : Job} (L : c.Core O σ ls e.dmem) (hp : Pre X c) (hS : S + 1368 ≤ c.S)
    (hsp : rspOf e = c.fbase) (h1 : ¬ LoneStk S e q ∨ (rspOf e).toNat + 8 ≤ q.toNat)
    (h2 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h3 : GotApart q 1) (h4 : ¬ c.Gone q)
    (h5 : ¬ InRegions (c.sc.regions c.T) q) :
    ¬ (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e stop).Local q ∧ (e.dmem.get? q).isSome ∧
      ¬ RtMem σ 1 ls e.dmem q ∧ ¬ (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e stop).Barred q ∧
      ∀ w < 1, ¬ InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := by
  have H := L.loneRoom hp hS hsp
  have hm := L.kept q h4 (gone_some h4)
  obtain ⟨f1, f2⟩ := H.free (job := job) h1 (fun hx => h2 (.inl (.inr (.inr (.inr (.inl hx))))))
    fun hx => LoneRoom.slot_got hx h3
  obtain ⟨f3, f4⟩ := LoneRoom.off_mem (L.offRt hp.T_pos h4 h3 h5) hm
  exact ⟨f1, hm, f3, f2, f4⟩

/-- **A claim's change of memory in this thread**: the output, its stack and what the runtime and the scratches hold. -/
theorem Call.Core.lone_write {job : Job} {W : Claim → BitVec 64 → Prop} {n : Nat} (L : c.Core O σ ls e.dmem)
    (hp : Pre X c) (hS : S + 608 ≤ c.S) (hsp : rspOf e = c.fbase) (hW : ∀ q, W ⟨0, n, 0⟩ q → O q)
    (h : LoneW (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e stop) W ⟨0, n, 0⟩ e q) :
    O q ∨ (scratchRet c.m0 c.S q ∧ q.toNat < c.fbase.toNat + 8) ∨ InRegions (c.sc.regions c.T) q ∨ c.Gone q := by
  have h0 := hp.T_pos
  rcases h with h | h | h | h
  · exact .inl (hW q h)
  · exact .inr (.inl (hp.callee_stk hS hsp h))
  · exact .inr (.inr (.inl (cell_region h0 h)))
  · refine .inr (.inr (.inr (L.gone (q := q) (h.imp_right (Or.imp_right ?_)))))
    rintro ⟨i, hi, hx⟩
    have hi : i < 1 := hi
    exact ⟨i, by omega, hx⟩

/-- **The record after the claim of all tasks in this thread.** -/
theorem Call.Rec.lone {job : Job} {W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    {n : Nat} {st : MachineState} (L : c.Rec O σ ls e.dmem) (hp : Pre X c) (hO : OutOk c O) (hS : S + 608 ≤ c.S)
    (hsp : rspOf e = c.fbase) (hW : ∀ q, W ⟨0, n, 0⟩ q → O q) (hQ : ∀ bs d, Q ⟨0, n, 0⟩ bs d → bs = [])
    (F : LoneEnd (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e stop) c.T W Q ⟨0, n, 0⟩ e st) :
    ∃ σ' ls', c.Rec O σ' ls' st.data.dmem := by
  obtain ⟨bs, σ', ls', hq, hs, hn, hh, hk⟩ := F.run
  obtain rfl := hQ bs _ hq
  -- the pool's bytes are none that the claim changes
  have quietB : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → (c.m0.dmem.get? q).isSome →
      st.data.dmem.get? q = e.dmem.get? q := fun q hq hm =>
    F.same q fun hx => by
      obtain ⟨a1, a2, -, a4⟩ := hp.pool_off hq
      rcases L.toCore.lone_write hp hS hsp hW hx with hx | hx | hx | hx
      · exact hO.pool q hx hq
      · exact a1 hx.1
      · exact a4 hx
      · exact not_gone a2 hm a4 hx
  have quiet : ∀ q, PoolMem c.pool c.wp c.T c.m0.dmem q → st.data.dmem.get? q = e.dmem.get? q := fun q hq =>
    quietB q (.inl (.inl hq)) (hp.reads_some (.inl hq))
  exact ⟨σ', ls', {
    toCore := L.toCore.step hp hs hn hh hk (fun q hq => F.same q fun hx => hq (by
      rcases L.toCore.lone_write hp hS hsp hW hx with hx | hx | hx | hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx.1))
      · exact .inr (.inr (.inr (.inr (.inl hx))))
      · exact .inr (.inr (.inr (.inl hx)))))
      (fun hT => Woken.of_kept fun q hq => quiet q ⟨hT, .inr (.inl hq)⟩)
      fun hw => hw.of_same (fun hT q hq => quiet q ⟨hT, .inr (.inl hq)⟩) fun q ⟨i, _, hi, hx⟩ =>
        quietB q (.inr (.inl ⟨i, hi, .inr hx⟩)) (PoolReady.tlsByte hp.entry.ready hi (.inr (.inl hx))).1
    words := fun hT => (L.words hT).keep fun q hq => quiet q ⟨hT, .inl hq⟩ }⟩

end

end

#guard_axioms Call.Rec.lone

end ProverX64V3Clmul.Ntt.RowsDisp
