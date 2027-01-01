module

public import ProverX64V3Clmul.Ntt.Transform.TpLate
public import ProverAsm.Runtime.X64.LoneDisp
import ProverAsm.Heavy

/-!
# `transform`: the room of a claim that runs alone

With one thread, or for one task, `transform` calls a job's task closure itself. The claim is run at the dispatch of one
worker (`loneDisp`), which asks for `LoneRoom` at the closure's entry `e`. The frame gives it from any record of the
runtime against `transform`'s entry (`Call.LateRt`), whatever the bytes `W` that may differ.

- `Call.LateRt.loneRoom`: `LoneRoom` for `S` bytes of stack, where the call has `S + 1384`.
- `Call.LateRt.lone_byte`: a byte that the claim uses is none of the dispatch's, the pool's, the runtime's and the
  scratches'.
- `Call.LateRt.rt_gone`: what the runtime may change in a later call is what may be released since the entry.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

public section

section
variable [Host] {Stp : MachineState → Prop} {S : Nat} {c : Call} {it : BitVec 64} {W : BitVec 64 → Prop} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {e : MachineData} {d : DataMem}

/-- What the runtime may change in a later call is what may be released since the entry. -/
theorem Call.LateRt.rt_gone (L : c.LateRt W σ ls d) (q : BitVec 64) (hq : RtMem σ c.T ls d q) : c.RtGone q := by
  rcases hq with hx | hx | ⟨i, hi, hx⟩
  · exact L.own q hx
  · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (L.kept q hn ?_) hx
    cases hm : c.m0.dmem.get? q with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  · exact L.lines i hi q hx

omit [Host] in
/-- Worker `0`'s scratch alone. -/
theorem tls_one [Kraken.Labels] {T off : Nat} {tbs : Nat → BitVec 64} (h : TlsScratch σ T tbs off ls d) (h0 : 0 < T) :
    TlsScratch σ 1 tbs off ls d := fun i hi => by
  obtain rfl : i = 0 := by omega
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h 0 h0
  refine ⟨h1, h2, fun j hj hne => absurd (show (0 : Nat) = j by omega) hne, h4, h5, fun p hp => ?_, h7⟩
  obtain ⟨g1, g2, g3⟩ := h6 p hp
  exact ⟨g1, g2, fun j hj => g3 j (by omega)⟩

/-- A byte that is not released and in no scratch of the entry is off the runtime and worker `0`'s scratch. -/
theorem Call.LateRt.offRt (L : c.LateRt W σ ls d) (h0 : 0 < c.T) {q : BitVec 64} (h1 : ¬ c.RtGone q)
    (h2 : GotApart q 1) (h3 : ¬ InRegions (c.sc.regions c.T) q) : OffRt σ 1 c.sc.tbs c.sc.off ls q :=
  ⟨fun hx => h1 (L.own q hx), h2, fun i hi hx => by
    have hi : i < c.T := by omega
    exact hx.elim (fun hx => h3 (cell_region hi hx)) fun hx => h1 (L.lines i hi q hx)⟩

/-- A byte of the call's stack is in no GOT slot. -/
theorem Pre.stk_got (hp : Pre c) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) : GotApart q 1 := fun l hl i hi hin => by
  refine hp.pre.2.2.1.2.2.2.2.2 l hl i hi ?_
  rw [BarFix.one hin]
  exact hq

/-- The bytes that the dispatch of one worker takes are of the call's stack. -/
theorem Pre.lone_stk (hp : Pre c) (hS : S + 1384 ≤ c.S) (hsp : rspOf e = c.fbase) {q : BitVec 64}
    (hq : LoneStk S e q) : scratchRet c.m0 c.S q := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  unfold LoneStk at hq
  rw [hsp, g4] at hq
  exact hp.stk_iff.mpr ⟨by omega, by omega⟩

/-- **The room of the claim at the closure's entry**, from the record. -/
theorem Call.LateRt.loneRoom (L : c.LateRt W σ ls e.dmem) (hp : Pre c) (hs : c.PubShared it) (hS : S + 1384 ≤ c.S)
    (hsp : rspOf e = c.fbase) : LoneRoom c.rt S c.sc.tbs c.sc.off c.cell σ ls e := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have stk : ∀ q, scratchRet c.m0 c.S q → OffRt σ 1 c.sc.tbs c.sc.off ls q ∧ (e.dmem.get? q).isSome := fun q hq =>
    ⟨L.offRt h0 (hp.stk_gone hs hq) (hp.stk_got hq) fun hx => hs.scr q hx hq,
      L.kept q (hp.stk_gone hs hq) (hp.stk_some hq)⟩
  refine ⟨L.rt, tls_one L.scratch h0, fun i hi => hPR.2.1 i (by omega), by rw [hsp, g4]; omega,
    by rw [hsp, g4]; omega, fun q hq => stk q (hp.lone_stk hS hsp hq), fun q hq => ?_⟩
  have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fixed_reads (c := c) (hq.imp_right .inl)
  obtain ⟨a1, a2, a3, a4, -⟩ := hp.pool_off (.inl hr)
  have hg := not_gone a2 (hp.reads_some hr) a4
  exact ⟨fun hx => a1 (hp.lone_stk hS hsp hx), L.offRt h0 hg a3 a4, L.kept q hg (hp.reads_some hr)⟩

/-- **A byte that a claim uses is its own**: off the dispatch's bytes, the pool's, the runtime's and the scratches. -/
theorem Call.LateRt.lone_byte {job : Job} (L : c.LateRt W σ ls e.dmem) (hp : Pre c) (hs : c.PubShared it)
    (hS : S + 1384 ≤ c.S)
    (hsp : rspOf e = c.fbase) {q : BitVec 64} (h1 : ¬ LoneStk S e q ∨ (rspOf e).toNat + 8 ≤ q.toNat)
    (h2 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h3 : GotApart q 1) (h4 : ¬ c.RtGone q)
    (h5 : ¬ InRegions (c.sc.regions c.T) q) (h6 : (c.m0.dmem.get? q).isSome) :
    ¬ (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp).Local q ∧ (e.dmem.get? q).isSome ∧
      ¬ RtMem σ 1 ls e.dmem q ∧ ¬ (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp).Barred q ∧
      ∀ w < 1, ¬ InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := by
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  have H := L.loneRoom hp hs hS hsp
  have hm := L.kept q h4 h6
  obtain ⟨f1, f2⟩ := H.free (job := job) h1 (fun hx => h2 (.inl (.inr (.inr (.inr (.inl hx))))))
    fun hx => LoneRoom.slot_got hx h3
  obtain ⟨f3, f4⟩ := LoneRoom.off_mem (L.offRt h0 h4 h3 h5) hm
  exact ⟨f1, hm, f3, f2, f4⟩

end

end

#guard_axioms Call.LateRt.loneRoom
#guard_axioms Call.LateRt.lone_byte

end ProverX64V3Clmul.Ntt.Transform
