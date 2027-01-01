module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Run
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Slot12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Chunk12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Pairs12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Single12

/-!
# `rows_and_sums`' claim closure in `open` meets its contract (x86-64)

- `chunk`, `chunks`, `rest`: the walk from the call's return to the claim's, by the loops over a chunk's pairs and over the claim's chunks;
- `rows_run`: `RowsRun` for `Closure12` and `open`'s row closure.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)

public section

/-- What the prologue leaves: `view`, the first chunk and `env` in registers, `stop` and the pushed registers in the frame. -/
@[expose] def prol : Prol where
  fsz := fsz
  rg := [(.rbx, fun x ↦ x.E.view), (.rbp, fun x ↦ x.m0.regs.get64 .rsi), (.r15, fun x ↦ x.E.env)]
  fw := fwOf [(48, 3), (456, 7), (448, 15), (440, 14), (432, 13), (424, 12), (416, 1)]

theorem prol_ok : prol.Ok where
  room := by simp only [prol, fwOf, List.map_cons, List.map_nil, List.forall_mem_cons]; decide
  low := by simp only [prol, fwOf, List.map_cons, List.map_nil, List.forall_mem_cons]; decide
  saved := by simp only [prol, List.forall_mem_cons]; decide
  regV := by simp only [prol, List.forall_mem_cons]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ by cases h⟩
  wordV := fwOf_ok (by decide)
  pos := by decide
  al := by decide

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t : Nat}

/-- The pairs from pair `p` on. -/
theorem pairs (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) : ∀ (r p : Nat), p + r = chunkLen x.n t / 2 → ∀ {st : MachineState},
    AtC k x c159 (P159 x A I t p) st → Eventually tr (AtC k x c705 (P705 x A I t)) st
  | 0, p, hr, st, ⟨g, hA⟩ => by have := hA.p.hp; omega
  | r + 1, p, hr, st, ⟨g, hA⟩ => by
    refine Eventually.bindR (s159 hp h hl hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact pairs hp h hl r (p + 1) (by omega) h1
    · exact .done _ h1

/-- A chunk. -/
theorem chunk (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {st : MachineState} (hA : AtC k x c96 (P96 x A I t) st) :
    Eventually tr (AtC k x c84 (P84 x A I t)) st := by
  obtain ⟨g, hA⟩ := hA
  have past : ∀ {st : MachineState}, AtC k x c705 (P705 x A I t) st → Eventually tr (AtC k x c84 (P84 x A I t)) st := fun ⟨_, h5⟩ ↦
    Eventually.bindR (s705 hp h hl h5) fun _ h1 ↦ h1.elim (.done _) fun ⟨_, _, h2⟩ ↦ s732 hp h hl h2
  refine Eventually.bindR (s96 hp h hl hA) fun st1 h1 ↦ ?_
  rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Eventually.bindR (pairs hp h hl _ 0 (Nat.zero_add _) h1) fun _ ↦ past
  · exact past h1

/-- The chunks from chunk `t` on. -/
theorem chunks (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) : ∀ (r t : Nat), t + r + 1 = x.c.stop → ∀ {st : MachineState},
    AtC k x c96 (P96 x A I t) st → Eventually tr (AtC k x c938 (P938 x A I)) st
  | 0, t, hr, st, hA => Eventually.bindR (chunk hp h hl hA) fun _ ⟨_, h1⟩ ↦ (s84 hp h hl h1).monoR fun _ h2 ↦ h2.elim (·.2) fun h2 ↦ by omega
  | r + 1, t, hr, st, hA => Eventually.bindR (chunk hp h hl hA) fun _ ⟨_, h1⟩ ↦ Eventually.bindR (s84 hp h hl h1) fun _ h2 ↦ h2.elim (fun h2 ↦ by omega)
      fun h2 ↦ chunks hp h hl r (t + 1) (by omega) h2.2

/-- **From the call's return to the claim's.** -/
theorem rest (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c14 (P14 x A) g st) : Eventually tr (Done x) st := by
  have hst := h.st
  refine Eventually.bindR (s14 hp h hl hA) fun _ ⟨_, h1⟩ ↦ Eventually.bindR (s23 hp h hl h1) fun _ ⟨_, h2⟩ ↦ Eventually.bindR (s48 hp h hl h2) fun _ h3 ↦
    Eventually.bindR (chunks hp h hl (x.c.stop - x.c.start - 1) x.c.start (by omega) h3) fun _ ⟨_, h4⟩ ↦ s938 hp h hl h4

omit [Host] in
theorem Hyp.of [Kraken.Labels] {n : Nat} (h : Fits prol (openSrc A n I) tabL n x) : Hyp x A I :=
  { h.toGood with hsrc := h.hsrc.trans (by rw [h.hn]), hlc := h.hlc, hfsz := h.hfsz }

/-- To the call. -/
theorem to_call (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) : Eventually tr (CallAt prol k x) ⟨x.m0, Host.addrOf k⟩ :=
  (sCall hp h hl).monoR fun st ha ↦
    { pc := ha.pc, ret := ha.ret, rsp := ha.rsp, rdi := ha.rdi, same := ha.same, kept := ha.kept, df := ha.df
      regs := by
        simp only [prol, List.forall_mem_cons]
        exact ⟨ha.rbx, ha.rbp.trans ((gE_fixed h).regs .rsi), ha.r15, fun _ h ↦ by cases h⟩
      words := fun w hw i hi ↦ by
        obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hw
        have hm : ∀ p ∈ [(48, 3), (456, 7), (448, 15), (440, 14), (432, 13), (424, 12), (416, 1)], p.2 < 18 ∧ (⟨0, p.1, 8, .var p.2⟩ : Write) ∈ frameW := by decide
        obtain ⟨h1, h2⟩ := hm p hq
        obtain ⟨j, hj, h3⟩ := ha.words _ h2 i hi
        cases hj
        rw [show gE x A p.2 = fixedG x.m0 x.fsz p.2 from (ite_eq_left h1).trans (by rw [h.hfsz])] at h3
        exact h3 }

/-- Back from the call. -/
theorem of_back (h : Hyp x A I) {st : MachineState} (hb : BackAt prol k x st) : At2 k x.m0 x.fsz x.Out noH c14 (P14 x A) (gE x A) st := by
  have hr := hb.regs
  simp only [prol, List.forall_mem_cons] at hr
  refine atBack h hb.mem hb.df hb.pc hb.rsp hb.rax hr.1 (hr.2.1.trans ((gE_fixed h).regs .rsi).symm) hr.2.2.1 fun w hw i hi ↦ ?_
  have hW : ∀ w ∈ frameW, (w.off = prol.fsz ∧ w.v = .var 16) ∨ ∃ p ∈ [(48, 3), (456, 7), (448, 15), (440, 14), (432, 13), (424, 12), (416, 1)],
      w.off = p.1 ∧ w.v = .var p.2 := by decide
  obtain ⟨j, hj, h1⟩ := hb.frame h.toGood rfl hW w hw i hi
  have hj' : ∀ w ∈ frameW, ∀ j, w.v = .var j → j < 18 := by
    have : frameW.all (fun w ↦ match w.v with | .var j => decide (j < 18) | _ => false) = true := by decide
    intro w hw j hj
    have := List.all_eq_true.mp this w hw
    rw [hj] at this
    exact of_decide_eq_true this
  refine ⟨j, hj, ?_⟩
  rw [show gE x A j = fixedG x.m0 x.fsz j from (ite_eq_left (hj' w hw j hj)).trans (by rw [h.hfsz])]
  exact h1

/-- **`RowsRun` for `open`'s row closure**: the claim closure at `addrOf k`, `464` bytes of frame, and the runtime's budget below it. -/
theorem rows_run {rt : Runtime} {S T n : Nat} {tbs : Nat → BitVec 64} {E : RsEnv} {vt cell : BitVec 64} {Stp : MachineState → Prop}
    (hp : Placed code k) (hS : rt.budget + fsz ≤ S) (hloc : (openSrc A n I).Local) (hrow : 0 < E.rowsP.toNat) :
    RowsRun rt S T tbs (Host.addrOf k) tabL E (openSrc A n I) n vt cell Stp :=
  rows_run_of prol_ok hS hloc hrow (fun h hl ↦ to_call hp (.of h) hl) fun h hl hb ↦ rest hp (.of h) hl (of_back (.of h) hb)

#guard_axioms rows_run

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
