module

public import ProverX64V3Clmul.Ntt.DeepMsg.Base
public import ProverX64V3Clmul.Ntt.DeepMsg.Walks
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool: the kit for its walks

- `go`: a walk of the closure's code within `Rd` and `Wr`.
- `Cx`: a claim in a state of the dispatch. Its lemmas are the facts on the claim's stack and cell that the walks ask.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Deep (wenv)
open ProverX64V3Clmul.Ntt.WithMessageClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- **A claim in a state of the dispatch**, in the memory `d`. -/
structure Cx [Host] {Loc : Type} (D : Disp) (x : MsgArgs) (k ka kf kr N0 : Nat) (P : SinkParts Loc)
    (Bad : BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (d : DataMem) : Prop where
  at_ : MsgAt D x k ka kf kr N0 P Bad
  co : ClaimOf D.T D.job.tasks c
  pre : MsgPre D x c m0
  glob : MsgGlob D x P d γ
  ghost : GhostOk D.rt D.T γ d

end

public section

section
variable {d : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}

/-- **A walk of the closure's code**, within bytes `Rd` and `Wr` that hold its regions. Its environment is that of the
machine `d`, which can be one before the walk's start. -/
theorem go [Host] {k : Nat} (hk : NativeRustcX64.Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat}
    {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) {st : MachineState}
    (hwf : (wenv d rs ro vars ret).WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk (wenv d rs ro vars ret) k) lv) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ p ∈ rs, ∀ q, InRange p.1 p.2 q → Rd q)
    (hWr : ∀ (r : Nat) (p : BitVec 64 × Nat), rs[r]? = some p → r ∉ ro → ∀ q, InRange p.1 p.2 q → Wr q)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (wenv d rs ro vars ret) S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (wenv d rs ro vars ret) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') lv) : Eventually (step1Acc Rd Wr Host.exe) R st :=
  walk_thenAcc hk hw hwf hret
    (fun r b n hb _ hj => hRd (b, n) (List.mem_of_getElem? (show rs[r]? = some (b, n) from hb)) _
      (ProverAsm.Runtime.inRange_ofLt hj))
    (fun r b n hb hr _ hj => hWr r (b, n) hb hr _ (ProverAsm.Runtime.inRange_ofLt hj)) hpc hm cont

end

/-! ## A claim in a state -/

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d : DataMem} {q : BitVec 64}

namespace Cx

variable (C : Cx D x k ka kf kr N0 P Bad c m0 γ d)
include C

theorem room : 368 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomRt

theorem loc (hq : scratchRet m0 D.S q) : D.Local q := LocalJob.scratch_local C.pre.stk C.co hq

theorem solid : Solid D γ d := C.glob.solid

theorem foot : FootOk D (fun _ _ => False) c γ := C.at_.foot C.glob C.co

/-- Each byte of the footprint. -/
theorem facts (hq : jWr D True (fun _ _ => False) c m0 γ q) :
    ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
  foot_facts C.at_.entryOk C.foot C.co C.pre.stk C.ghost C.solid hq

theorem stk_map (hq : scratchRet m0 D.S q) : (d.get? q).isSome := (C.facts (jWr_stk hq)).2.1

theorem cell_map : Mapped d (cellOf D c) scratchCellBytes := fun _ hj =>
  (C.facts (jWr_cell (ProverAsm.Runtime.inRange_ofLt hj))).2.1

theorem cell_nw : NoWrap (cellOf D c) scratchCellBytes := (C.at_.entryOk.tls _ C.co.2.2).1.2.2.2.2.2.2.2.2.2

theorem cell_stk (hq : InRange (cellOf D c) scratchCellBytes q) : ¬ scratchRet m0 D.S q := fun h =>
  C.at_.entryOk.cell_loc C.co.2.2 hq (C.loc h)

theorem tok_stk (hq : InWords (γ.tok c.worker) q) : ¬ scratchRet m0 D.S q := fun h =>
  C.at_.entryOk.loc_src (C.loc h) (C.glob.pool.tok _ C.co.2.2 q hq)

theorem tok_cell (hq : InWords (γ.tok c.worker) q) : ¬ InRange (cellOf D c) scratchCellBytes q := fun h =>
  C.at_.entryOk.cell_src C.co.2.2 h (C.glob.pool.tok _ C.co.2.2 q hq)

/-- The frame as a region. -/
theorem frame_reg : Mapped d (fr m0 0) 248 ∧ NoWrap (fr m0 0) 248 :=
  have hN : 240 ≤ D.S := Nat.le_trans (by decide) C.room
  ⟨fun _ hj => C.stk_map (fr_in C.pre.stack hN (ProverAsm.Runtime.inRange_ofLt hj)), fr_nw C.pre.stack hN⟩

theorem frame_stk (hq : InRange (fr m0 0) 248 q) : scratchRet m0 D.S q :=
  fr_in C.pre.stack (Nat.le_trans (by decide) C.room) hq

theorem fr_stk {o : Nat} (ho : o < 248) : scratchRet m0 D.S (fr m0 o) :=
  DeepMsg.fr_stk C.pre.stack (Nat.le_trans (by decide) C.room) ho

/-- A region off the stack is apart from the frame. -/
theorem frame_apart {b : BitVec 64} {n : Nat} (hn : 0 < n) (h : ∀ q, InRange b n q → ¬ scratchRet m0 D.S q) :
    Apart (fr m0 0) 248 b n :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun _ hj hin =>
    h _ (ProverAsm.Runtime.inRange_ofLt hj) (C.frame_stk hin)

/-- A region that the claims share: data memory, off the claim's stack. -/
theorem region {p : BitVec 64 × Nat} (hp : p ∈ x.rs) : (Mapped d p.1 p.2 ∧ NoWrap p.1 p.2) ∧
    ∀ q, InRange p.1 p.2 q → ¬ scratchRet m0 D.S q := by
  have hR : ∀ q, InRange p.1 p.2 q → x.R q := fun q hq => .inl ⟨p, hp, hq⟩
  refine ⟨⟨fun j hj => ?_, C.at_.nw p hp⟩, fun q hq h => (C.at_.use (hR q hq)).1 (C.loc h)⟩
  have h := C.at_.use (hR _ (ProverAsm.Runtime.inRange_ofLt hj))
  exact (C.solid _ h.2.1 h.2.2.1).1

/-- **The end of a segment with no call of the runtime**: the code wrote only the claim's footprint. -/
theorem here {st st' : MachineState} {e : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hd : st.data.dmem = d)
    (hk : Kept d st'.data.dmem) (hs : SameOutside d st'.data.dmem (jWr D True (fun _ _ => False) c m0 γ))
    (hB : B c m0 (e + 1) (γ.tok c.worker) st') :
    Post0 D B c m0 e γ st (fun _ => False) st' := by
  subst hd
  have E := C.at_.entryOk
  have hhole : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone := fun p _ hn => by
    rw [hs p fun h => not_isSome hn (C.facts h).2.1]
    exact hn
  have hG' : GhostOk D.rt D.T γ st'.data.dmem :=
    LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts h).2.2.1 hq) hk
      fun l hl j hj => hs _ fun h => (C.facts h).2.2.2 l hl j hj (BarFix.self _)
  refine ⟨γ, [], hB, hG', ⟨fun q _ hq => hk q hq, fun _ _ => rfl, fun _ hb => .inl hb, fun _ hq => .inl hq,
    fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩, fun _ h => h.elim,
    fun h => absurd trivial h, fun h => h.elim, fun _ hq => .inl hq, fun b hb h => .inr (h.resolve_left fun h => h hb),
    fun _ h => absurd h List.not_mem_nil, hhole, fun q hq => hs q fun h => hq (.inl ⟨h, (C.facts h).1⟩), ?_⟩
  rw [ite_eq_right (Nat.succ_ne_zero e)]

/-- **The claim after writes of its own**, with the same ghost state. -/
theorem move {d' : DataMem} (hk : Kept d d') (hs : SameOutside d d' (jWr D True (fun _ _ => False) c m0 γ)) :
    Cx D x k ka kf kr N0 P Bad c m0 γ d' := by
  have hhole : ∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone := fun p _ hn => by
    rw [hs p fun h => not_isSome hn (C.facts h).2.1]
    exact hn
  have hG' : GhostOk D.rt D.T γ d' :=
    LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts h).2.2.1 hq) hk
      fun l hl j hj => hs _ fun h => (C.facts h).2.2.2 l hl j hj (BarFix.self _)
  refine ⟨C.at_, C.co, C.pre, (C.glob.step C.at_ C.ghost C.co C.pre.stk hG' ⟨fun q _ hq => hk q hq, fun _ _ => rfl,
    fun _ hb => .inl hb, fun _ hq => .inl hq, fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq,
    rfl, rfl⟩ (fun _ hq => .inl hq) (fun b hb h => h.resolve_left fun h => h hb) hhole
    fun q hq => hs q fun h => hq (.inl ⟨h, (C.facts h).1⟩)).1, hG'⟩

/-- A word of the job, now. -/
theorem word {a : BitVec 64} {r o v : Nat} (hr : (a, r) ∈ x.rs) (hu : UsizeAt D.mem (off a o) v) (ho : o + 8 ≤ r) :
    WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  ProverAsm.Bus.X64.wordAt_of_usizeAt (C.glob.usize hu hr ho)

theorem word0 {a : BitVec 64} {r v : Nat} (hr : (a, r) ∈ x.rs) (hu : UsizeAt D.mem a v) (ho : 8 ≤ r) :
    WordAt d (a + BitVec.ofNat 64 0) 8 v :=
  C.word (o := 0) hr (by rw [off, BitVec.add_zero]; exact hu) ho

end Cx

end

end

#guard_axioms Cx.here

end ProverX64V3Clmul.Ntt.DeepMsg
