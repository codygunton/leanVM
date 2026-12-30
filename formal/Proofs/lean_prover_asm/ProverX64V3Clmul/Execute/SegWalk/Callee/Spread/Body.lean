module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Env
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Fine

/-!
# `Segment::spread` (x86-64): the loop's states

- `StackAt`: the stack `todo` in its `Vec<u32>`; `Head` (`29`), `Top` (`34`, the pop): the machine at
  the loop's head and pop.
- `Elem`: the machine in a pass, the popped cell's links `ps` moved to the `Vec` `mh`, `i` of them
  done (`140`), or all (`241`).
- `Pass`: the model's pass from a cell's links; `loop_run`: the loop, from the pieces of a pass.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Segments.SegMem (SpreadsTo spreadTo)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The stack `todo`** (its top last) in the `Vec<u32>` `th`, its capacity and pointer at the
frame's `40` and `48`; its block below `2^63` bytes, its cells `u32`s. -/
structure StackAt (c : SCtx) (th : VecHdr) (todo : List Nat) (d : DataMem) : Prop where
  cap : fw c d 40 th.cap.toNat
  ptr : fw c d 48 th.ptr.toNat
  le : todo.length ≤ th.cap.toNat
  lt : 4 * th.cap.toNat < 2 ^ 63
  vec : VecW d th.ptr todo.reverse
  cells : ∀ p ∈ todo, p < 2 ^ 32

/-- The stack's length and pointer at the frame's `8` and `16`. -/
def LenPtr (c : SCtx) (th : VecHdr) (todo : List Nat) (d : DataMem) : Prop :=
  fw c d 8 todo.length ∧ fw c d 16 th.ptr.toNat

variable [Kraken.Labels]

/-- **The loop's head** (`29`). -/
structure Head (c : SCtx) (x : St) (th : VecHdr) (todo : List Nat) (m : MachineData) : Prop where
  inv : SInv c x (th.block 4) m
  rsp : rspOf m = c.F + 8#64
  r14 : reg m .r14 = c.sa
  fix : Fix c m.dmem
  stack : StackAt c th todo m.dmem
  lp : LenPtr c th todo m.dmem

/-- **The pop** (`34`): RAX the stack's length, R15 its pointer. -/
structure Top (c : SCtx) (x : St) (th : VecHdr) (todo : List Nat) (m : MachineData) : Prop where
  inv : SInv c x (th.block 4) m
  rsp : rspOf m = c.F + 8#64
  r14 : reg m .r14 = c.sa
  fix : Fix c m.dmem
  stack : StackAt c th todo m.dmem
  rax : reg m .rax = BitVec.ofNat 64 todo.length
  r15 : reg m .r15 = th.ptr

/-- **In a pass**: the links `ps` of the popped cell in the moved `Vec` `mh`, its pointer and
capacity at the frame's `32` and `80`; R12 the links' bytes, R15 those of the `i` done. -/
structure Elem (c : SCtx) (x : St) (th mh : VecHdr) (todo ps : List Nat) (i : Nat)
    (m : MachineData) : Prop where
  inv : SInv c x (th.block 4 ++ mh.block 4) m
  rsp : rspOf m = c.F + 8#64
  r14 : reg m .r14 = c.sa
  fix : Fix c m.dmem
  stack : StackAt c th todo m.dmem
  lp : LenPtr c th todo m.dmem
  mptr : fw c m.dmem 32 mh.ptr.toNat
  mcap : fw c m.dmem 80 mh.cap.toNat
  mle : ps.length ≤ mh.cap.toNat
  mlt : 4 * mh.cap.toNat < 2 ^ 63
  mvec : VecW m.dmem mh.ptr ps
  r12 : i < ps.length → reg m .r12 = BitVec.ofNat 64 (4 * ps.length)
  r15 : i < ps.length → reg m .r15 = BitVec.ofNat 64 (4 * i)
  ile : i ≤ ps.length

variable [Host]

/-- The machine at the head with the machine `s` and the stack `todo`. -/
def AtHead (c : SCtx) (k : Nat) (s : SegMem GPow) (todo : List Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 29) ∧ ∃ x th, x.s = s ∧ Head c x th todo st.data

/-- The machine at the pop. -/
def AtTop (c : SCtx) (k : Nat) (s : SegMem GPow) (todo : List Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 34) ∧ ∃ x th, x.s = s ∧ Top c x th todo st.data

/-- The machine in a pass with the links `rest` left: at the next cell (`140`), or, none left, at the
free (`241`). -/
def AtElem (c : SCtx) (k : Nat) (s : SegMem GPow) (todo rest : List Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + if rest = [] then 241 else 140) ∧
    ∃ x th mh ps i, x.s = s ∧ rest = ps.drop i ∧ Elem c x th mh todo ps i st.data

/-- **The pieces of the loop**, ending in `Stp` or as said: to the pop, the end, a pass's start (the
pop, the probe, the links moved out), a cell's store, a pass's end (the free). -/
structure Pieces (c : SCtx) (k : Nat) (Stp Fin : MachineState → Prop) (s' : SegMem GPow) : Prop where
  top : ∀ s p todo st, AtHead c k s (p :: todo) st →
    Eventually c.E.tr (fun st' ↦ AtTop c k s (p :: todo) st' ∨ Stp st') st
  done : ∀ st, AtHead c k s' [] st → Eventually c.E.tr (fun st' ↦ Fin st' ∨ Stp st') st
  pop : ∀ s p todo st, AtTop c k s (p :: todo) st →
    Eventually c.E.tr
      (fun st' ↦ AtElem c k (s.clearLinks p) todo (s.seg.links p) st' ∨ Stp st') st
  store : ∀ s todo p rest st, Fine c.E s todo (p :: rest) → AtElem c k s todo (p :: rest) st →
    Eventually c.E.tr (fun st' ↦ AtElem c k (s.store p c.v).2
      (if (s.store p c.v).1 then p :: todo else todo) rest st' ∨ Stp st') st
  free : ∀ s todo st, AtElem c k s todo [] st →
    Eventually c.E.tr (fun st' ↦ AtHead c k s todo st' ∨ Stp st') st

end

public section

variable [Host] {c : SCtx} {k : Nat} {Stp Fin : MachineState → Prop} {s' : SegMem GPow}

/-- **A pass's cells**: from the links `rest` left, the free with the model's `spreadTo`. -/
theorem pass_run (P : Pieces c k Stp Fin s') : ∀ (rest todo : List Nat) (s : SegMem GPow) st,
    Fine c.E s todo rest → AtElem c k s todo rest st → Eventually c.E.tr (fun st' ↦
      AtElem c k (spreadTo c.v rest (todo, s)).2 (spreadTo c.v rest (todo, s)).1 [] st' ∨ Stp st') st
  | [], _, _, _, _, h => .done _ (.inl h)
  | p :: rest, todo, s, st, hJ, h => (P.store s todo p rest st hJ h).bindR fun st1 h1 ↦
      h1.elim (fun h1 ↦ by rw [SegMem.spreadTo_cons]; exact pass_run P rest _ _ st1 (hJ.store _) h1)
        fun hs ↦ .done _ (.inr hs)

/-- **The loop from the pop**, given the loop from the head of what the pass leaves. -/
theorem top_run (P : Pieces c k Stp Fin s') {p : Nat} {todo : List Nat} {s : SegMem GPow}
    (hJ : Fine c.E s (p :: todo) []) (hrec : ∀ st, AtHead c k (spreadTo c.v (s.seg.links p) (todo, s.clearLinks p)).2
      (spreadTo c.v (s.seg.links p) (todo, s.clearLinks p)).1 st →
      Eventually c.E.tr (fun st' ↦ Fin st' ∨ Stp st') st) :
    ∀ st, AtTop c k s (p :: todo) st → Eventually c.E.tr (fun st' ↦ Fin st' ∨ Stp st') st :=
  fun st h ↦ (P.pop s p todo st h).bindR fun st1 h1 ↦ h1.elim (fun h1 ↦
    (pass_run P _ _ _ st1 hJ.pop h1).bindR fun st2 h2 ↦ h2.elim (fun h2 ↦
      (P.free _ _ st2 h2).bindR fun st3 h3 ↦ h3.elim (hrec st3) fun hs ↦ .done _ (.inr hs))
      fun hs ↦ .done _ (.inr hs)) fun hs ↦ .done _ (.inr hs)

/-- **The loop from the head**, the model's loop ending in `s'`. -/
theorem head_run (P : Pieces c k Stp Fin s') {todo : List Nat} {s : SegMem GPow}
    (h : SpreadsTo c.v todo s s') :
    Fine c.E s todo [] → ∀ st, AtHead c k s todo st → Eventually c.E.tr (fun st' ↦ Fin st' ∨ Stp st') st := by
  induction h with
  | done s => exact fun _ st h ↦ P.done st h
  | step _ ih =>
    exact fun hJ st h ↦ (P.top _ _ _ st h).bindR fun st1 h1 ↦
      h1.elim (top_run P hJ (ih P (hJ.pop.pass _)) st1) fun hs ↦ .done _ (.inr hs)

/-- **The loop from the pop**, the model's loop ending in `s'`. -/
theorem loop_run (P : Pieces c k Stp Fin s') {p : Nat} {todo : List Nat} {s : SegMem GPow}
    (h : SpreadsTo c.v (p :: todo) s s') (hJ : Fine c.E s (p :: todo) []) :
    ∀ st, AtTop c k s (p :: todo) st →
      Eventually c.E.tr (fun st' ↦ Fin st' ∨ Stp st') st := by
  cases h with
  | step h => exact top_run P hJ (head_run P h (hJ.pop.pass _))

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
