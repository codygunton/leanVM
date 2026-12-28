module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Loop

/-!
# `Mem::spread` (x86-64): a pass

From the pop (`AtTop`), a pass pops the stack's top `p`, moves `p`'s links out of the table into a `Vec<u32>` (none when `p`
has no entry), and stores `v` in each linked cell (`.LMemSpread_21`, directive `144`, R13 the byte
offset of the next), pushing those that were linked; then (`.LMemSpread_34`, `215`) frees the
moved `Vec` and goes back to the head.

`Elem c s th todo mh ps i m`: the head's facts (`Head`) with the stack `todo`, the moved `Vec`
`mh` holding `ps` (capacity at the frame's `8`, pointer at `24`), RBX its length in bytes, R13 the
`i`th cell's offset. `ElemAt c k x todo rest st`: the machine there, `rest` the cells left, at `144`
or, none left, at `215`.

`pass_ok`, `pass_err`: from the pop (`Pop`), each store (`StoreOk`, `StoreErr`) and the free
(`Free`), a pass as `Loop` asks it (`PassOk`, `PassErr`), by an induction on the cells left that
follows `Mem.spreadTo`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **A cell of a pass's moved `Vec`**: the head's facts with the stack `todo` (the run's invariant
holding the stack's and the moved `Vec`'s blocks), the moved `Vec` `mh` holding the cells `ps`
(each a `u32`), its capacity and pointer in the frame; with a cell left, RBX `4 |ps|` and R13 `4 i`
(at the free, the miss and an empty `Vec` leave them unset). -/
structure Elem [Kraken.Labels] (c : SCtx) (s : St) (th : VecHdr) (todo : List Nat) (mh : VecHdr)
    (ps : List Nat) (i : Nat) (m : MachineData) : Prop where
  inv : SInv c s (th.block 4 ++ mh.block 4) m
  regs : BodyRegs c m
  rbp : reg m .rbp = BitVec.ofNat 64 todo.length
  out : WordAt m.dmem (c.F + 56#64) 8 c.out.toNat
  v : VFrame c m.dmem
  stack : TodoAt c th todo m.dmem
  saved : Saved0 c m.dmem
  cells : ∀ p ∈ todo, p < 2 ^ 32
  cap : WordAt m.dmem (c.F + 8#64) 8 mh.cap.toNat
  ptr : WordAt m.dmem (c.F + 24#64) 8 mh.ptr.toNat
  len : ps.length ≤ mh.cap.toNat ∧ 4 * mh.cap.toNat < 2 ^ 63
  words : ∀ j (hj : j < ps.length), WordAt m.dmem (mh.ptr + BitVec.ofNat 64 (4 * j)) 4 ps[j]
  rbx : i < ps.length → reg m .rbx = BitVec.ofNat 64 (4 * ps.length)
  r13 : i < ps.length → reg m .r13 = BitVec.ofNat 64 (4 * i)
  le : i ≤ ps.length

variable [Host]

/-- The machine at a cell of a pass, `rest` the cells left: at `144`, or at `215` when none is. -/
def ElemAt (c : SCtx) (k : Nat) (x : Mem GPow) (todo rest : List Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + if rest = [] then 215 else 144) ∧
    ∃ s th mh ps i, s.x = x ∧ rest = ps.drop i ∧ Elem c s th todo mh ps i st.data

/-- **The pop**: from the pop with the stack `p :: todo`, the machine reaches `p`'s first cell with
its links moved out, or a stop. -/
def Pop (c : SCtx) (k : Nat) : Prop :=
  ∀ (x : Mem GPow) p todo (st : MachineState), AtTop c k x (p :: todo) st →
    Eventually (step1 Host.exe)
      (fun st' ↦ ElemAt c k (x.setLinks p []) todo (x.links p) st' ∨ AllocAbort st') st

/-- **A store that succeeds**: from the cell `p`, the store of `v` there ending in `(linked, x')`,
the machine reaches the next cell, `p` pushed when it was linked, or a stop. -/
def StoreOk (c : SCtx) (k : Nat) : Prop :=
  ∀ (x : Mem GPow) todo p ps (b : Bool) (x' : Mem GPow) (st : MachineState),
    x.store p c.v = .ok (b, x') → todo.length < 2 ^ 60 → ElemAt c k x todo (p :: ps) st →
    Eventually (step1 Host.exe)
      (fun st' ↦ ElemAt c k x' (if b then p :: todo else todo) ps st' ∨ AllocAbort st') st

/-- **A store that fails**: from the cell `p`, the store failing with `e`, the end of the error. -/
def StoreErr (c : SCtx) (k : Nat) (Post : Except Fault (Mem GPow) → MachineState → Prop) : Prop :=
  ∀ (x : Mem GPow) todo p ps (e : Fault) (st : MachineState),
    x.store p c.v = .error e → ElemAt c k x todo (p :: ps) st →
    Eventually (step1 Host.exe) (Post (.error e)) st

/-- **The free**: with no cell left, the machine frees the moved `Vec` and reaches the head, or a
stop. -/
def Free (c : SCtx) (k : Nat) : Prop :=
  ∀ (x : Mem GPow) todo (st : MachineState), ElemAt c k x todo [] st →
    Eventually (step1 Host.exe) (fun st' ↦ AtHead c k x todo st' ∨ AllocAbort st') st

end

public section

variable [Host] {c : SCtx} {k : Nat} {Post : Except Fault (Mem GPow) → MachineState → Prop}

/-- **The stores**: from the cells `rest` with the stack `todo` and the `Mem` `x`, `spreadTo` ending
in `(todo', x')`, the machine reaches the end of the cells with them, or a stop. -/
theorem stores_ok (hst : StoreOk c k) :
    ∀ (rest todo todo' : List Nat) (x x' : Mem GPow) (st : MachineState),
      Mem.spreadTo c.v rest (todo, x) = .ok (todo', x') → ∀ u, (∀ q ∈ rest, q < u) →
      todo.length + ProverAsm.Model.Execute.linkedCount x.cells u < 2 ^ 60 → ElemAt c k x todo rest st →
      Eventually (step1 Host.exe) (fun st' ↦ ElemAt c k x' todo' [] st' ∨ AllocAbort st') st
  | [], todo, todo', x, x', st, hs, _, _, _, h => by
    simp only [Mem.spreadTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact .done _ (.inl h)
  | p :: ps, todo, todo', x, x', st, hs, u, hl, hb, h => by
    rw [Mem.spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b x1 hstore
      have hc := store_count (todo := todo) (hl p List.mem_cons_self) hstore
      exact (hst x todo p ps b x1 st hstore (by omega) h).bind fun st1 h1 ↦
        h1.elim (stores_ok hst ps _ todo' x1 x' st1 hs u (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) (by omega)) fun hs1 ↦ .done _ (.inr hs1)

/-- **The stores, failing**: `spreadTo` failing with `e`, the machine reaches the end of the
error, or a stop. -/
theorem stores_err (hst : StoreOk c k) (herr : StoreErr c k Post)
    (hstop : ∀ r st, AllocAbort st → Post r st) :
    ∀ (rest todo : List Nat) (x : Mem GPow) (e : Fault) (st : MachineState),
      Mem.spreadTo c.v rest (todo, x) = .error e → ∀ u, (∀ q ∈ rest, q < u) →
      todo.length + ProverAsm.Model.Execute.linkedCount x.cells u < 2 ^ 60 → ElemAt c k x todo rest st →
      Eventually (step1 Host.exe) (Post (.error e)) st
  | [], _, _, _, _, hs, _, _, _, _ => by simp [Mem.spreadTo, pure, Except.pure] at hs
  | p :: ps, todo, x, e, st, hs, u, hl, hb, h => by
    rw [Mem.spreadTo_cons] at hs
    split at hs
    · rename_i e' hstore
      cases hs
      exact herr x todo p ps e st hstore h
    · rename_i b x1 hstore
      have hc := store_count (todo := todo) (hl p List.mem_cons_self) hstore
      exact (hst x todo p ps b x1 st hstore (by omega) h).bind fun st1 h1 ↦
        h1.elim (stores_err hst herr hstop ps _ x1 e st1 hs u (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) (by omega)) fun hs1 ↦ .done _ (hstop _ _ hs1)

/-- **A pass that succeeds**, from the pop, the stores and the free. -/
theorem pass_ok (hpop : Pop c k) (hst : StoreOk c k) (hfree : Free c k) : PassOk c k := by
  intro x p todo todo' x' st u hl hb hs h
  refine (hpop x p todo st h).bind fun st1 h1 ↦ h1.elim (fun h1 ↦ ?_) fun hs1 ↦ .done _ (.inr hs1)
  refine (stores_ok hst _ _ _ _ _ st1 hs u hl (by rwa [Mem.cells_setLinks]) h1).bind fun st2 h2 ↦
    h2.elim (fun h2 ↦ hfree x' todo' st2 h2) fun hs2 ↦ .done _ (.inr hs2)

/-- **A pass that fails**, from the pop and the stores. -/
theorem pass_err (hpop : Pop c k) (hst : StoreOk c k) (herr : StoreErr c k Post)
    (hstop : ∀ r st, AllocAbort st → Post r st) : PassErr c k Post := by
  intro x p todo e st u hl hb hs h
  exact (hpop x p todo st h).bind fun st1 h1 ↦
    h1.elim (stores_err hst herr hstop _ _ _ e st1 hs u hl (by rwa [Mem.cells_setLinks])) fun hs1 ↦ .done _ (hstop _ _ hs1)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
