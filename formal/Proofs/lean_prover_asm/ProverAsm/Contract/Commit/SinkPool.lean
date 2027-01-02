module

public import ProverAsm.Contract.Commit.SinkOnce
public import ProverAsm.Contract.Commit.SinkPos
public import ProverAsm.Runtime.SlotJob
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A dispatch whose claims call the sink on their blocks

`SinkCodeStepsOnce` is the sink's contract for one call. `CodeSteps` is what the pool's machine asks of a whole claim.
`codeSteps_of_sink` goes from the first to the second, for a claim that runs its own code (the trampoline), calls the
sink on its first block, runs its own code again, and so on.

- `SinkParts`: the sink's representation, sets, segments and boundaries, in one record.
- `SinkTramp`: the same for the claim's own code: its boundaries (`Own`), what it needs while a call runs (`Frm`), its
  state when it has returned (`Fin`), its sets, the bytes that it needs unchanged while it waits, and what it leaves.
- `TrampOk`: the premises on them. They are the proof obligations of the function that dispatches.
- `poolAt`, `poolRd`, `poolWr`, `poolPriv`, `poolRep`, `poolFin`: the fields of `CodeSteps`, by the claim's position
  (`SinkPos`).
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## The parts -/

/-- The ghost state at the entry of the dispatch. -/
abbrev entGhost (D : Disp) : Ghost := ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩

/-- **The sink's part**: the arguments of `SinkCodeStepsOnce`. -/
structure SinkParts (Loc : Type) where
  S : Nat
  sink : Sink
  j : SinkJob
  J : BitVec 64 → Prop
  Ro : BitVec 64 → Prop
  H : DataMem → List (BitVec 64 × Nat)
  first : Nat
  k : Nat
  blk : Nat → List K
  L : DataMem → List (BitVec 64 × Nat)
  W : BitVec 64 → Prop
  bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)
  Op : Loc → Prop
  Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop
  Bl : Claim → Nat → Loc → Prop
  Rd : Claim → Nat → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Wr : Claim → Nat → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Priv : Claim → Nat → Nat → Option OnceRun → MachineState → BitVec 64 → Prop
  segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))
  At : Claim → Nat → MachineData → Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop

/-- **The claim's own part**, entered from `m0`. Block `i = c.stop` stands for the code after the last call.

- `np c i`, `ne c`: the number of own segments before the call for block `i`, and after the last call;
- `Own c m0 i e`: the claim is at its own segment `e` before block `i`;
- `Frm c m0 i m1`: what the claim needs of memory while the call for block `i`, entered from `m1`, runs;
- `Fin c m0`: the claim has returned; `Left c`: what it leaves for the end, on the bytes `Keep c`;
- `RdO`, `WrO`: the own segments' sets. They read the ghost state only by the worker's own blocks;
- `PrO`, `PrF`: the shared bytes that the claim needs unchanged while it waits, in its own code and in a call;
- `PrE`: the same for a claim that has returned, while its worker takes no other claim;
- `Ent c m0 i`: RSP and RDX at the entry of the call for block `i`;
- `Glob`: what holds of memory and the ghost state between any two moves. -/
structure SinkTramp (Loc : Type) where
  np : Claim → Nat → Nat
  ne : Claim → Nat
  Own : Claim → MachineData → Nat → Nat → Ghost → MachineState → DataMem × (Claim → Loc) → Prop
  Frm : Claim → MachineData → Nat → MachineData → Ghost → DataMem → DataMem × (Claim → Loc) → Prop
  Fin : Claim → MachineData → Ghost → MachineState → DataMem × (Claim → Loc) → Prop
  RdO : Claim → MachineData → Nat → Nat → List (BitVec 64 × Nat) → BitVec 64 → Prop
  WrO : Claim → MachineData → Nat → Nat → List (BitVec 64 × Nat) → BitVec 64 → Prop
  PrO : Claim → MachineData → Nat → Nat → Ghost → BitVec 64 → Prop
  PrF : Claim → MachineData → Nat → Ghost → BitVec 64 → Prop
  PrE : Claim → Ghost → BitVec 64 → Prop
  Ent : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineData
  Glob : DataMem → Ghost → DataMem × (Claim → Loc) → Prop
  Keep : Claim → Ghost → BitVec 64 → Prop
  Left : Claim → Ghost → DataMem → DataMem × (Claim → Loc) → Prop

section
variable {Loc : Type} (D : Disp) (P : SinkParts Loc) (X : SinkTramp Loc) (Q : DataMem × (Claim → Loc) → Prop)

/-- The claim's positions. -/
abbrev poss (c : Claim) : List SinkPos := sinkPoss X.np X.ne (fun c i ↦ (P.segs c i).length) c

/-- Block `i` and the claim's blocks after it are ready. -/
def Later (c : Claim) (i : Nat) (d : DataMem) : Prop :=
  ∀ i', i ≤ i' → i' < c.stop → BlockReady P.j P.first P.k P.blk i' d

/-- The bytes of the rows that the call entered from `m` is handed for block `i`. -/
def RowAt (i : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (reg m .rdx) (8 * (P.blk (P.first + i * 2 ^ P.k)).length) q

/-- The call's entry `m1` has the RSP and the RDX of the claim's record. -/
def EntOk (c : Claim) (m0 : MachineData) (i : Nat) (γ : Ghost) (m1 : MachineData) : Prop :=
  rspOf m1 = rspOf (X.Ent c m0 i (γ.tok c.worker)) ∧ reg m1 .rdx = reg (X.Ent c m0 i (γ.tok c.worker)) .rdx

/-- **Shared memory represents the model's state**: the sink's representation, the heap's blocks held, the model's run
invariant, and the dispatching function's own facts. -/
def poolRep (M : DataMem) (γ : Ghost) (s : DataMem × (Claim → Loc)) : Prop :=
  P.Rep M γ s ∧ (∀ x ∈ P.H M, HeldBlock D.T γ x) ∧ Q s ∧ X.Glob M γ s

/-- The claim is at the position. -/
def posAt (c : Claim) (m0 : MachineData) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (s : DataMem × (Claim → Loc)) : SinkPos → Prop
  | .own i e => on = none ∧ ¬ P.Op (s.2 c) ∧ P.Bl c i (s.2 c) ∧ Later P c i s.1 ∧ X.Own c m0 i e γ st s
  | .call i b => ∃ m1, P.At c i m1 b γ on st s ∧ EntOk X c m0 i γ m1 ∧ X.Frm c m0 i m1 γ st.data.dmem s ∧
      Later P c (i + 1) s.1

/-- What the segment at the position reads. -/
def posRd (c : Claim) (m0 : MachineData) (γ : Ghost) (s : DataMem × (Claim → Loc)) : SinkPos → BitVec 64 → Prop
  | .own i e => X.RdO c m0 i e (γ.tok c.worker)
  | .call i b => P.Rd c i (X.Ent c m0 i (γ.tok c.worker)) b s

/-- What it writes. -/
def posWr (c : Claim) (m0 : MachineData) (γ : Ghost) (s : DataMem × (Claim → Loc)) : SinkPos → BitVec 64 → Prop
  | .own i e => X.WrO c m0 i e (γ.tok c.worker)
  | .call i b => P.Wr c i (X.Ent c m0 i (γ.tok c.worker)) b s

/-- The claim's own shared bytes that must stay unchanged while it waits at the position. -/
def posNeed (c : Claim) (m0 : MachineData) (γ : Ghost) : SinkPos → BitVec 64 → Prop
  | .own i e => X.PrO c m0 i e γ
  | .call i _ => fun q ↦ RowAt P i (X.Ent c m0 i (γ.tok c.worker)) q ∨ X.PrF c m0 i γ q

/-- The same with the sink's (`Priv`). -/
def posPriv (c : Claim) (m0 : MachineData) (γ : Ghost) (on : Option OnceRun) (st : MachineState) (p : SinkPos)
    (q : BitVec 64) : Prop :=
  posNeed P X c m0 γ p q ∨ ∃ i b, p = .call i b ∧ P.Priv c i b on st q

/-- **The claim at its boundary `e`.** -/
def poolAt (c : Claim) (m0 : MachineData) (e : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (s : DataMem × (Claim → Loc)) : Prop :=
  ClaimOf D.T D.job.tasks c ∧ rspOf m0 = D.stk c.worker ∧ poolRep D P X Q st.data.dmem γ s ∧
    ((∃ p, (poss P X c)[e]? = some p ∧ posAt P X c m0 γ on st s p) ∨
      (poss P X c)[e]? = none ∧ on = none ∧ ¬ P.Op (s.2 c) ∧ X.Fin c m0 γ st s)

/-- What the segment from boundary `e` reads. -/
def poolRd (c : Claim) (m0 : MachineData) (e : Nat) (γ : Ghost) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop :=
  ∃ p, (poss P X c)[e]? = some p ∧ posRd P X c m0 γ s p q

/-- What it writes. -/
def poolWr (c : Claim) (m0 : MachineData) (e : Nat) (γ : Ghost) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop :=
  ∃ p, (poss P X c)[e]? = some p ∧ posWr P X c m0 γ s p q

/-- What it needs unchanged there. A claim that has returned needs the bytes of its result, and `PrE`. -/
def poolPriv (c : Claim) (m0 : MachineData) (e : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (q : BitVec 64) : Prop :=
  (∃ p, (poss P X c)[e]? = some p ∧ posPriv P X c m0 γ on st p q) ∨ (poss P X c)[e]? = none ∧
    (X.Keep c γ q ∨ X.PrE c γ q)

/-- **A returned claim** has no call open, and leaves its part of the result. -/
def poolFin (c : Claim) (γ : Ghost) (M : DataMem) (s : DataMem × (Claim → Loc)) : Prop :=
  ¬ P.Op (s.2 c) ∧ X.Left c γ M s

/-- A byte that a waiting or a returned claim `c'` needs unchanged, while claim `c` moves. -/
def Needed (c c' : Claim) (γ : Ghost) (M : DataMem) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop :=
  (c.worker ≠ c'.worker ∧ ∃ m0 e p on st, (poss P X c')[e]? = some p ∧ poolAt D P X Q c' m0 e γ on st s ∧
    (∀ q, ¬ D.Local q → st.data.dmem.get? q = M.get? q) ∧ posNeed P X c' m0 γ p q) ∨ X.Keep c' γ q ∨
    c.worker ≠ c'.worker ∧ ClaimOf D.T D.job.tasks c' ∧ X.PrE c' γ q

/-- Data memory that all claims may share: none of the runtime's, freed, the pool's or a worker's own bytes. -/
def Plain [Kraken.Labels] (M : DataMem) (γ : Ghost) (q : BitVec 64) : Prop :=
  (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧ ∀ w < D.T, ¬ InWords (γ.tok w) q

/-- **What an own segment leads to**, from the state `st`: a step of the worker, which hands out no block but to the
worker, and changes memory only in the segment's write set, in the runtime's or unmapped memory, and in the worker's own
blocks; and the next position. -/
def OwnNext [Kraken.Labels] (Bad : BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (i e : Nat) (γ : Ghost)
    (st : MachineState) (s : DataMem × (Claim → Loc)) (fr : BitVec 64 → Prop) (on : Option OnceRun)
    (st' : MachineState) : Prop :=
  on = none ∧ ∃ γ', GhostStep c.worker γ γ' st.data.dmem st'.data.dmem ∧
    (∀ b, HeldBlock D.T γ' b → HeldBlock D.T γ b) ∧ (∀ q, fr q → γ'.gone q) ∧
    (∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ st.data.dmem w → AtRest D.tbs D.off γ' st'.data.dmem w) ∧
    GhostOk D.rt D.T γ' st'.data.dmem ∧ X.Glob st'.data.dmem γ' s ∧
    SameOutside st.data.dmem st'.data.dmem (fun q ↦ X.WrO c m0 i e (γ.tok c.worker) q ∨ γ.rt.own q ∨
      (st.data.dmem.get? q).isNone ∨ InWords (γ.tok c.worker) q) ∧
    match nextPos X.np X.ne (fun c i ↦ (P.segs c i).length) c (.own i e) with
    | some (.own i' e') => X.Own c m0 i' e' γ' st' s
    | some (.call i' _) => ∃ m1, st' = ⟨m1, P.sink.entry⟩ ∧ EntOk X c m0 i' γ' m1 ∧
        SinkCallAt D.rt P.S P.sink P.J P.H γ'.rt (P.first + i' * 2 ^ P.k) (P.blk (P.first + i' * 2 ^ P.k)) m1 ∧
        RtFresh P.j γ'.rt m1.dmem ∧ (∀ q, scratchRet m1 P.S q → ¬ Bad q) ∧ X.Frm c m0 i' m1 γ' m1.dmem s
    | none => X.Fin c m0 γ' st' s

/-! ## The premises -/

/-- **What the dispatching function proves of its own code and of the places of the bytes.** `R M γ s` is `poolRep`.

- the sink's heap: `reads`;
- the bytes: `loc`, `job`, `fix` (a byte of the job that no code writes can be in `Fixed`), `got`, `stk`, `ent`,
  `fresh`, `rows`;
- the own sets: `ownFoot`, `ownJob` (no byte of the job), `ownFresh`, `excl`, `need`;
- the own code: `start`, `walk`, `back` (a call has returned), `fin`;
- the moves of others and the call's own: `pool`, `frame`, `stableO`, `stableF`, `stableE`, `leftView`, `leftStable`;
- the start and the end: `init`, `final`. -/
structure TrampOk [Host] (Bad : BitVec 64 → Prop) (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (l0 : Claim → Loc) (Same : DataMem → DataMem → Prop) (Post : Ghost → DataMem → Prop) : Prop where
  np_pos : ∀ c i, 0 < X.np c i
  ne_pos : ∀ c, 0 < X.ne c
  len_pos : ∀ c i, 0 < (P.segs c i).length
  words : ∀ d, AlignedWords (P.L d)
  reads : HeapReads P.J P.H
  loc : ∀ M γ s q, poolRep D P X Q M γ s → D.Local q → (M.get? q).isSome
  job : ∀ M γ s q, poolRep D P X Q M γ s → JobByte P.J P.H M q → ¬ D.Local q ∧ Plain D M γ q
  fix : ∀ M γ s q, poolRep D P X Q M γ s → JobByte P.J P.H M q → (P.J q → ¬ P.Ro q) → ¬ D.Fixed q
  got : ∀ M γ s q, poolRep D P X Q M γ s → SinkGot q → ¬ D.Local q ∧ D.Fixed q ∧ Plain D M γ q
  stk : ∀ M γ s w q, poolRep D P X Q M γ s → w < D.T → D.Stk w q → ¬ D.Fixed q ∧ Plain D M γ q
  ent : ∀ c m0 i l q, ClaimOf D.T D.job.tasks c → rspOf m0 = D.stk c.worker → scratchRet (X.Ent c m0 i l) P.S q →
    D.Stk c.worker q
  fresh : ∀ M γ s, poolRep D P X Q M γ s → RtFresh P.j γ.rt M ∧ ∀ w < D.T, ∀ q, InWords (γ.tok w) q → P.j.Fresh q
  rows : ∀ M γ s c m0 i m1 q, poolRep D P X Q M γ s → ClaimOf D.T D.job.tasks c → X.Frm c m0 i m1 γ M s →
    EntOk X c m0 i γ m1 → RowAt P i m1 q → (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
      ¬ D.Local q ∧ (P.j.Fresh q → InWords (γ.tok c.worker) q)
  ownFoot : ∀ c m0 i e γ st s q, ClaimOf D.T D.job.tasks c → rspOf m0 = D.stk c.worker →
    poolRep D P X Q st.data.dmem γ s → X.Own c m0 i e γ st s →
    X.RdO c m0 i e (γ.tok c.worker) q ∨ X.WrO c m0 i e (γ.tok c.worker) q →
    (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
      (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧
      (X.WrO c m0 i e (γ.tok c.worker) q → ¬ D.Fixed q)
  ownJob : ∀ c m0 i e γ st s q, ClaimOf D.T D.job.tasks c → poolRep D P X Q st.data.dmem γ s →
    X.Own c m0 i e γ st s → X.RdO c m0 i e (γ.tok c.worker) q ∨ X.WrO c m0 i e (γ.tok c.worker) q →
    ¬ JobByte P.J P.H st.data.dmem q
  ownFresh : ∀ c m0 i e γ st s q, ClaimOf D.T D.job.tasks c → poolRep D P X Q st.data.dmem γ s →
    X.Own c m0 i e γ st s → X.WrO c m0 i e (γ.tok c.worker) q → ¬ D.Local q → P.j.Fresh q →
    InWords (γ.tok c.worker) q
  excl : ∀ c c' m0 m0' i i' e e' γ st st' s q, Concurrent c c' → ClaimOf D.T D.job.tasks c →
    ClaimOf D.T D.job.tasks c' → poolRep D P X Q st.data.dmem γ s → X.Own c m0 i e γ st s →
    X.Own c' m0' i' e' γ st' s → X.WrO c m0 i e (γ.tok c.worker) q → ¬ D.Local q →
    ¬ X.RdO c' m0' i' e' (γ.tok c'.worker) q ∧ ¬ X.WrO c' m0' i' e' (γ.tok c'.worker) q
  need : ∀ c c' M γ s q, ClaimOf D.T D.job.tasks c → RangesApart c c' → poolRep D P X Q M γ s → ¬ D.Local q →
    Needed D P X Q c c' γ M s q → (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok c.worker) q ∧
      ¬ JobByte P.J P.H M q ∧
      ∀ m0 i e st, st.data.dmem = M → X.Own c m0 i e γ st s → ¬ X.WrO c m0 i e (γ.tok c.worker) q
  start : ∀ c m0 γ s, ClaimOf D.T D.job.tasks c → D.first ≤ c.start →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 → rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) → poolRep D P X Q m0.dmem γ s →
    AtRest D.tbs D.off γ m0.dmem c.worker →
    (∀ c', s.2 c' ≠ l0 c' → c'.stop ≤ c.start ∧ (c'.worker = c.worker → poolFin P X c' γ m0.dmem s)) →
    X.Own c m0 c.start 0 γ ⟨m0, D.job.entry⟩ s
  walk : ∀ c m0 i e γ st s (held Sh oR oW : BitVec 64 → Prop), ClaimOf D.T D.job.tasks c →
    rspOf m0 = D.stk c.worker → PosIn X.np X.ne (fun c i ↦ (P.segs c i).length) c (.own i e) →
    poolRep D P X Q st.data.dmem γ s → Later P c i s.1 → X.Own c m0 i e γ st s →
    Eventually (RunStepIn Host.exe D.rt.loose (X.RdO c m0 i e (γ.tok c.worker)) (X.WrO c m0 i e (γ.tok c.worker)))
      (fun st₁ ↦ D.stop st₁ ∨ SegEnd Host.exe (D.rt.at γ.rt) (D.tbs c.worker) none (X.RdO c m0 i e (γ.tok c.worker))
        (X.WrO c m0 i e (γ.tok c.worker)) oR oW held Sh D.stop st₁ (OwnNext D P X Bad c m0 i e γ st s)) st
  back : ∀ c m0 i m1 γ st s, ClaimOf D.T D.job.tasks c → rspOf m0 = D.stk c.worker → c.start ≤ i → i < c.stop →
    poolRep D P X Q st.data.dmem γ s → EntOk X c m0 i γ m1 → X.Frm c m0 i m1 γ st.data.dmem s →
    st.pc = retOf m1 → rspOf st.data = rspOf m1 + 8#64 →
    SavedOff (fun q ↦ P.j.Fresh q ∧ ¬ RowAt P i m1 q) m1 st.data → st.data.df = false →
    X.Own c m0 (i + 1) 0 γ st s
  fin : ∀ c m0 γ st s, ClaimOf D.T D.job.tasks c → rspOf m0 = D.stk c.worker →
    poolRep D P X Q st.data.dmem γ s → X.Fin c m0 γ st s →
    (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      AtRest D.tbs D.off γ st.data.dmem c.worker) ∧ X.Left c γ st.data.dmem s
  pool : ∀ M M' γ s, poolRep D P X Q M γ s → D.View M M' → GhostOk D.rt D.T γ M' ∧ X.Glob M' γ s ∧
    ∀ w < D.T, AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ M' w
  frame : ∀ c m0 i m1 γ γ' M M' s s', ClaimOf D.T D.job.tasks c → rspOf m0 = D.stk c.worker →
    poolRep D P X Q M γ s → EntOk X c m0 i γ m1 → X.Frm c m0 i m1 γ M s → P.Rep M' γ' s' →
    (∀ x ∈ P.H M', HeldBlock D.T γ' x) → GhostStep c.worker γ γ' M M' → γ'.tok = γ.tok →
    (∀ q, γ'.gone q → γ.gone q) → (∀ p, InHole p → (M.get? p).isNone → (M'.get? p).isNone) →
    SameOutside M M' (fun q ↦ JobByte P.J P.H M q ∨ scratchRet m1 P.S q ∨ γ.rt.own q ∨ (M.get? q).isNone) →
    (∀ c', c' ≠ c → s'.2 c' = s.2 c') → X.Glob M' γ' s' ∧ X.Frm c m0 i m1 γ' M' s' ∧
      ∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ' M' w
  stableO : ∀ c c' m0 i e γ γ' st s s' M', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' →
    Concurrent c c' → poolRep D P X Q st.data.dmem γ s → X.Own c m0 i e γ st s → poolRep D P X Q M' γ' s' →
    GhostStep c'.worker γ γ' st.data.dmem M' →
    (∀ q, D.Local q ∨ X.PrO c m0 i e γ q → M'.get? q = st.data.dmem.get? q) →
    X.Own c m0 i e γ' ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  stableF : ∀ c c' m0 i m1 γ γ' M s s' M', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' →
    Concurrent c c' → poolRep D P X Q M γ s → X.Frm c m0 i m1 γ M s → poolRep D P X Q M' γ' s' →
    GhostStep c'.worker γ γ' M M' →
    (∀ q, D.Local q ∨ RowAt P i m1 q ∨ X.PrF c m0 i γ q → M'.get? q = M.get? q) → X.Frm c m0 i m1 γ' M' s'
  stableE : ∀ c c' m0 γ γ' st s s' M', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' →
    Concurrent c c' → poolRep D P X Q st.data.dmem γ s → X.Fin c m0 γ st s → poolRep D P X Q M' γ' s' →
    GhostStep c'.worker γ γ' st.data.dmem M' →
    (∀ q, D.Local q ∨ X.Keep c γ q ∨ X.PrE c γ q → M'.get? q = st.data.dmem.get? q) →
    X.Fin c m0 γ' ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  leftView : ∀ c M M' γ s, poolRep D P X Q M γ s → X.Left c γ M s → D.View M M' → X.Left c γ M' s
  leftStable : ∀ c c' γ γ' M M' s s', X.Left c γ M s → poolRep D P X Q M γ s → ClaimOf D.T D.job.tasks c' →
    RangesApart c c' → s'.2 c = s.2 c → poolRep D P X Q M' γ' s' → GhostStep c'.worker γ γ' M M' →
    (∀ q, ¬ D.Local q → X.Keep c γ q → M'.get? q = M.get? q) → X.Left c γ' M' s'
  init : GhostOk D.rt D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem ∧
    (∀ x ∈ P.H D.mem, HeldBlock D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ x) ∧
    X.Glob D.mem ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ (D.mem, l0)
  final : ∀ M γ s cs, poolRep D P X Q M γ s →
    (∃ d, Same d s.1 ∧ ∀ q, JobByte P.J P.H M q ∨ P.j.Fresh q → M.get? q = d.get? q) →
    (∀ b, HeldBlock D.T γ b → HeldBlock D.T (entGhost D) b ∨ b ∈ P.H M) → (∀ b ∈ P.H D.mem, b ∈ P.H M) →
    (∀ w < D.T, AtRest D.tbs D.off γ M w) → (∀ q, D.Id q → M.get? q = D.mem.get? q) →
    Tiles D.T D.first D.job.tasks cs → (∀ c ∈ cs, X.Left c γ M s) → (∀ c, s.2 c ≠ l0 c → c ∈ cs) →
    RanTo D.T steps l0 D.mem cs s → Post γ M

end

/-! ## General facts -/

theorem HeldBlock.step {T w : Nat} {γ γ' : Ghost} {d d' : DataMem} {x : BitVec 64 × Nat} (h : HeldBlock T γ x)
    (hs : GhostStep w γ γ' d d') (hw : w < T) : HeldBlock T γ' x := by
  obtain ⟨-, s2, s3, -, -, s6, -, -⟩ := hs
  refine ⟨(s3 x h.1).resolve_right (h.2 w hw), fun v hv hb ↦ ?_⟩
  by_cases e : v = w
  · rw [e] at hb
    exact (s6 x hb).elim (h.2 w hw) fun hn ↦ hn h.1
  · rw [s2 v e] at hb
    exact h.2 v hv hb

theorem ne_of_rangesApart {T n : Nat} {c c' : Claim} (hc : ClaimOf T n c') (h : RangesApart c c') : c ≠ c' := fun e ↦ by
  subst e
  have := hc.1
  rcases h with h | h <;> omega

/-- The next position after an own segment is of the same block. -/
theorem nextPos_own {np : Claim → Nat → Nat} {ne : Claim → Nat} {len : Claim → Nat → Nat} {c : Claim} {i e : Nat}
    {p : SinkPos} (h : nextPos np ne len c (.own i e) = some p) :
    p = .own i (e + 1) ∨ p = .call i 0 ∧ i < c.stop := by
  have h : (if i < c.stop then (if e + 1 < np c i then some (SinkPos.own i (e + 1)) else some (.call i 0))
      else if e + 1 < ne c then some (.own i (e + 1)) else none) = some p := h
  by_cases hi : i < c.stop
  · rw [ite_eq_left hi] at h
    by_cases he : e + 1 < np c i
    · rw [ite_eq_left he] at h
      exact .inl (Option.some.inj h).symm
    · rw [ite_eq_right he] at h
      exact .inr ⟨(Option.some.inj h).symm, hi⟩
  · rw [ite_eq_right hi] at h
    by_cases he : e + 1 < ne c
    · rw [ite_eq_left he] at h
      exact .inl (Option.some.inj h).symm
    · rw [ite_eq_right he] at h
      cases h

/-! ## The proof -/

section
variable [Host] {Loc : Type} {D : Disp} {P : SinkParts Loc} {X : SinkTramp Loc} {Q : DataMem × (Claim → Loc) → Prop}
  {Bad : BitVec 64 → Prop} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
  {Pre : DataMem → Prop} {Same : DataMem → DataMem → Prop} {Post : Ghost → DataMem → Prop}
  {c c' : Claim} {m0 m1 : MachineData} {i b e : Nat} {γ γ' : Ghost} {on : Option OnceRun} {st : MachineState}
  {s s' : DataMem × (Claim → Loc)} {M M' : DataMem} {q : BitVec 64}

omit [Host] in
theorem poolAt.pos (h : poolAt D P X Q c m0 e γ on st s) {p : SinkPos} (hp : (poss P X c)[e]? = some p) :
    posAt P X c m0 γ on st s p := by
  rcases h.2.2.2 with ⟨p', hp', h⟩ | ⟨hn, -⟩
  · obtain rfl := Option.some.inj (hp.symm.trans hp')
    exact h
  · rw [hn] at hp
    cases hp

omit [Host] in
theorem poolRd_eq {p : SinkPos} (hp : (poss P X c)[e]? = some p) :
    poolRd P X c m0 e γ s = posRd P X c m0 γ s p :=
  funext fun _ ↦ propext ⟨fun ⟨_, hp', h⟩ ↦ by rwa [Option.some.inj (hp.symm.trans hp')], fun h ↦ ⟨p, hp, h⟩⟩

omit [Host] in
theorem poolWr_eq {p : SinkPos} (hp : (poss P X c)[e]? = some p) :
    poolWr P X c m0 e γ s = posWr P X c m0 γ s p :=
  funext fun _ ↦ propext ⟨fun ⟨_, hp', h⟩ ↦ by rwa [Option.some.inj (hp.symm.trans hp')], fun h ↦ ⟨p, hp, h⟩⟩

omit [Host] in
/-- The call's stack is that of the claim's record. -/
theorem EntOk.stack (h : EntOk X c m0 i γ m1) (hq : scratchRet m1 P.S q) :
    scratchRet (X.Ent c m0 i (γ.tok c.worker)) P.S q := by
  unfold scratchRet at hq ⊢
  rwa [← h.1]

omit [Host] in
theorem EntOk.rows (h : EntOk X c m0 i γ m1) : RowAt P i m1 q ↔ RowAt P i (X.Ent c m0 i (γ.tok c.worker)) q := by
  unfold RowAt
  rw [h.2]

omit [Host] in
/-- The job's bytes and the heap are the same in two memories that agree on them. -/
theorem jobByte_same {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} (hr : HeapReads J H)
    (h : ∀ q, JobByte J H M q → M'.get? q = M.get? q) : H M' = H M ∧ ∀ q, JobByte J H M' q ↔ JobByte J H M q := by
  have e : H M' = H M := (hr M M' fun q hq ↦ (h q hq).symm).symm
  exact ⟨e, fun q ↦ by unfold JobByte; rw [e]⟩

omit [Host] in
theorem mem_getD_flat {β : Type} {l : List (List β)} {f : β} (hf : f ∈ l.getD b []) : f ∈ l.flatten := by
  rw [List.getD_eq_getElem?_getD] at hf
  cases hb : l[b]? with
  | none =>
    rw [hb] at hf
    exact absurd hf List.not_mem_nil
  | some x =>
    rw [hb] at hf
    exact List.mem_flatten.mpr ⟨x, List.mem_of_getElem? hb, hf⟩

omit [Host] in
/-- The steps of the segment at a position. -/
theorem steps_at {p : SinkPos} (hp : (poss P X c)[e]? = some p) :
    (posSegs P.segs X.np X.ne c).getD e [] = posSteps P.segs c p := by
  have hp : (sinkPoss X.np X.ne (fun c i ↦ (P.segs c i).length) c)[e]? = some p := hp
  rw [posSegs_getD, hp]

omit [Host] in
/-- **Another claim's segment** is one of the sink's, or it takes no step of the model. -/
theorem sinkSeg_of (ho : OtherSeg D.T D.job.tasks (posSegs P.segs X.np X.ne) c c' s s')
    (hne : c.worker ≠ c'.worker) : OtherSinkSeg D.T D.job.tasks P.segs c s s' := by
  obtain ⟨hcl, hra, e, rfl⟩ := ho
  cases hp : (poss P X c')[e]? with
  | none =>
    have hp' : (sinkPoss X.np X.ne (fun c i ↦ (P.segs c i).length) c')[e]? = none := hp
    refine .inl ?_
    rw [posSegs_getD, hp']
    rfl
  | some p =>
    rw [steps_at hp]
    cases p with
    | own i k => exact .inl rfl
    | call i b =>
      obtain ⟨h1, h2, -⟩ := sinkPoss_mem (Nat.le_of_lt hcl.1) hp
      exact .inr ⟨c', i, b, hcl, ⟨hne, hra⟩, h1, h2, rfl⟩

/-- What a claim that waits knows of the segment of claim `c`: a new held block comes only from a claim with its call
open. -/
abbrev poolMv (D : Disp) (P : SinkParts Loc) (c : Claim) (γ : Ghost) (s : DataMem × (Claim → Loc)) (γ' : Ghost) :
    Prop :=
  P.Op (s.2 c) ∨ ∀ b, HeldBlock D.T γ' b → HeldBlock D.T γ b

/-- **What a segment leads to**, in the form of `CodeSteps.seg`. -/
abbrev MoveTo (D : Disp) (P : SinkParts Loc) (X : SinkTramp Loc) (Q : DataMem × (Claim → Loc) → Prop) (c : Claim)
    (m0 : MachineData) (e : Nat) (γ : Ghost) (st : MachineState) (s s' : DataMem × (Claim → Loc))
    (fr : BitVec 64 → Prop) (on' : Option OnceRun) (st' : MachineState) : Prop :=
  ∃ γ', poolAt D P X Q c m0 (e + 1) γ' on' st' s' ∧ GhostStep c.worker γ γ' st.data.dmem st'.data.dmem ∧
    poolMv D P c γ s γ' ∧ (∀ q, fr q → γ'.gone q) ∧ (False → Kept st.data.dmem st'.data.dmem) ∧
    (∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ st.data.dmem w → AtRest D.tbs D.off γ' st'.data.dmem w) ∧
    ∀ c', RangesApart c c' → ∀ q, ¬ D.Local q →
      ((c.worker ≠ c'.worker ∧ ∃ m0' i' on₂ st₂, poolAt D P X Q c' m0' i' γ on₂ st₂ s ∧
        (∀ p, ¬ D.Local p → st₂.data.dmem.get? p = st.data.dmem.get? p) ∧ poolPriv P X c' m0' i' γ on₂ st₂ q) ∨
          X.Keep c' γ q) →
      st'.data.dmem.get? q = st.data.dmem.get? q

section
variable {StpS : MachineState → Prop} (h : SinkCodeStepsOnceTo StpS Bad (HeldBlock D.T (entGhost D)) (P.H D.mem)
    Host.exe D.rt P.S P.sink P.j P.J P.H
    D.T D.job.tasks P.first P.k P.blk P.L P.W steps P.bsteps l0 P.Op Pre Same P.Rep P.Bl P.Rd P.Wr P.Priv P.segs P.At)
include h

/-- The sets of a call are those of its entry. -/
theorem entRd (he : EntOk X c m0 i γ m1) : P.Rd c i (X.Ent c m0 i (γ.tok c.worker)) b s = P.Rd c i m1 b s :=
  funext fun q ↦ propext ⟨(h.sets c i _ _ b s q he.1.symm he.2.symm).1, (h.sets c i _ _ b s q he.1 he.2).1⟩

theorem entWr (he : EntOk X c m0 i γ m1) : P.Wr c i (X.Ent c m0 i (γ.tok c.worker)) b s = P.Wr c i m1 b s :=
  funext fun q ↦ propext ⟨(h.sets c i _ _ b s q he.1.symm he.2.symm).2, (h.sets c i _ _ b s q he.1 he.2).2⟩

/-- The steps of a call's segment are the claim's. -/
theorem seg_sub (hlo : c.start ≤ i) (hhi : i < c.stop) {f : DataMem × Loc → DataMem × Loc}
    (hf : f ∈ (P.segs c i).getD b []) : f ∈ steps c := by
  rw [h.split]
  refine List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hlo, by omega⟩, ?_⟩
  rw [← h.flat]
  exact mem_getD_flat hf

variable (hq : ∀ c, c.stop ≤ D.job.tasks → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s))
include hq

/-- The model's run invariant after a segment. -/
theorem seg_inv (hc : c.stop ≤ D.job.tasks) (hlo : c.start ≤ i) (hhi : i < c.stop) (hQ : Q s) :
    Q (runSteps (((P.segs c i).getD b []).map (liftStep c)) s) := by
  have key : ∀ (l : List (DataMem × Loc → DataMem × Loc)) (s : DataMem × (Claim → Loc)), (∀ f ∈ l, f ∈ steps c) →
      Q s → Q (runSteps (l.map (liftStep c)) s) := by
    intro l
    induction l with
    | nil => exact fun _ _ h ↦ h
    | cons f l ih =>
      exact fun s hl hQ ↦ ih _ (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) (hq c hc f (hl f List.mem_cons_self) s hQ)
  exact key _ s (fun _ hf ↦ seg_sub h hlo hhi hf) hQ

/-- **Another claim's segment keeps this claim's blocks ready**, and its local state. -/
theorem other_later (hr : ∀ c c', c.stop ≤ D.job.tasks → c'.stop ≤ D.job.tasks → RangesApart c c' → ∀ f ∈ steps c',
      ∀ s, Q s → Later P c c.start s.1 → Later P c c.start (liftStep c' f s).1)
    (hc : ClaimOf D.T D.job.tasks c) (ho : OtherSinkSeg D.T D.job.tasks P.segs c s s') (hQ : Q s) :
    s'.2 c = s.2 c ∧ ∀ i, c.start ≤ i → Later P c i s.1 → Later P c i s'.1 := by
  rcases ho with rfl | ⟨c', i', b', hcl, hcc, h1, h2, rfl⟩
  · exact ⟨rfl, fun _ _ h ↦ h⟩
  refine ⟨runLift_other (fun e ↦ hcc.1 (congrArg Claim.worker e)) _ s, fun i hi hL ↦ ?_⟩
  have hap : RangesApart ({ c with start := i } : Claim) c' := hcc.2.imp id fun h ↦ Nat.le_trans h hi
  have key : ∀ (l : List (DataMem × Loc → DataMem × Loc)) (s : DataMem × (Claim → Loc)), (∀ f ∈ l, f ∈ steps c') →
      Q s → Later P c i s.1 → Later P c i (runSteps (l.map (liftStep c')) s).1 := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h ↦ h
    | cons f l ih =>
      intro s hl hQ hL
      have hf := hl f List.mem_cons_self
      exact ih _ (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) (hq c' hcl.2.1 f hf s hQ)
        (hr { c with start := i } c' hc.2.1 hcl.2.1 hap f hf s hQ hL)
  exact key _ s (fun _ hf ↦ seg_sub h h1 h2 hf) hQ hL

end

section
variable {StpS : MachineState → Prop} (h : SinkCodeStepsOnceTo StpS Bad (HeldBlock D.T (entGhost D)) (P.H D.mem)
    Host.exe D.rt P.S P.sink P.j P.J P.H
    D.T D.job.tasks P.first P.k P.blk P.L P.W steps P.bsteps l0 P.Op Pre Same P.Rep P.Bl P.Rd P.Wr P.Priv P.segs P.At)
  (t : TrampOk D P X Q Bad steps l0 Same Post)
include h t

/-- **What a waiting or a returned claim needs unchanged** is no byte that a move of claim `c` can change. -/
theorem spared (hcl : ClaimOf D.T D.job.tasks c) (hR : poolRep D P X Q st.data.dmem γ s) (hra : RangesApart c c')
    (hl : ¬ D.Local q)
    (hn : (c.worker ≠ c'.worker ∧ ∃ m0' i' on₂ st₂, poolAt D P X Q c' m0' i' γ on₂ st₂ s ∧
      (∀ p, ¬ D.Local p → st₂.data.dmem.get? p = st.data.dmem.get? p) ∧ poolPriv P X c' m0' i' γ on₂ st₂ q) ∨
        X.Keep c' γ q) :
    (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok c.worker) q ∧
      ¬ JobByte P.J P.H st.data.dmem q ∧
      ∀ m0 i e, X.Own c m0 i e γ st s → ¬ X.WrO c m0 i e (γ.tok c.worker) q := by
  have fin : Needed D P X Q c c' γ st.data.dmem s q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
      ¬ InWords (γ.tok c.worker) q ∧ ¬ JobByte P.J P.H st.data.dmem q ∧
      ∀ m0 i e, X.Own c m0 i e γ st s → ¬ X.WrO c m0 i e (γ.tok c.worker) q := fun hn ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := t.need c c' _ γ s q hcl hra hR hl hn
    exact ⟨h1, h2, h3, h4, fun m0 i e ↦ h5 m0 i e st rfl⟩
  rcases hn with ⟨hne, m0', e', on₂, st₂, hat, hv, ⟨p, hp, hpr⟩ | ⟨-, hk⟩⟩ | hk
  rotate_left
  · exact hk.elim (fun hk ↦ fin (.inr (.inl hk))) fun hk ↦ fin (.inr (.inr ⟨hne, hat.1, hk⟩))
  · exact fin (.inr (.inl hk))
  rcases hpr with hpr | ⟨i, b, rfl, hpr⟩
  · exact fin (.inl ⟨hne, m0', e', p, on₂, st₂, hp, hat, hv, hpr⟩)
  obtain ⟨m1, hA, -⟩ := hat.pos hp
  obtain ⟨hj, hf, x, hx, hin⟩ := h.priv _ _ _ _ _ _ _ _ _ hA hpr
  have hG := h.ghost _ _ _ hR.1
  obtain ⟨h1, h2, -⟩ := SlotJob.live_plain hG hx.1 hin
  have htok : ¬ InWords (γ.tok c.worker) q := fun ⟨y, hy, hyq⟩ ↦ by
    have e := live_eq hG hx.1 (hG.2.1 _ hcl.2.2 y hy) hin hyq
    subst e
    exact hx.2 _ hcl.2.2 hy
  refine ⟨h1, h2, htok, fun hj' ↦ hj ?_, fun m0 i e hO hw ↦ htok (t.ownFresh c m0 i e γ st s q hcl hR hO hw hl hf)⟩
  exact ((jobByte_same t.reads fun q hq ↦ hv q (t.job _ _ _ q hR hq).1).2 q).mpr hj'

/-- **After an own segment the claim is at its next position.** -/
theorem own_next (hinv : ∀ s, Q s → P.j.Inv s.1) (hcl : ClaimOf D.T D.job.tasks c) (hrsp : rspOf m0 = D.stk c.worker)
    (hR : poolRep D P X Q st.data.dmem γ s) {k : Nat} (hp : (poss P X c)[e]? = some (.own i k))
    (hat : posAt P X c m0 γ on st s (.own i k)) {fr : BitVec 64 → Prop} {on' : Option OnceRun} {st' : MachineState}
    (hN : OwnNext D P X Bad c m0 i k γ st s fr on' st') : MoveTo D P X Q c m0 e γ st s s fr on' st' := by
  obtain ⟨rfl, γ', hg, hback, hfr, hrest, hG', hglob, hsame, hnext⟩ := hN
  obtain ⟨-, hop, hbl, hlater, hO⟩ := hat
  have hw := hcl.2.2
  have hnn : ∀ {q}, (st.data.dmem.get? q).isSome → ¬ (st.data.dmem.get? q).isNone := fun h1 h2 ↦ by
    rw [Option.isNone_iff_eq_none] at h2
    rw [h2] at h1
    cases h1
  have hjob : ∀ q, JobByte P.J P.H st.data.dmem q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨-, h1, h2, -, -, h5⟩ := t.job _ _ _ q hR hq
    refine hsame q ?_
    rintro (hb | hb | hb | hb)
    · exact t.ownJob c m0 i k γ st s q hcl hR hO (.inr hb) hq
    · exact h2 hb
    · exact hnn h1 hb
    · exact h5 _ hw hb
  have hstep : ∀ x, HeldBlock D.T γ x → HeldBlock D.T γ' x := fun x hx ↦ hx.step hg hw
  have hheap := (jobByte_same t.reads hjob).1
  have hR' : poolRep D P X Q st'.data.dmem γ' s :=
    ⟨h.reads _ _ _ _ _ hR.1 hG' hstep hback hjob, fun x hx ↦ hstep x (hR.2.1 x (hheap ▸ hx)), hR.2.2.1, hglob⟩
  refine ⟨γ', ⟨hcl, hrsp, hR', ?_⟩, hg, .inr hback, hfr, fun hf ↦ hf.elim, hrest, fun c' hra q hl hq ↦ ?_⟩
  · have hnx := sinkPoss_next hcl.1 (t.np_pos c) (t.ne_pos c) (t.len_pos c) hp
    cases hN : nextPos X.np X.ne (fun c i ↦ (P.segs c i).length) c (.own i k) with
    | none =>
      rw [hN] at hnx hnext
      exact .inr ⟨hnx, rfl, hop, hnext⟩
    | some p =>
      rw [hN] at hnx hnext
      refine .inl ⟨p, hnx, ?_⟩
      rcases nextPos_own hN with rfl | ⟨rfl, hi⟩
      · exact ⟨rfl, hop, hbl, hlater, hnext⟩
      · obtain ⟨m1, rfl, hE, hS, hF, hB, hFrm⟩ := hnext
        obtain ⟨hPr, hD, hFi⟩ := hlater i (Nat.le_refl i) hi
        exact ⟨m1, h.start c i γ' m1 s hcl (sinkPoss_mem (Nat.le_of_lt hcl.1) hp).1 hi hS hF hB hR'.1 hbl hop
          (hinv _ hR.2.2.1) hPr hD hFi, hE, hFrm, fun i' h1 h2 ↦ hlater i' (by omega) h2⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := spared h t hcl hR hra hl hq
    refine hsame q ?_
    rintro (hb | hb | hb | hb)
    · exact h5 m0 i k hO hb
    · exact h2 hb
    · exact hnn h1 hb
    · exact h3 hb

/-- **After a segment of a call the claim is at its next position**: the call's next boundary, or the claim's own code
after the call. -/
theorem call_next (hq : ∀ c, c.stop ≤ D.job.tasks → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s))
    (hcl : ClaimOf D.T D.job.tasks c) (hrsp : rspOf m0 = D.stk c.worker) (hR : poolRep D P X Q st.data.dmem γ s)
    (hp : (poss P X c)[e]? = some (.call i b)) (hA : P.At c i m1 b γ on st s) (hE : EntOk X c m0 i γ m1)
    (hF : X.Frm c m0 i m1 γ st.data.dmem s) (hL : Later P c (i + 1) s.1)
    (hs' : s' = runSteps (((P.segs c i).getD b []).map (liftStep c)) s) {fr : BitVec 64 → Prop} (hfr : ∀ q, ¬ fr q)
    {on' : Option OnceRun} {st' : MachineState} (hA' : P.At c i m1 (b + 1) γ' on' st' s')
    (hg : GhostStep c.worker γ γ' st.data.dmem st'.data.dmem) (hmv : poolMv D P c γ s γ') (htok : γ'.tok = γ.tok)
    (hgone : ∀ q, γ'.gone q → γ.gone q)
    (hhole : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone)
    (hsame : SameOutside st.data.dmem st'.data.dmem fun q ↦ JobByte P.J P.H st.data.dmem q ∨ scratchRet m1 P.S q ∨
      γ.rt.own q ∨ (st.data.dmem.get? q).isNone) : MoveTo D P X Q c m0 e γ st s s' fr on' st' := by
  obtain ⟨hlo, hhi, hb⟩ := sinkPoss_mem (Nat.le_of_lt hcl.1) hp
  have hb : b < (P.segs c i).length := hb
  have hRep := h.rep _ _ _ _ _ _ _ _ hA'
  have hheap : ∀ x ∈ P.H st'.data.dmem, HeldBlock D.T γ' x := fun x hx ↦
    (h.heap _ st.data.dmem _ _ hRep x hx).elim (fun hx ↦ (hR.2.1 x hx).step hg hcl.2.2) (·.1)
  have hoth : ∀ c', c' ≠ c → s'.2 c' = s.2 c' := fun c' hc ↦ by
    rw [hs']
    exact runLift_other hc _ s
  obtain ⟨hGl, hF', hrest⟩ := t.frame c m0 i m1 γ γ' _ _ s s' hcl hrsp hR hE hF hRep hheap hg htok hgone hhole
    hsame hoth
  have hR' : poolRep D P X Q st'.data.dmem γ' s' :=
    ⟨hRep, hheap, by rw [hs']; exact seg_inv h hq hcl.2.1 hlo hhi hR.2.2.1, hGl⟩
  have hE' : EntOk X c m0 i γ' m1 := by
    unfold EntOk
    rw [htok]
    exact hE
  have hL' : Later P c (i + 1) s'.1 := fun i' h1 h2 ↦ by
    rw [hs']
    exact h.later c i m1 b γ on st s i' hcl hlo (by omega) h2 hA (hL i' h1 h2)
  refine ⟨γ', ⟨hcl, hrsp, hR', .inl ?_⟩, hg, hmv, fun q hq ↦ (hfr q hq).elim, fun hf ↦ hf.elim, hrest,
    fun c' hra q hl hq ↦ ?_⟩
  · have hnx := sinkPoss_next hcl.1 (t.np_pos c) (t.ne_pos c) (t.len_pos c) hp
    by_cases hb' : b + 1 < (P.segs c i).length
    · have hN : nextPos X.np X.ne (fun c i ↦ (P.segs c i).length) c (.call i b) = some (.call i (b + 1)) :=
        ite_eq_left hb'
      exact ⟨_, hnx.trans hN, m1, hA', hE', hF', hL'⟩
    · have hN : nextPos X.np X.ne (fun c i ↦ (P.segs c i).length) c (.call i b) = some (.own (i + 1) 0) :=
        ite_eq_right hb'
      have e1 : b + 1 = (P.segs c i).length := by omega
      rw [e1] at hA'
      obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h.done _ _ _ _ _ _ _ hA'
      exact ⟨_, hnx.trans hN, h1, h.idle_done hA', h6, hL',
        t.back c m0 i m1 γ' st' s' hcl hrsp hlo hhi hR' hE' hF' h2 h3 h4 h5⟩
  · obtain ⟨h1, h2, -, h4, -⟩ := spared h t hcl hR hra hl hq
    refine hsame q ?_
    rintro (hb | hb | hb | hb)
    · exact h4 hb
    · exact hl (.inl (.inl ⟨_, hcl.2.2, t.ent c m0 i _ q hcl hrsp (hE.stack hb)⟩))
    · exact h2 hb
    · rw [Option.isNone_iff_eq_none] at hb
      rw [hb] at h1
      cases h1

/-- **The segments of a call**, in the form of `CodeSteps.seg`. -/
theorem call_seg (hstp : ∀ st, StpS st → D.stop st) (u : SinkWrites P.S P.J P.Ro P.L P.W P.Rep P.Wr)
    (hq : ∀ c, c.stop ≤ D.job.tasks → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s))
    (hat : poolAt D P X Q c m0 e γ on st s) (hp : (poss P X c)[e]? = some (.call i b))
    (hs' : s' = runSteps (((P.segs c i).getD b []).map (liftStep c)) s) {held Sh oR oW : BitVec 64 → Prop}
    (hh : ∀ a, held a → ∃ c' m0' i' o st', Concurrent c c' ∧ poolAt D P X Q c' m0' i' γ (some o) st' s ∧
      reg o.m .rdi = a)
    (hop : ∀ c', s.2 c' ≠ l0 c' → c' = c ∨ poolFin P X c' γ st.data.dmem s ∨ ∃ m0' i' on' st', Concurrent c c' ∧
      poolAt D P X Q c' m0' i' γ on' st' s ∧ ∀ o, on' = some o → held (reg o.m .rdi))
    (hSh : ∀ q, JobByte P.J P.H st.data.dmem q → (P.J q → ¬ P.Ro q) → Sh q)
    (hoR : ∀ q, oR q → ∃ c' m0' i' on' st', Concurrent c c' ∧ poolAt D P X Q c' m0' i' γ on' st' s ∧
      (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧ poolRd P X c' m0' i' γ s q)
    (hoW : ∀ q, oW q → ∃ c' m0' i' on' st', Concurrent c c' ∧ poolAt D P X Q c' m0' i' γ on' st' s ∧
      (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧ poolWr P X c' m0' i' γ s q) :
    Eventually (RunStepIn Host.exe D.rt.loose (poolRd P X c m0 e γ s) (poolWr P X c m0 e γ s))
      (fun st₁ ↦ D.stop st₁ ∨ SegEnd Host.exe (D.rt.at γ.rt) (D.tbs c.worker) on (poolRd P X c m0 e γ s)
        (poolWr P X c m0 e γ s) oR oW held Sh D.stop st₁ (MoveTo D P X Q c m0 e γ st s s')) st := by
  obtain ⟨m1, hA, hE, hF, hL⟩ := hat.pos hp
  obtain ⟨hcl, hrsp, hR, -⟩ := hat
  obtain ⟨-, -, hb⟩ := sinkPoss_mem (Nat.le_of_lt hcl.1) hp
  have hG := h.ghost _ _ _ hR.1
  have hfresh := t.fresh _ _ _ hR
  -- a claim with a call open is in a call of the sink
  have hopen : ∀ {c' m0' e' o st'}, poolAt D P X Q c' m0' e' γ (some o) st' s →
      ∃ i' b' m1', P.At c' i' m1' b' γ (some o) st' s := fun {c' m0' e' o st'} ha ↦ by
    rcases ha.2.2.2 with ⟨p, -, hpos⟩ | ⟨-, hn, -⟩
    · cases p with
      | own i k => cases hpos.1
      | call i b =>
        obtain ⟨m1', hA', -⟩ := hpos
        exact ⟨i, b, m1', hA'⟩
    · cases hn
  -- another claim's set, on a byte of the job
  have hrdJ : ∀ {q c' m0' e' on' st'}, JobByte P.J P.H st.data.dmem q → poolAt D P X Q c' m0' e' γ on' st' s →
      (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      poolRd P X c' m0' e' γ s q ∨ poolWr P X c' m0' e' γ s q →
      ∃ i' b' m1', P.At c' i' m1' b' γ on' st' s ∧ (poolRd P X c' m0' e' γ s q → P.Rd c' i' m1' b' s q) ∧
        (poolWr P X c' m0' e' γ s q → P.Wr c' i' m1' b' s q) := fun {q c' m0' e' on' st'} hj ha hv hq ↦ by
    have hpos : ∃ p, (poss P X c')[e']? = some p := hq.elim (fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩) fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩
    obtain ⟨p, hp'⟩ := hpos
    have hpa := ha.pos hp'
    rw [poolRd_eq hp', poolWr_eq hp'] at hq ⊢
    cases p with
    | own i k =>
      exact (t.ownJob c' m0' i k γ st' s q ha.1 ha.2.2.1 hpa.2.2.2.2 hq
        (((jobByte_same t.reads fun q hq ↦ hv q (t.job _ _ _ q hR hq).1).2 q).mpr hj)).elim
    | call i b =>
      obtain ⟨m1', hA', hE', -⟩ := hpa
      refine ⟨i, b, m1', hA', fun hq ↦ ?_, fun hq ↦ ?_⟩
      · rw [← entRd h hE']
        exact hq
      · rw [← entWr h hE']
        exact hq
  have hsees : SinkSees D.rt P.S P.j P.J P.H (P.blk (P.first + i * 2 ^ P.k)) γ.rt m1 st.data.dmem := by
    refine ⟨hG.1, fun x hx ↦ (hR.2.1 x hx).1, hfresh.1, ?_⟩
    rintro q (hq | hq | hq)
    · exact (t.stk _ _ _ _ q hR hcl.2.2 (t.ent c m0 i _ q hcl hrsp (hE.stack hq))).2.2.1
    · exact (t.rows _ _ _ c m0 i m1 q hR hcl hF hE hq).2.1
    · exact (t.job _ _ _ q hR hq).2.2.1
  have hWr : ∀ q, P.Wr c i m1 b s q → JobByte P.J P.H st.data.dmem q ∨ scratchRet m1 P.S q := fun q hq ↦
    (h.wrIn c i m1 b s q hq).imp_left .inl
  have hrun := h.seg c i m1 b γ on st s (D.tbs c.worker) held Sh oR oW hb hA hsees
    (fun a ha ↦ by
      obtain ⟨c', m0', e', o, st', hcc, ha', e1⟩ := hh a ha
      obtain ⟨i', b', m1', hA'⟩ := hopen ha'
      exact ⟨c', i', m1', b', o, st', hcc, hA', e1⟩)
    (fun c' ho ↦ by
      rcases hop c' fun e1 ↦ h.idle0 c' (e1 ▸ ho) with h1 | h1 | ⟨m0', e', on', st', hcc, ha', hd⟩
      · exact .inl h1
      · exact absurd ho h1.1
      · refine .inr ?_
        rcases ha'.2.2.2 with ⟨p, -, hpos⟩ | ⟨-, -, hn, -⟩
        · cases p with
          | own i k => exact absurd ho hpos.2.1
          | call i' b' =>
            obtain ⟨m1', hA', -⟩ := hpos
            cases on' with
            | none => exact absurd rfl ((h.link _ _ _ _ _ _ _ _ hA').1.mp ho)
            | some o => exact ⟨i', m1', b', o, st', hcc, hA', hd o rfl⟩
        · exact absurd ho hn)
    (fun a q ha hq ↦ hSh q (.inl (u.once a q ha hq).1) fun _ ↦ (u.once a q ha hq).2)
    (fun q hq ho ↦ by
      obtain ⟨c', m0', e', on', st', hcc, ha', hv, hr⟩ := hoR q ho
      obtain ⟨i', b', m1', hA', h1, -⟩ := hrdJ (.inl hq) ha' hv (.inl hr)
      exact ⟨c', i', m1', b', on', st', hcc, hA', h1 hr⟩)
    (fun q hq ho ↦ by
      obtain ⟨c', m0', e', on', st', hcc, ha', hv, hr⟩ := hoW q ho
      obtain ⟨i', b', m1', hA', -, h1⟩ := hrdJ (.inl hq) ha' hv (.inr hr)
      exact ⟨c', i', m1', b', on', st', hcc, hA', h1 hr⟩)
  rw [poolRd_eq hp, poolWr_eq hp]
  show Eventually (RunStepIn Host.exe D.rt.loose (P.Rd c i (X.Ent c m0 i (γ.tok c.worker)) b s)
    (P.Wr c i (X.Ent c m0 i (γ.tok c.worker)) b s)) (fun st₁ ↦ D.stop st₁ ∨ SegEnd Host.exe (D.rt.at γ.rt)
      (D.tbs c.worker) on (P.Rd c i (X.Ent c m0 i (γ.tok c.worker)) b s) (P.Wr c i (X.Ent c m0 i (γ.tok c.worker)) b s)
      oR oW held Sh D.stop st₁ (MoveTo D P X Q c m0 e γ st s s')) st
  rw [entRd h hE, entWr h hE]
  have next : ∀ {fr : BitVec 64 → Prop} {γ' on' st'}, (∀ q, ¬ fr q) → P.At c i m1 (b + 1) γ' on' st' s' →
      GhostStep c.worker γ γ' st.data.dmem st'.data.dmem → poolMv D P c γ s γ' → γ'.tok = γ.tok →
      (∀ q, γ'.gone q → γ.gone q) →
      (∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone) →
      (SameOutside st.data.dmem st'.data.dmem fun q ↦ JobByte P.J P.H st.data.dmem q ∨ scratchRet m1 P.S q ∨
        γ.rt.own q ∨ (st.data.dmem.get? q).isNone) → MoveTo D P X Q c m0 e γ st s s' fr on' st' :=
    fun hfr hA' hg hmv htok hgone hhole hsame ↦
      call_next h t hq hcl hrsp hR hp hA hE hF hL hs' hfr hA' hg hmv htok hgone hhole hsame
  subst hs'
  refine hrun.monoR fun st₁ hst ↦ ?_
  rcases hst with hst | ⟨-, x, hx, hat, hst⟩ | hst
  · exact .inl (hstp _ hst)
  · -- an atomic instruction on a word of `L`, which is the job's and in no other claim's set
    have hin : ∀ q, InRange x.1 x.2 q → InWords (P.L st.data.dmem) q := fun q hq ↦ ⟨x, hx, hq⟩
    have hxj : ∀ q, InRange x.1 x.2 q → JobByte P.J P.H st.data.dmem q := fun q hq ↦ h.words _ q (hin q hq)
    have hoff : ∀ {q c' m0' e' on' st'}, InRange x.1 x.2 q → poolAt D P X Q c' m0' e' γ on' st' s →
        (∀ p, ¬ D.Local p → st'.data.dmem.get? p = st.data.dmem.get? p) →
        ¬ (poolRd P X c' m0' e' γ s q ∨ poolWr P X c' m0' e' γ s q) := fun {q c' m0' e' on' st'} hq ha' hv ho ↦ by
      obtain ⟨i', b', m1', hA', h1, h2⟩ := hrdJ (hxj q hq) ha' hv ho
      refine h.atomicOnly _ _ _ _ _ _ _ _ q hA' (ho.imp h1 h2) ?_
      rw [h.wordsRead st.data.dmem st'.data.dmem fun q hq ↦ hv q (t.job _ _ _ q hR hq).1]
      exact hin q hq
    refine .inr (.inr (.inl ⟨x, fun a ha ↦ ?_,
      fun q hq ↦ ⟨hSh q (hxj q hq) (u.words _ _ _ q hR.1 (hin q hq)), fun ho ↦ ?_⟩, hat, .inl
      ⟨fun q hq ↦ ⟨fun ho ↦ ?_, fun a ha hw ↦ ?_, fun o ho hw ↦ ?_⟩,
        NativeRustcX64.Sym.step1_mono hst fun st' ⟨hA', hg, hsame⟩ ↦
          next (fun _ h ↦ h) hA' hg (.inr fun _ h ↦ h) rfl (fun _ h ↦ h)
            (fun p _ hn ↦ (congrArg Option.isNone (hsame p fun hb ↦ ?_)).trans hn)
            fun q hq ↦ hsame q fun hb ↦ hq ?_⟩⟩))
    · rw [List.mem_singleton.mp ha]
      exact t.words _ x hx
    · obtain ⟨c', m0', e', on', st', -, ha', hv, hw⟩ := hoW q ho
      exact hoff hq ha' hv (.inr hw)
    · obtain ⟨c', m0', e', on', st', -, ha', hv, hr⟩ := hoR q ho
      exact hoff hq ha' hv (.inl hr)
    · obtain ⟨c', m0', e', o, st', -, ha', rfl⟩ := hh a ha
      obtain ⟨i', b', m1', hA'⟩ := hopen ha'
      exact h.wordsOff _ _ _ q _ hR.1 (hin q hq) ((h.link _ _ _ _ _ _ _ _ hA').2 o rfl) hw
    · exact h.wordsOff _ _ _ q _ hR.1 (hin q hq) ((h.link _ _ _ _ _ _ _ _ hA).2 o ho) hw
    · -- what the segment and the atomic instruction write is data memory
      have hm : (st.data.dmem.get? p).isSome := by
        rcases hb.elim (hWr p) fun h ↦ .inl (hxj p h) with hb | hb
        · exact (t.job _ _ _ p hR hb).2.1
        · exact (t.stk _ _ _ _ p hR hcl.2.2 (t.ent c m0 i _ p hcl hrsp (hE.stack hb))).2.1
      rw [Option.isNone_iff_eq_none.mp hn] at hm
      cases hm
    · rcases hb with hb | hb
      · exact (hWr q hb).imp_right .inl
      · exact .inl (hxj q hb)
  · refine .inr (SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
      (fun fr on' st' ⟨hfr, γ', hA', ⟨hg, htok, hgone, hhole, hsame⟩, hmv⟩ ↦
        next hfr hA' hg hmv htok hgone hhole fun q hq ↦ hsame q fun hb ↦ hq ?_) (SegEnd.mono_stop hstp hst))
    rcases hb with hb | hb | hb | ⟨a, ha, hb⟩
    · exact (hWr q hb).imp_right .inl
    · exact .inr (.inr (.inl hb))
    · exact .inr (.inr (.inr hb))
    · exact .inl (.inl (u.once a q ha hb).1)

end

/-! ## The theorem -/

/-- **A dispatch whose claims call the sink on their blocks realizes the sink's steps**: from the sink's contract for
one call, its writes off `P.Ro` (`SinkWrites`) and the premises on the claim's own code (`TrampOk`), the fields of
`CodeSteps` for the whole claim. `hq` and `hr` are what `ReadySteps` says of the model's run invariant `Q`. -/
theorem codeSteps_of_sink
    {StpS : MachineState → Prop} (h : SinkCodeStepsOnceTo StpS Bad (HeldBlock D.T (entGhost D)) (P.H D.mem)
    Host.exe D.rt P.S P.sink P.j P.J P.H
      D.T D.job.tasks P.first P.k P.blk P.L P.W steps P.bsteps l0 P.Op Pre Same P.Rep P.Bl P.Rd P.Wr P.Priv P.segs P.At)
    (t : TrampOk D P X Q Bad steps l0 Same Post) (hstp : ∀ st, StpS st → D.stop st)
    (u : SinkWrites P.S P.J P.Ro P.L P.W P.Rep P.Wr) (hpre : Pre D.mem)
    (hQ0 : Q (D.mem, l0))
    (hinv : ∀ s, Q s → P.j.Inv s.1)
    (hq : ∀ c, c.stop ≤ D.job.tasks → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s))
    (hr : ∀ c c', c.stop ≤ D.job.tasks → c'.stop ≤ D.job.tasks → RangesApart c c' → ∀ f ∈ steps c',
      ∀ s, Q s → Later P c c.start s.1 → Later P c c.start (liftStep c' f s).1) :
    CodeSteps D False steps l0 P.j.Inv (fun c d ↦ Later P c c.start d) Post (poolRep D P X Q) (poolPriv P X)
      (poolRd P X) (poolWr P X) (posSegs P.segs X.np X.ne) (poolAt D P X Q) X.Keep (poolFin P X) (poolMv D P) := by
  constructor
  case init =>
    obtain ⟨h1, h2, h3⟩ := t.init
    exact ⟨h.init _ _ hpre h1 h2 (fun _ hb ↦ hb) rfl, h2, hQ0, h3⟩
  case ghost => exact fun M γ s hR ↦ ⟨h.ghost _ _ _ hR.1, fun q hl ↦ t.loc M γ s q hR hl⟩
  case pool =>
    intro M M' γ s hR hv
    obtain ⟨h1, h2, h3⟩ := t.pool M M' γ s hR hv
    have hj : ∀ q, JobByte P.J P.H M q → M'.get? q = M.get? q := fun q hq ↦ (hv q).1 (t.job _ _ _ q hR hq).1
    exact ⟨⟨h.reads _ _ _ _ _ hR.1 h1 (fun _ hx ↦ hx) (fun _ hx ↦ hx) hj,
      fun x hx ↦ hR.2.1 x ((jobByte_same t.reads hj).1 ▸ hx), hR.2.2.1, h2⟩, h3⟩
  case flat =>
    intro c
    rw [posSegs_flat, h.split]
    exact congrArg (fun f ↦ List.flatMap f _) (funext fun i ↦ h.flat c i)
  case start =>
    intro c m0 γ s hcl hfst hcp hrsp hid hR hrest hl0 _ hL hran
    refine ⟨hcl, hrsp, hR, .inl ⟨_, sinkPoss_zero hcl.1 (t.np_pos c) (t.ne_pos c) (t.len_pos c), rfl, ?_, ?_, hL,
      t.start c m0 γ s hcl hfst hcp hrsp hid hR hrest hran⟩⟩
    · rw [hl0]
      exact h.idle0 c
    · rw [hl0]
      exact h.bl0 c
  case rep => exact fun _ _ _ _ _ _ _ ha ↦ ha.2.2.1
  case foot =>
    intro c m0 e γ on st s q ha hq'
    have hpos : ∃ p, (poss P X c)[e]? = some p := hq'.elim (fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩) fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩
    obtain ⟨p, hp⟩ := hpos
    have hpa := ha.pos hp
    obtain ⟨hcl, hrsp, hR, -⟩ := ha
    rw [poolRd_eq hp, poolWr_eq hp] at hq'
    rw [poolWr_eq hp]
    cases p with
    | own i k => exact t.ownFoot c m0 i k γ st s q hcl hrsp hR hpa.2.2.2.2 hq'
    | call i b =>
      obtain ⟨m1, hA, hE, hF, -⟩ := hpa
      have job : P.J q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
          (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧
          (posWr P X c m0 γ s (.call i b) q → ¬ D.Fixed q) := fun hj ↦ by
        obtain ⟨h1, h3, h4, h5, h6, -⟩ := t.job _ _ _ q hR (.inl hj)
        refine ⟨h3, h4, h5, h6, fun hl ↦ absurd hl h1, fun hw ↦ ?_⟩
        have hw : P.Wr c i (X.Ent c m0 i (γ.tok c.worker)) b s q := hw
        rcases u.wr _ _ _ _ _ _ hw with hj' | hs
        · exact t.fix _ _ _ q hR (.inl hj) fun _ ↦ hj'.2
        · exact (h1 (.inl (.inl ⟨_, hcl.2.2, t.ent c m0 i _ q hcl hrsp hs⟩))).elim
      have stack : scratchRet (X.Ent c m0 i (γ.tok c.worker)) P.S q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
          ¬ γ.gone q ∧ ¬ D.Barred q ∧ (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧
          (posWr P X c m0 γ s (.call i b) q → ¬ D.Fixed q) := fun hs ↦ by
        have hk := t.ent c m0 i _ q hcl hrsp hs
        obtain ⟨h2, h3, h4, h5, h6, -⟩ := t.stk _ _ _ _ q hR hcl.2.2 hk
        exact ⟨h3, h4, h5, h6, fun _ ↦ .inl hk, fun _ ↦ h2⟩
      have write : P.Wr c i (X.Ent c m0 i (γ.tok c.worker)) b s q → P.J q ∨
          scratchRet (X.Ent c m0 i (γ.tok c.worker)) P.S q := h.wrIn _ _ _ _ _ _
      by_cases hw : P.Wr c i (X.Ent c m0 i (γ.tok c.worker)) b s q
      · exact (write hw).elim job stack
      rcases h.rdIn _ _ _ _ _ _ (hq'.resolve_right hw) with hj | hs | hx | hg
      · exact job hj
      · exact stack hs
      · obtain ⟨h1, h2, h3, h4, h5, -⟩ := t.rows _ _ _ c m0 i m1 q hR hcl hF hE (hE.rows.mpr hx)
        exact ⟨h1, h2, h3, h4, fun hl ↦ absurd hl h5, fun hw' ↦ absurd hw' hw⟩
      · obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := t.got _ _ _ q hR hg
        exact ⟨h3, h4, h5, h6, fun hl ↦ absurd hl h1, fun hw' ↦ absurd hw' hw⟩
  case seg =>
    intro c m0 e γ on st s held he ha hh hop s' oth
    have hlt : e < (poss P X c).length := by
      rw [posSegs_length] at he
      exact he
    have hp : (poss P X c)[e]? = some (poss P X c)[e] := List.getElem?_eq_getElem hlt
    generalize (poss P X c)[e] = p at hp
    have hpa := ha.pos hp
    cases p with
    | own i k =>
      have hs' : s' = s := by
        show runSteps (((posSegs P.segs X.np X.ne c).getD e []).map (liftStep c)) s = s
        rw [steps_at hp]
        rfl
      clear_value s'
      subst hs'
      obtain ⟨hcl, hrsp, hR, -⟩ := ha
      obtain rfl := hpa.1
      rw [poolRd_eq hp, poolWr_eq hp]
      exact (t.walk c m0 i k γ st s' held _ _ _ hcl hrsp (sinkPoss_mem (Nat.le_of_lt hcl.1) hp) hR hpa.2.2.2.1
        hpa.2.2.2.2).monoR fun st₁ hst ↦ hst.imp_right (SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h)
          (fun _ h ↦ h) (fun _ h ↦ h) fun fr on' st' hN ↦ own_next h t hinv hcl hrsp hR hp hpa hN)
    | call i b =>
      have hs' : s' = runSteps (((P.segs c i).getD b []).map (liftStep c)) s := by
        show runSteps (((posSegs P.segs X.np X.ne c).getD e []).map (liftStep c)) s = _
        rw [steps_at hp]
        rfl
      have hR := ha.2.2.1
      exact call_seg h t hstp u hq ha hp hs' hh hop (fun q hq hro ↦ by
        obtain ⟨h1, h3, h4, h5, h6, -⟩ := t.job _ _ _ q hR hq
        exact ⟨h1, h3, h4, h5, h6, t.fix _ _ _ q hR hq hro⟩) (fun _ ho ↦ ho) fun _ ho ↦ ho
  case excl =>
    intro c c' m0 m0' e e' γ on on' st st' s q hcc ha ha' hv hw hl
    obtain ⟨p, hp, hw⟩ := hw
    have hpa := ha.pos hp
    obtain ⟨hcl, hrsp, hR, -⟩ := ha
    have ha₂ := ha'
    obtain ⟨hcl', hrsp', hR', -⟩ := ha'
    have hloc : ∀ {c m0 i l}, ClaimOf D.T D.job.tasks c → rspOf m0 = D.stk c.worker →
        ¬ scratchRet (X.Ent c m0 i l) P.S q := fun hcl hrsp hs ↦
      hl (.inl (.inl ⟨_, hcl.2.2, t.ent _ _ _ _ q hcl hrsp hs⟩))
    refine not_or.mp fun ho ↦ ?_
    have hpos : ∃ p, (poss P X c')[e']? = some p := ho.elim (fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩) fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩
    obtain ⟨p', hp'⟩ := hpos
    have hpa' := ha₂.pos hp'
    rw [poolRd_eq hp', poolWr_eq hp'] at ho
    cases p with
    | own i k =>
      have hO := hpa.2.2.2.2
      cases p' with
      | own i' k' =>
        exact (not_or.mpr (t.excl c c' m0 m0' i i' k k' γ st st' s q hcc hcl hcl' hR hO hpa'.2.2.2.2 hw hl)) ho
      | call i' b' =>
        have hnj : ¬ P.J q := fun hj ↦ t.ownJob c m0 i k γ st s q hcl hR hO (.inr hw) (.inl hj)
        rcases ho with ho | ho
        · rcases h.rdIn _ _ _ _ _ _ ho with hj | hs | hx | hg
          · exact hnj hj
          · exact hloc hcl' hrsp' hs
          · have hn := t.need c c' _ γ s q hcl hcc.2 hR hl
              (.inl ⟨hcc.1, m0', e', _, on', st', hp', ha₂, hv, .inl hx⟩)
            exact hn.2.2.2.2 m0 i k st rfl hO hw
          · exact (t.ownFoot c m0 i k γ st s q hcl hrsp hR hO (.inr hw)).2.2.2.2.2 hw (t.got _ _ _ q hR hg).2.1
        · exact (h.wrIn _ _ _ _ _ _ ho).elim hnj (hloc hcl' hrsp')
    | call i b =>
      have hj : P.J q := (h.wrIn _ _ _ _ _ _ hw).resolve_right (hloc hcl hrsp)
      cases p' with
      | own i' k' => exact t.ownJob c' m0' i' k' γ st' s q hcl' hR' hpa'.2.2.2.2 ho (.inl hj)
      | call i' b' =>
        obtain ⟨m1, hA, hE, -⟩ := hpa
        obtain ⟨m1', hA', hE', -⟩ := hpa'
        have hw : P.Wr c i m1 b s q := by rw [← entWr h hE]; exact hw
        obtain ⟨h1, h2⟩ := h.excl _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hcc hA hA' hw (.inl hj)
        rcases ho with ho | ho
        · exact h1 (by rw [← entRd h hE']; exact ho)
        · exact h2 (by rw [← entWr h hE']; exact ho)
  case held =>
    intro c c' m0 m0' e e' γ o on st st' s q hcc ha ha' hq'
    have hA : ∃ i b m1, P.At c i m1 b γ (some o) st s := by
      rcases ha.2.2.2 with ⟨p, -, hpos⟩ | ⟨-, hn, -⟩
      · cases p with
        | own i k => cases hpos.1
        | call i b =>
          obtain ⟨m1, hA, -⟩ := hpos
          exact ⟨i, b, m1, hA⟩
      · cases hn
    obtain ⟨i, b, m1, hA⟩ := hA
    refine not_or.mp fun ho ↦ ?_
    have hpos : ∃ p, (poss P X c')[e']? = some p := ho.elim (fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩) fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩
    obtain ⟨p', hp'⟩ := hpos
    have hpa' := ha'.pos hp'
    rw [poolRd_eq hp', poolWr_eq hp'] at ho
    cases p' with
    | own i' k' =>
      exact t.ownJob c' m0' i' k' γ st' s q ha'.1 ha'.2.2.1 hpa'.2.2.2.2 ho
        (.inl (u.once _ q ((h.link _ _ _ _ _ _ _ _ hA).2 o rfl) hq').1)
    | call i' b' =>
      obtain ⟨m1', hA', hE', -⟩ := hpa'
      obtain ⟨h1, h2⟩ := h.held _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hcc hA hA' hq'
      rcases ho with ho | ho
      · exact h1 (by rw [← entRd h hE']; exact ho)
      · exact h2 (by rw [← entWr h hE']; exact ho)
  case keep =>
    intro c c' m0 e γ γ' on st s s' q ha ho hne ht
    refine ⟨fun ⟨p, hp, hq'⟩ ↦ ⟨p, hp, ?_⟩, fun ⟨p, hp, hq'⟩ ↦ ⟨p, hp, ?_⟩⟩
    all_goals
      have hpa := ha.pos hp
      cases p with
      | own i k =>
        first
          | (show X.RdO c m0 i k (γ'.tok c.worker) q; rw [ht]; exact hq')
          | (show X.WrO c m0 i k (γ'.tok c.worker) q; rw [ht]; exact hq')
      | call i b =>
        obtain ⟨m1, hA, hE, -⟩ := hpa
        have hk := h.keep _ _ _ _ _ _ _ _ s' q hA (sinkSeg_of ho hne)
        first
          | (show P.Rd c i (X.Ent c m0 i (γ'.tok c.worker)) b s' q
             rw [ht, entRd h hE]
             exact hk.1 (by rw [← entRd h hE]; exact hq'))
          | (show P.Wr c i (X.Ent c m0 i (γ'.tok c.worker)) b s' q
             rw [ht, entWr h hE]
             exact hk.2 (by rw [← entWr h hE]; exact hq'))
  case stable =>
    intro c c' m0 e γ γ' on st s s' M' ha ho _ hmv hne hR' hg _ hsame
    have hcl' := ho.1
    have hcc : Concurrent c c' := ⟨hne, ho.2.1⟩
    have hseg := sinkSeg_of ho hne
    obtain ⟨hcl, hrsp, hR, hpos⟩ := ha
    obtain ⟨hloc, hlater⟩ := other_later h hq hr hcl hseg hR.2.2.1
    have ht : γ'.tok c.worker = γ.tok c.worker := hg.2.1 _ hne
    refine ⟨hcl, hrsp, hR', ?_⟩
    rcases hpos with ⟨p, hp, hpa⟩ | ⟨hn, hon, hop, hF⟩
    rotate_left
    · exact .inr ⟨hn, hon, by rw [hloc]; exact hop, t.stableE c c' m0 γ γ' st s s' M' hcl hcl' hcc hR hF hR' hg
        fun q hq' ↦ hq'.elim (fun hl ↦ hsame q (.inl hl)) fun hk ↦ hsame q (.inr (.inr ⟨hn, hk⟩))⟩
    refine .inl ⟨p, hp, ?_⟩
    have hmine : ∀ q, posPriv P X c m0 γ on st p q → M'.get? q = st.data.dmem.get? q := fun q hq' ↦
      hsame q (.inr (.inl ⟨p, hp, hq'⟩))
    cases p with
    | own i k =>
      obtain ⟨hon, hop, hbl, hL, hO⟩ := hpa
      refine ⟨hon, by rw [hloc]; exact hop, by rw [hloc]; exact hbl,
        hlater i (sinkPoss_mem (Nat.le_of_lt hcl.1) hp).1 hL, ?_⟩
      exact t.stableO c c' m0 i k γ γ' st s s' M' hcl hcl' hcc hR hO hR' hg fun q hq' ↦
        hq'.elim (fun hl ↦ hsame q (.inl hl)) fun hq' ↦ hmine q (.inl hq')
    | call i b =>
      obtain ⟨m1, hA, hE, hF, hL⟩ := hpa
      have hlo := (sinkPoss_mem (Nat.le_of_lt hcl.1) hp).1
      have hstk : ∀ q, scratchRet m1 P.S q → D.Stk c.worker q := fun q hs ↦
        t.ent c m0 i _ q hcl hrsp (hE.stack hs)
      have hE' : EntOk X c m0 i γ' m1 := by
        unfold EntOk
        rw [ht]
        exact hE
      have hF' : X.Frm c m0 i m1 γ' M' s' :=
        t.stableF c c' m0 i m1 γ γ' _ s s' M' hcl hcl' hcc hR hF hR' hg fun q hq' ↦ by
          rcases hq' with hq' | hq' | hq'
          · exact hsame q (.inl hq')
          · exact hmine q (.inl (.inl (hE.rows.mp hq')))
          · exact hmine q (.inl (.inr hq'))
      have hsrc : ∀ q, P.j.Fresh q ∨ ¬ (γ.rt.own q ∨ InWords (γ.tok c'.worker) q) := fun q ↦ by
        by_cases hq' : γ.rt.own q ∨ InWords (γ.tok c'.worker) q
        · exact .inl (hq'.elim (fun h1 ↦ (t.fresh _ _ _ hR).1 q (.inl h1)) ((t.fresh _ _ _ hR).2 _ hcl'.2.2 q))
        · exact .inr hq'
      refine ⟨m1, ?_, hE', hF', hlater (i + 1) (by omega) hL⟩
      refine h.stable c i m1 b γ γ' on st s s' M' hA hseg hR'.1 (fun x hx ↦ hx.step hg hcl'.2.2)
        (Or.imp_left (fun ho ↦ ⟨c', fun e ↦ hne (congrArg Claim.worker e).symm, ho⟩) hmv)
        (fun q h1 h2 ↦ hg.1 q ((hsrc q).resolve_left h1) h2) (fun q hq' ↦ ?_) (fun x hx ↦ (hR'.2.1 x hx).1)
        (fun q hq' ↦ ?_) (t.fresh _ _ _ hR').1 (fun x hx ↦ ?_)
      · rcases hq' with hq' | hq' | hq'
        · exact hsame q (.inl (.inl (.inl ⟨_, hcl.2.2, hstk q hq'⟩)))
        · exact hmine q (.inl (.inl (hE.rows.mp hq')))
        · exact hmine q (.inr ⟨i, b, rfl, hq'⟩)
      · by_cases h0 : γ.rt.own q
        · exact .inl h0
        refine .inr fun hbad ↦ ?_
        have hb : (st.data.dmem.get? q).isSome ∧ ¬ InWords (γ.tok c'.worker) q := by
          rcases hbad with hb | hb | hb
          · obtain ⟨-, h3, -, -, -, h6⟩ := t.stk _ _ _ _ q hR hcl.2.2 (hstk q hb)
            exact ⟨h3, h6 _ hcl'.2.2⟩
          · have hx := t.rows _ _ _ c m0 i m1 q hR hcl hF hE hb
            have hn := t.need c' c _ γ s q hcl' (rangesApart_symm ho.2.1) hR hx.2.2.2.2.1
              (.inl ⟨Ne.symm hne, m0, e, _, on, st, hp, ⟨hcl, hrsp, hR, .inl ⟨_, hp, m1, hA, hE, hF, hL⟩⟩,
                fun _ _ ↦ rfl, .inl (hE.rows.mp hb)⟩)
            exact ⟨hx.1, hn.2.2.1⟩
          · obtain ⟨-, h3, -, -, -, h6⟩ := t.job _ _ _ q hR hb
            exact ⟨h3, h6 _ hcl'.2.2⟩
        rcases hg.2.2.2.1 q hq' with h1 | h1 | h1
        · exact h0 h1
        · rw [Option.isNone_iff_eq_none] at h1
          rw [h1] at hb
          cases hb.1
        · exact hb.2 h1
      · refine (h.heap M' st.data.dmem γ' s' hR'.1 x hx).imp_right fun ⟨hx1, hx2⟩ q hin hbad ↦ ?_
        rcases hbad with hb | hb
        · exact (t.job _ _ _ q hR' (.inr ⟨x, hx, hin⟩)).1 (.inl (.inl ⟨_, hcl.2.2, hstk q hb⟩))
        · obtain ⟨y, hy, hyq⟩ := (t.rows _ _ _ c m0 i m1 q hR' hcl hF' hE' hb).2.2.2.2.2 (hx2 q hin)
          have hG' := h.ghost _ _ _ hR'.1
          have e1 := live_eq hG' hx1.1 (hG'.2.1 _ hcl.2.2 y hy) hin hyq
          subst e1
          exact hx1.2 _ hcl.2.2 hy
  case done =>
    intro c m0 γ on st s ha
    rcases ha.2.2.2 with ⟨p, hp, -⟩ | ⟨-, hon, hop, hF⟩
    · rw [posSegs_length, List.getElem?_eq_none (Nat.le_refl _)] at hp
      cases hp
    · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := t.fin c m0 γ st s ha.1 ha.2.1 ha.2.2.1 hF
      exact ⟨⟨hon, h1, h2, h3, h4, h5⟩, hop, h6⟩
  case finView => exact fun c M M' γ s hR hf hv ↦ ⟨hf.1, t.leftView c M M' γ s hR hf.2 hv⟩
  case finStable =>
    intro c c' γ γ' M M' s s' hf hR ho hR' hg _ hk
    have hloc : s'.2 c = s.2 c := by
      obtain ⟨hcl, hra, e, rfl⟩ := ho
      exact runLift_other (ne_of_rangesApart hcl hra) _ s
    exact ⟨by rw [hloc]; exact hf.1, t.leftStable c c' γ γ' M M' s s' hf.2 hR ho.1 ho.2.1 hloc hR' hg hk⟩
  case final =>
    intro M γ s cs hR hrest hid htile hfin hran hto
    have hn : ∀ c, ¬ P.Op (s.2 c) := fun c hop ↦ by
      by_cases hc : s.2 c = l0 c
      · exact h.idle0 c (hc ▸ hop)
      · exact (hfin c (hran c hc)).1 hop
    exact t.final M γ s cs hR (h.final M γ s hR.1 hn) (h.known M γ s hR.1 hn) (h.old M γ s hR.1) hrest hid
      htile (fun c hc ↦ (hfin c hc).2) hran hto

end

end

#guard_axioms spared
#guard_axioms own_next
#guard_axioms call_next
#guard_axioms call_seg
#guard_axioms codeSteps_of_sink

end ProverAsm.Contract.Commit
