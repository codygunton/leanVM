module

public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Contract.Bus.Equiv
public import ProverAsm.Model.Table.Prove
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure6Closure0Closure1
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
import ProverAsm.Heavy

/-!
# C8.08, C8.09 and C8.10: the table sumcheck
-/

namespace ProverAsm.Contract.Bus.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

abbrev tableCode : List Directive := ProverX64V3Clmul.Bus.TableSumcheckProve.code

/-! ## The entry of `table_sumcheck::prove` -/

/-- **The entry of `table_sumcheck::prove`**: its precondition, and the numbers by which no size of an allocation overflows, which would be an end without a refused allocation: a short proof; few products in
each table (`prods`), as its form grows by one term for each; and few words in each table (`size`): `TablePre` allows a height of 60, for which the weights of the first round have more than `isize::MAX` bytes.
`hole`: no byte of the hole is data memory. The claims that evaluate the columns allocate, and a claim's run asks this of the memory. -/
structure TableCall [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : TableArgs) (m : MachineData) : Prop where
  pre : TablePre rt S σ T pool wp cell sc a m
  tbs : sc.tbs 0 = tb
  threads : FewThreads T
  proof : a.ps.proof.length < 2 ^ 32
  prods : ∀ t ∈ a.ts, t.prods.length < 2 ^ 32
  size : ∀ t ∈ a.ts, t.cols.length * 2 ^ t.tau < 2 ^ 56
  hole : HoleUnmapped m.dmem

/-- **The allocations of the jobs of `table_sumcheck::prove`**: `expand`'s claims, and those of the final values with `mle_eval`, `packed_eq` and `fill_eq_table`, which they call. The other jobs allocate nothing. -/
def tableJobAllocs [Host] (calls : List LibSite) : Prop := ∃ kx km kp ke, Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code kx ∧ Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km ∧
  Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp ∧ Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code ke ∧
  calls = allocsOf ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code kx 0 ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code.length ++
    allocsOf ProverX64V3Clmul.Field.MultilinearMleEval.code km 0 ProverX64V3Clmul.Field.MultilinearMleEval.code.length ++
    allocsOf ProverX64V3Clmul.Field.MultilinearPackedEq.code kp 0 ProverX64V3Clmul.Field.MultilinearPackedEq.code.length ++
    allocsOf ProverX64V3Clmul.Field.MultilinearFillEqTable.code ke 0 ProverX64V3Clmul.Field.MultilinearFillEqTable.code.length

/-- These four call each allocation by its name. -/
theorem tableJobs_namesAllocs : NamesAllocs ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code ∧ NamesAllocs ProverX64V3Clmul.Field.MultilinearMleEval.code ∧
    NamesAllocs ProverX64V3Clmul.Field.MultilinearPackedEq.code ∧ NamesAllocs ProverX64V3Clmul.Field.MultilinearFillEqTable.code := by decide +kernel

/-- Word `o` of the body's frame, for the call entered at `m0`. -/
def tf (m0 : MachineData) (o : Nat) : BitVec 64 := areaAt m0 3840 o

/-- **A row of `table_sumcheck::prove`**: from its entry, for each call with what `need` asks, the run comes to `Cut`, or an allocation was refused: of the function, of one that it calls, or of a claim. -/
def FromTable [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) (need : TableArgs → Prop)
    (Cut : (k S : Nat) → (σ : RtState) → (T : Nat) → (pool wp : BitVec 64) → (sc : Scratches) → (a : TableArgs) → (m0 : MachineData) → MachineState → Prop) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed tableCode k → ∀ S σ T pool wp sc a m0, busStack S0 ≤ S → rt.budget = S0 → sc.off = offS → need a → TableCall rt S σ T pool wp tb cell sc a m0 →
    Eventually (step1 Host.exe) (fun st ↦ Cut k S σ T pool wp sc a m0 st ∨
      ∃ calls, tableJobAllocs calls ∧ StageStop { stageOf tableCode k 0 tableCode.length with disps := [⟨Kraken.label! tableProveLabel, calls⟩] } ⟨m0, Kraken.label! tableProveLabel⟩ st)
      ⟨m0, Kraken.label! tableProveLabel⟩

/-- **What the machine holds after `r` rounds**: what a cut keeps (`BodyKept`); the specification's transcript after the rounds; the point's buffer, whose address is at 312, with the challenges so far; and the
six inputs as they were, with the same addresses of their columns. -/
def TableRounds [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : TableArgs) (m0 : MachineData) (r : Nat) (m : MachineData) : Prop :=
  ∃ σ' lines own x sp bytes chi, BodyKept rt S σ T pool wp tb cell sc a.ps.proofBlock (a.written m0) (tf m0 0) (rbpSlots m0) m0 σ' lines own m ∧
    transcriptRun (roundsAt a r) a.ps.sponge = some (x, sp, bytes) ∧ TranscriptNow own σ' m.dmem (reg m0 .r8) a.ps sp bytes ∧
    WordAt m.dmem (tf m0 312) 8 (BitVec.toNat chi) ∧ EsAt m.dmem chi (chiOf a.n x.1) ∧ Held own chi (24 * a.n) ∧
    ∀ i < 6, TableInputAt m.dmem (off (reg m0 .rsi) (tableInputBytes * i)) (a.bufs.getD i default) (a.ts.getD i default)

/-- **C8.09, the rounds of the table sumcheck** (`table_sumcheck.rs`): from the entry of `table_sumcheck::prove` to the head of the loop over the rounds (1303) with `r` rounds done, for each round, RDX being `r`.
The second part is the place after the last round (5066).

There the transcript is the specification's after `r` rounds (`tableAt`): a round sends its message of three scalars and draws one challenge. The challenges are in the point's buffer, the last coordinate first.
At the loop's head the weights of the next round are in the `Vec` at 1280: the equality table of the bus's point without its bound coordinates.

The original columns are not written: the folds go to work tables of the function's own. What these hold after `r` rounds is a fact of the proof's invariant and not of this row: the code keeps combinations of
the folded columns, and after the last round nobody reads them. The final values are computed from the original columns (C8.10).

The one other end is a refused allocation. The run comes to the head once for each `r`. That it comes there for the first time with `r` is the end theorem's. It comes once to 5066. -/
def TableRoundLoop [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  (∀ r, FromTable rt S0 Sw tb cell offS (fun a ↦ r < a.n) fun k S σ T pool wp sc a m0 st ↦
    st.pc = Host.addrOf (k + 1303) ∧ reg st.data .rdx = BitVec.ofNat 64 r ∧ TableRounds rt S σ T pool wp tb cell sc a m0 r st.data ∧
      ∃ ptr, VecEAt st.data.dmem (tf m0 1280) ptr (eqTable (a.zeta.take (a.n - 1 - r))).toList) ∧
  FromTable rt S0 Sw tb cell offS (fun _ ↦ True) fun k S σ T pool wp sc a m0 st ↦ st.pc = Host.addrOf (k + 5066) ∧ TableRounds rt S σ T pool wp tb cell sc a m0 a.n st.data

/-- **The result of the table sumcheck at `p`**: a `Vec` of six claims, table `t`'s the values of its original columns at the first `τ_t` coordinates of `chi` (`tableClaim`); all buffers held. -/
def TableClaimsHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (chi : List E) (ts : List TableInputData) : Prop :=
  ∃ b, VecAt d p b 6 ∧ Held own b (claimsBytes * 6) ∧ ∀ i < 6, VecHeld own d (off b (claimsBytes * i)) (tableClaim chi (ts.getD i default)).1 ∧
    VecHeld own d (off b (claimsBytes * i + 24)) (tableClaim chi (ts.getD i default)).2

/-- **`table_sumcheck::prove` has returned at `st`**, from its call at `m0`. `TableReturn` says what it gives. -/
def TableBack [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : TableArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ σ' own chi sp bytes, Back rt S σ T pool wp tb cell sc a.ps.proofBlock (a.written m0) m0 σ' own st ∧
    transcriptRun (tableSumcheckA a.zeta a.ts) a.ps.sponge = some ((chi, a.ts.flatMap fun t ↦ (tableClaim chi t).2), sp, bytes) ∧ TranscriptNow own σ' st.data.dmem (reg m0 .r8) a.ps sp bytes ∧
    TableClaimsHeld own st.data.dmem (reg m0 .rdi) chi a.ts ∧
    (∀ i < 6, TableInputAt st.data.dmem (off (reg m0 .rsi) (tableInputBytes * i)) (a.bufs.getD i default) (a.ts.getD i default)) ∧
    Named own (proofFree st.data.dmem (reg m0 .r8) ++ claimsFree st.data.dmem (reg m0 .rdi))

/-- **C8.10, the tables' final values**: the whole run of `table_sumcheck::prove`.

At the return the transcript is the specification's after the whole sumcheck (`tableSumcheckA`): the rounds, then each column's value, in the order of the tables and of their columns. The result has the same
values, with each table's point, each in a block of its own, which the caller can free (`claimsFree`). They are the values of the original columns, which are as they were.

The one other end is a refused allocation. The cut is the return, so the run comes to it once. -/
def TableReturn [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  FromTable rt S0 Sw tb cell offS (fun _ ↦ True) fun _ S σ T pool wp sc a m0 st ↦
    TableBack rt S σ T pool wp tb cell sc a m0 st

end

/-! ## The checks -/

public section

/-- **`table_sumcheck::prove` calls no function in whose calls a claim registers a destructor**, so each of its ends is a refused allocation. -/
theorem table_dtors : dtorsOf tableCode 0 tableCode.length = [] := by decide +kernel

/-- The point at both ends: no challenge, all zero; all challenges, the specification's point. -/
example (n : Nat) : chiOf n [] = List.replicate n 0 := by simp [chiOf]
example (rs : List E) : chiOf rs.length rs = rs.reverse := by simp [chiOf]

/-- **Other claims do not fit**: the memory at the result fixes each table's point and values. -/
theorem tableClaims_unique {own own' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {chi chi' : List E} {ts ts' : List TableInputData} (h : TableClaimsHeld own d p chi ts)
    (h' : TableClaimsHeld own' d p chi' ts') : ∀ i < 6, tableClaim chi (ts.getD i default) = tableClaim chi' (ts'.getD i default) := by
  obtain ⟨b, hv, -, h⟩ := h
  obtain ⟨b', hv', -, h'⟩ := h'
  obtain ⟨rfl, -⟩ := ProverAsm.Contract.Layout.vec_unique hv hv'
  exact fun i hi ↦ Prod.ext (vecHeld_unique (h i hi).1 (h' i hi).1) (vecHeld_unique (h i hi).2 (h' i hi).2)

/-- **Another challenge does not fit** the point's buffer. -/
theorem chi_unique {d : DataMem} {p : BitVec 64} {n : Nat} {rs rs' : List E} (h : EsAt d p (chiOf n rs)) (h' : EsAt d p (chiOf n rs')) (hl : rs.length = rs'.length) : rs = rs' := by
  have := esAt_unique h h' (by simp [chiOf, hl])
  rw [chiOf, chiOf, hl] at this
  exact List.reverse_injective (List.append_cancel_left this)


#guard_axioms tableClaims_unique
#guard_axioms chi_unique

end

end ProverAsm.Contract.Bus.Rows
