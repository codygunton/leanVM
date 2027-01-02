module

public import ProverAsm.Contract.Bus.Rows.Kit
public import ProverAsm.Bus.X64.Balance.Stages
import ProverAsm.Heavy

/-!
# C8.02, C8.06 and C8.07: `leaf::prove_balance`
-/

namespace ProverAsm.Contract.Bus.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

abbrev balanceCode : List Directive := ProverX64V3Clmul.Bus.LeafProveBalance.code

/-! ## The entry -/

/-- The stack that `prove_balance` and all below it need, `S0` for the library. -/
def busStack (S0 : Nat) : Nat := S0 + 73728

/-- **The vtables `vs` of a function's jobs, which `drain` reads after the function wrote its frame**: off what the call writes (`rw`), off the stack, none of the runtime's, of the pool's or of the
scratches'. (`TablePre` has these clauses.) -/
def VtablesOff [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (rw : List (BitVec 64 × Nat)) (vs : List (Label × Label)) (m : MachineData) : Prop :=
  let ro := vtableRegions (dispatchVtables vs)
  RegionsRo σ m S rw ro ∧ RodataSafe σ pool wp T m.dmem ro ∧ ScratchPre T sc ro

/-- **The bytes `p` are none that a dispatch reads or that the pool's threads may write at any time**, and not the dispatcher's `IN_TASK`. So they stay across every dispatch of the call, which changes
both. -/
def ThreadsOff [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (p : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∀ q, p q → ¬ (DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) ∧ q ≠ tb + addrOf inTaskDtpoffLabel

/-- **The bus's data are those of an honest run**: the layout and the columns are the specification's witness of an execution. Of it follow the columns' lengths, the sizes' bounds, and that the push
and the pull side have the same product, by which no bounds check and no assertion of the code fails. -/
def HonestBus (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) : Prop :=
  ∃ (prog : LeanIsaProgram) (input : PublicInput) (t : LeanVM.Semantics.Execution prog) (W : Witness), witness? prog input t = some W ∧ L = W.layout ∧ cols = W.cols

/-- **The entry of `prove_balance`**: its precondition; the layout's and the columns' data of an honest run; the jobs' vtables off the call's writes; the numbers by which no size
overflows; and six clauses that the precondition does not have:

- `inputsOff`: the inputs are off the pool's memory and the threads' words. The caller gives it: the inputs lie in its live blocks and in its own frame, and the pool, its statics and the threads'
  storage are in neither;
- `inputsGot`: the inputs are in none of the runtime's GOT slots: the leaves' claims read them, and a claim's run asks it of each byte. The caller gives it: its live blocks are off the slots
  (`GotSlots`) and so is its stack (`GotOffStack`);
- `vtablesOff`: so are the jobs' vtables. The linked file gives it: they are in its read-only data, and the pool's statics are in its written data;
- `bytecode`: the bytecode's slice starts at an aligned address that is not zero. The program's `Vec` gives it, whose buffer the slice is;
- `inputsRo`: the inputs are in none of the constants, vtables and `tls_index`es that `mle_eval_par` and the pool's threads read: the call evaluates the bytecode and each committed column. The caller gives it: the
  inputs are in live heap blocks and in its own frame, which are none of the linked file's read-only data and GOT;
- `rcOff`: the `tls_index` of `IN_TASK` and the round constants, which the call only reads, are apart. `ProductsPre` asks it, and `BalancePre` says of what is only read nothing but that it is off the writes. The linked file gives it: the one is in the GOT, the other in read-only data;
- `hole`: no byte of the hole is data memory. The leaves' claims allocate, and a claim's run asks this of the memory. The caller has it (`HoleUnmapped` at its own entry, and `HoleKept`).

The conditions hold together at a state with a ready pool of two threads and the witness of an execution with one step (`Joint/States/BusCallTwo.lean`). -/
structure BalanceCall [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : BalanceArgs) (m : MachineData) : Prop where
  pre : BalancePre rt S σ T pool wp cell sc a m
  inputs : BalanceInputs rt S σ a m
  tbs : sc.tbs 0 = tb
  honest : HonestBus a.L a.colsA
  vtables : VtablesOff S σ T pool wp sc ((off (rspOf m) 8, 64) :: (reg m .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m 8))) (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables) m
  threads : FewThreads T
  proof : a.ps.proof.length < 2 ^ 32
  inputsOff : ThreadsOff σ T pool wp tb cell sc a.inputs m.dmem
  inputsGot : ∀ q, a.inputs q → GotApart q 1
  vtablesOff : ThreadsOff σ T pool wp tb cell sc (InRegions (vtableRegions (dispatchVtables (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables)))) m.dmem
  bytecode : BitVec.ofNat 64 (stackArg m 4) ≠ 0 ∧ (BitVec.ofNat 64 (stackArg m 4)).toNat % 8 = 0
  inputsRo : ∀ q, a.inputs q →
    ¬ InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))) q ∧ ¬ ThreadRo q
  hole : HoleUnmapped m.dmem
  rcOff : Apart (addrOf inTaskTlsIndexLabel) 16 ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize

/-! ## The state at a cut -/

/-- Word `o` of the body's frame, for the call entered at `m0`: six pushes and 2408 bytes. -/
def bf (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - 2456#64 + BitVec.ofNat 64 o

/-- The `ProverState` of the call. -/
def balancePs (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (stackArg m0 8)

/-- **What a cut in `prove_balance` keeps of the call `a` entered at `m0`** (`BodyKept`), RSP `δ` below the body's (`8` at a callee's entry), and the inputs. The call may take the proof's block alone. -/
structure BalanceKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : BalanceArgs) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (δ : Nat) (m : MachineData) : Prop extends
    BodyKept rt S σ T pool wp tb cell sc a.ps.proofBlock ((reg m0 .rdi, 120) :: a.ps.regions (balancePs m0)) (bf m0 0 - BitVec.ofNat 64 δ)
      [(.rbx, bf m0 2408), (.r12, bf m0 2416), (.r13, bf m0 2424), (.r14, bf m0 2432), (.r15, bf m0 2440), (.rbp, bf m0 2448)] m0 σ' lines own m where
  inputs : ∀ p, a.inputs p → m.dmem.get? p = m0.dmem.get? p

/-- **The fingerprint's draws, as the later steps read them**: the sixteen slot weights in a held block, whose address is at 592, and `β` at 1720. -/
def DrawsHeld (own : List (BitVec 64 × Nat)) (m0 : MachineData) (s : BusState) (m : MachineData) : Prop :=
  (∃ p : BitVec 64, WordAt m.dmem (bf m0 592) 8 p.toNat ∧ EsAt m.dmem p s.w ∧ s.w.length = 2 ^ LeanVM.Protocol.Verifier.busBits ∧ Held own p (24 * s.w.length)) ∧
    BytesAt m.dmem (bf m0 1720) s.beta.toBytes

/-! ## The entry of `prove_products_with` -/

/-- The product of a tree's leaves, its root. -/
def rootOf (D : Nat) (P : Array E) : E := ((treeLayers D P).getD D #[]).getD 0 0

/-- **The entry of `prove_products_with`**: its precondition; the push and the pull tree have one root, which the code asserts; the numbers by which no size overflows; and the jobs'
vtables are none of the bytes that a dispatch reads from the pool or that the pool's threads write (`vtablesOff`), so they stay across each dispatch, during which a worker can start;
and so are its constants: off the scratches, the dispatcher's `IN_TASK` and the GOT slots. `runs`: each run of ones that a tree lists ends in the tree. Without it a layer could list so many
runs that a `Vec` of them has no size, which is a panic. `small`: a tree has at most `2 ^ 56` leaves. Without it a level that is filled up with ones could need a `Vec` of no size, which is a panic too. `constantsOff`:
the constants and the `tls_index` of `WORKER_ID` are none of the bytes of `vtablesOff` either, as the claims read them while the pool runs. `hole`: no byte of the hole is data memory, which a claim's run asks. -/
structure ProductsCall [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m : MachineData) : Prop where
  pre : ProductsPre rt S σ T pool wp cell sc g m
  tbs : sc.tbs 0 = tb
  root : rootOf g.D (g.P 1) = rootOf g.D (g.P 0)
  threads : FewThreads T
  proof : g.ps.proof.length < 2 ^ 32
  vtablesOff : ∀ q, InRegions (vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))) q →
    ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  runs : ∀ t, ∀ r ∈ (g.leaves t).ones, r.2 ≤ 2 ^ g.D
  constants : ScratchPre T sc (tableRegions productsRodata ++ tlsIndexRegions [addrOf workerIdTlsIndexLabel]) ∧ ¬ InRegions (tableRegions productsRodata) (tb + addrOf inTaskDtpoffLabel) ∧
    ∀ r ∈ tableRegions productsRodata, GotApart r.1 r.2
  small : g.D ≤ 56
  constantsOff : ∀ q, InRegions (tableRegions productsRodata ++ tlsIndexRegions [addrOf workerIdTlsIndexLabel]) q → ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  hole : HoleUnmapped m.dmem

/-! ## The rows -/

/-- **The ends of a run of `prove_balance` from `s0`**: a refused allocation of the function, of a function that it calls, or of a claim of the leaves' dispatch. -/
def BalanceRefused [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  ∃ calls, leafJobAllocs calls ∧ StageStop { stageOf balanceCode k 0 balanceCode.length with disps := [⟨Kraken.label! proveBalanceLabel, calls⟩] } s0 st

/-- **A row of `prove_balance`**: from its entry, for each call, the run comes to `Cut`, or an allocation was refused. The premises are the placed code and the library's contracts (`BusCalls`). -/
def FromBalance [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat)
    (Cut : (k S : Nat) → (σ : RtState) → (T : Nat) → (pool wp : BitVec 64) → (sc : Scratches) → (a : BalanceArgs) → (m0 : MachineData) → MachineState → Prop) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed balanceCode k → ∀ S σ T pool wp sc a m0, busStack S0 ≤ S → rt.budget = S0 → sc.off = offS → BalanceCall rt S σ T pool wp tb cell sc a m0 →
    Eventually (step1 Host.exe) (fun st ↦ Cut k S σ T pool wp sc a m0 st ∨ BalanceRefused k ⟨m0, Kraken.label! proveBalanceLabel⟩ st) ⟨m0, Kraken.label! proveBalanceLabel⟩

/-- **C8.02, the draws and the leaves**: from the entry of `leaf::prove_balance` to its call of `gkr::prove_products_with` (3466).

There the prover holds the specification's state after the draws (`busAt … 0`): the sixteen slot weights, then `β`, with no draw for the count side, and the proof as it was. The argument is the three
trees of the specification's leaves at these draws (`sideLeaves`): push, pull and count, each side's blocks in the order of `stackOffsets`, padded with ones to the push side's depth. `ProductsPre` has what
each `Leaves` stores of its tree: the leaves, the products of four and of sixteen, and the runs of ones.

The one other end is a refused allocation, of this function, of one that it calls, or of a job that builds leaves (`LeafBlock::fill` allocates). That the push and the pull tree have one root, which
the next function asserts, is part of the cut: it follows from the honest run. The call is made once, so the run comes to the cut once. -/
def LeavesAtProductsCall [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  FromBalance rt S0 Sw tb cell offS fun k S σ T pool wp sc a m0 st ↦
    st.pc = Kraken.label! proveProductsLabel ∧ retOf st.data = Host.addrOf (k + 3467) ∧
      ∃ σ' lines own s sp g, BalanceKept rt S σ T pool wp tb cell sc a m0 σ' lines own 8 st.data ∧
        transcriptRun (busAt a.L a.colsA 0) a.ps.sponge = some (s, sp, []) ∧ TranscriptNow own σ' st.data.dmem (balancePs m0) a.ps sp [] ∧ DrawsHeld own m0 s st.data ∧
        ProductsCall rt (S - 2464) σ' T pool wp tb cell { sc with lines := lines } g st.data ∧
        g.D = busDepth a.L ∧ 0 < g.D ∧ g.P = sideLeaves a.L a.colsA s.w s.beta ∧ (∀ b ∈ g.taken, b ∈ own) ∧
        reg st.data .rdx = balancePs m0 ∧ g.ps.sponge = sp ∧ g.ps.proof = a.ps.proof ∧ g.ps.openings = a.ps.openings ∧
        ∃ o, o + 96 ≤ 2408 ∧ reg st.data .rdi = bf m0 o

/-! ### The decomposition -/

/-- A `Vec<ColumnClaim>` of `cs` at `p`, its buffer and the claims' points held. -/
def ClaimsHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (cs : List LeanVM.Protocol.Verifier.ColumnClaim) : Prop :=
  ∃ b, VecAt d p b cs.length ∧ Held own b (56 * cs.length) ∧ ∀ i (h : i < cs.length), ColumnClaimAt d (off b (56 * i)) cs[i] ∧ VecHeld own d (off b (56 * i)) cs[i].point

/-- **The `Vec` at `p`, of elements of `size` bytes, holds its whole block**: the buffer with the size of its capacity. A call that grows the `Vec` gives this block back. -/
def VecOwn (own : List (BitVec 64 × Nat)) (d : DataMem) (size : Nat) (p : BitVec 64) : Prop :=
  ∃ b cap, UsizeAt d p cap ∧ UsizeAt d (off p 8) (BitVec.toNat b) ∧ (cap = 0 ∨ (b, size * cap) ∈ own)

/-- A `Vec<BusForm>` of `fs` at `p`, its buffer and the forms' held. -/
def FormsHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (fs : Array BusForm) : Prop :=
  ∃ b, VecAt d p b fs.size ∧ Held own b (72 * fs.size) ∧ ∀ t (h : t < fs.size), BusFormAt d (off b (72 * t)) fs[t] ∧ VecHeld own d (off b (72 * t)) fs[t].coeffs.toList ∧
    ∃ q, VecAt d (off b (72 * t + 24)) q fs[t].prods.length ∧ Held own q (40 * fs[t].prods.length)

/-- **C8.06, the decomposition of the leaves**: from the entry of `leaf::prove_balance` to the end of the loop over the three sides (the fall-through at 5321). On the way the product trees' proof is made
(C8.05) and its point `ζ` is given.

There the prover holds the specification's state after the framework's five values (`busAt … 2`): the transcript with them, and the point. The claims are those five and no other, in the order of their
first use: the three limbs of the memory, its final counts, the bytecode's. The forms of each side are the tables' blocks at the selectors of the side's layout. A term that the verifier knows, such as the
index or the program's words, adds no claim.

The one other end is a refused allocation. The loop has its test at the end, so the run comes to the cut once, after the third side. -/
def DecompositionLoop [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  FromBalance rt S0 Sw tb cell offS fun k S σ T pool wp sc a m0 st ↦
    st.pc = Host.addrOf (k + 5321) ∧ ∃ σ' lines own s sp bytes, BalanceKept rt S σ T pool wp tb cell sc a m0 σ' lines own 0 st.data ∧
      transcriptRun (busAt a.L a.colsA 2) a.ps.sponge = some (s, sp, bytes) ∧ TranscriptNow own σ' st.data.dmem (balancePs m0) a.ps sp bytes ∧ DrawsHeld own m0 s st.data ∧
      VecHeld own st.data.dmem (bf m0 1392) s.point ∧ ClaimsHeld own st.data.dmem (bf m0 248) (busProofOf a s).claims ∧
      ∀ l < 3, FormsHeld own st.data.dmem (bf m0 (1888 + 24 * l)) (sideForms a s l)

/-- **`leaf::prove_balance` has returned at `st`**, from its call at `m0`. `BytecodeShareReturn` says what it gives. -/
def BalanceBack [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : BalanceArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ σ' own s sp bytes, Back rt S σ T pool wp tb cell sc a.ps.proofBlock ((reg m0 .rdi, 120) :: a.ps.regions (balancePs m0)) m0 σ' own st ∧
    transcriptRun (busAt a.L a.colsA 3) a.ps.sponge = some (s, sp, bytes) ∧ TranscriptNow own σ' st.data.dmem (balancePs m0) a.ps sp bytes ∧
    ClaimsHeld own st.data.dmem (reg m0 .rdi) (busProofOf a s).claims ∧ VecHeld own st.data.dmem (off (reg m0 .rdi) 24) s.point ∧
    (∀ l < 3, FormsHeld own st.data.dmem (off (reg m0 .rdi) (48 + 24 * l)) (sideForms a s l)) ∧
    Named own (proofFree st.data.dmem (balancePs m0) ++ busFree st.data.dmem (reg m0 .rdi)) ∧ VecOwn own st.data.dmem 56 (reg m0 .rdi)

/-- **C8.07, the bytecode's share and the bus's return**: the whole run of `leaf::prove_balance`.

At the return the transcript is the specification's after the whole bus phase (`busAt … 3`, which is `busFast`): the share, the four rounds over the slots, the program's last value. The result holds the five
claims, the point and the three sides' forms (`busProofOf`), each in a block of its own, which the caller can free (`busFree`); the claims' `Vec` holds its whole block (`VecOwn`), as the caller grows it. The program's last value is in the proof's bytes and no claim of the result: it is public.

The one other end is a refused allocation. The cut is the return, so the run comes to it once. -/
def BytecodeShareReturn [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  FromBalance rt S0 Sw tb cell offS fun _ S σ T pool wp sc a m0 st ↦
    BalanceBack rt S σ T pool wp tb cell sc a m0 st

end

/-! ## The checks -/

public section

/-- **`prove_balance` calls no function in whose calls a claim registers a destructor**, so each of its ends is a refused allocation. -/
theorem balance_dtors : dtorsOf balanceCode 0 balanceCode.length = [] := by decide +kernel

/-- **Other claims do not fit**: the memory at a `Vec` of claims holds one list of columns, points and values. -/
theorem claims_unique {own own' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {cs cs' : List LeanVM.Protocol.Verifier.ColumnClaim} (h : ClaimsHeld own d p cs) (h' : ClaimsHeld own' d p cs') : cs = cs' := by
  obtain ⟨b, hv, -, hc⟩ := h
  obtain ⟨b', hv', -, hc'⟩ := h'
  obtain ⟨rfl, hl⟩ := ProverAsm.Contract.Layout.vec_unique hv hv'
  refine List.ext_getElem hl fun i h1 h2 ↦ ?_
  obtain ⟨⟨-, u, v⟩, w⟩ := hc i h1
  obtain ⟨⟨-, u', v'⟩, w'⟩ := hc' i h2
  have e1 := vecHeld_unique w w'
  have e2 := ProverAsm.Contract.Layout.usize_unique u u'
  have e3 := ProverAsm.Contract.Layout.eBytes_unique v v'
  revert e1 e2 e3
  generalize cs[i] = x; generalize cs'[i] = y
  intro e1 e2 e3
  cases x; cases y; simp_all

open ProverAsm.Contract.Bus (transcriptRun_bind)

/-- **Balanced leaves have one root**: a tree's root is the product of its leaves, so two sides that hold the same leaves in another order have the same root. -/
theorem root_of_perm {D : Nat} {P Q : Array E} (hP : P.size = 2 ^ D) (h : P.toList.Perm Q.toList) : rootOf D Q = rootOf D P := by
  have key : ∀ (D : Nat) (P : Array E), P.size = 2 ^ D → rootOf D P = P.toList.prod := by
    intro D
    induction D with
    | zero =>
      intro P hP
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (show P.toList.length = 1 by simpa using hP)
      have : P = #[x] := Array.toList_inj.mp hx
      subst this
      simp [rootOf, treeLayers]
    | succ D ih =>
      intro P hP
      have h1 : rootOf (D + 1) P = rootOf D (mulPairsA P) := by simp [rootOf, treeLayers]
      rw [h1, ih (mulPairsA P) (by simp [mulPairsA, hP, Nat.pow_succ])]
      have h2 : ∀ (n : Nat) (l : List E) (hl : l.length = 2 * n), (List.ofFn fun i : Fin n ↦ l[2 * i.1]'(by omega) * l[2 * i.1 + 1]'(by omega)).prod = l.prod := by
        intro n
        induction n with
        | zero => intro l hl; match l, hl with | [], _ => rfl
        | succ n ihn =>
          intro l hl
          match l, hl with
          | x :: y :: l, hl =>
            simp only [List.ofFn_succ, List.prod_cons]
            have := ihn l (by simp at hl; omega)
            simp only [Fin.val_zero, Nat.mul_zero, List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ, Fin.val_succ]
            rw [← mul_assoc, ← this]
            rfl
      have h3 := h2 (P.size / 2) P.toList (by rw [Array.length_toList, hP, Nat.pow_succ]; omega)
      rw [← h3]
      simp [mulPairsA]
  rw [key D P hP, key D Q (by rw [← Array.length_toList, ← h.length_eq, Array.length_toList, hP])]
  exact h.symm.prod_eq

/-- **Other draws do not fit**: the memory at the cut holds one list of weights and one `β`, so a prover that draws a weight less, or `β` first, is not in the state that the row names. -/
theorem draws_unique {own own' : List (BitVec 64 × Nat)} {m0 m : MachineData} {s s' : BusState} (h : DrawsHeld own m0 s m) (h' : DrawsHeld own' m0 s' m) : s.w = s'.w ∧ s.beta = s'.beta := by
  obtain ⟨⟨p, hp, hw, hl, -⟩, hb⟩ := h
  obtain ⟨⟨p', hp', hw', hl', -⟩, hb'⟩ := h'
  obtain rfl := BitVec.eq_of_toNat_eq (hp.2.symm.trans hp'.2)
  exact ⟨esAt_unique hw hw' (hl.trans hl'.symm), ProverAsm.Contract.Layout.eBytes_unique hb hb'⟩

/-- A rows' transcript is one: the specification's run from the call's sponge gives one state, one sponge and the bytes. -/
theorem state_unique {L : LeanVM.Protocol.Verifier.Layout} {cols : Array (Array K)} {l : Nat} {sp : Sponge} {x y : BusState × Sponge × List UInt8}
    (h : transcriptRun (busAt L cols l) sp = some x) (h' : transcriptRun (busAt L cols l) sp = some y) : x = y := Option.some.inj (h.symm.trans h')

/-- **The draws are seventeen challenges and no more**, and send nothing: the run exists from each sponge. -/
theorem draws_run (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (sp : Sponge) : ∃ s sp', transcriptRun (busAt L cols 0) sp = some (s, sp', []) ∧ s.w.length = 16 ∧ s.point = [] := by
  have key : ∀ (n : Nat) (sp : Sponge), ∃ xs sp', transcriptRun (Script.sampleN n) sp = some (xs, sp', []) ∧ xs.length = n := by
    intro n
    induction n with
    | zero => exact fun sp ↦ ⟨[], sp, rfl, rfl⟩
    | succ n ih =>
      intro sp
      obtain ⟨xs, sp', h, hl⟩ := ih (ProverAsm.Statement.Transcript.sampled sp).2
      refine ⟨(ProverAsm.Statement.Transcript.sampled sp).1 :: xs, sp', ?_, by simp [hl]⟩
      show transcriptRun (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) sp = _
      rw [transcriptRun_bind]
      show ((transcriptRun ((Script.sampleN n).bind fun xs ↦ .ret ((ProverAsm.Statement.Transcript.sampled sp).1 :: xs)) (ProverAsm.Statement.Transcript.sampled sp).2).map _) = _
      rw [transcriptRun_bind, h]
      rfl
  obtain ⟨xs, sp', h, hl⟩ := key 16 sp
  refine ⟨⟨xs, (ProverAsm.Statement.Transcript.sampled sp').1, [], []⟩, (ProverAsm.Statement.Transcript.sampled sp').2, ?_, hl, rfl⟩
  rw [busAt, show 2 ^ LeanVM.Protocol.Verifier.busBits = 16 from rfl, transcriptRun_bind, h]
  rfl


#guard_axioms root_of_perm
#guard_axioms draws_unique
#guard_axioms draws_run
#guard_axioms claims_unique

end

end ProverAsm.Contract.Bus.Rows
