module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Dispatch
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
public import ProverAsm.Model.KeccakGkr.Power.RowMaps
public import ProverAsm.Runtime.X64.StageStop
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1

/-!
# `Layer::table`'s pass closure: its contract (x86-64)

`ProverSumsClosure1` is `Round::pass`' claim closure (`Pass.Contract`) as `Layer::table` calls it
(`keccak_gkr/src/prover.rs:412`), its write inlined: for the task at row `r` of `segment`, each
pair of rows `2g, 2g + 1` below `n` is `RowMaps::rows` (`table_maps.rs`, the AVX2 path without
GFNI, inlined) of block `r / 2 + g` of round `rounds[segment]` (`Witness::layer`, inlined), its
two groups. So the write's model (`tableWr`) is `mapRowM` of the `RowMaps`' matrices on the
witness's block (`WitLayer.blocksOf`).

The scratch, `|| vec![0u64; if maps { 0 } else { 8 · BITS }]`, is the empty `Vec` on the pinned
tier (`maps`, a byte the closure reads, is `1`): the slot's first three words, then the buffer's
header at `24`.

The write's environment (`TableEnv`): `write` (`table`'s closure) `[&build, &self]`; `build`
`[&row_maps]`; `self` the `Layer`: `[_, rounds, rounds' length, &witness]`; `scratch` `[&maps]`.
`RowMaps` is its matrices, `matrices[t][o]` (`t < 32`, `o < 24`) the 32 bytes of
`nibbleTable (mats t o)` at `768 t + 32 o`.

- `TableIn`: the job at the dispatch's start. `TableRuns`: what is to be proved of the closure's code. `table_dispatch`: the dispatch from it.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open LeanVM.Parameters

@[expose] public section

/-! ## `RowMaps::rows` on given matrices -/

/-- `accumulate`'s output byte `o` of position `j` of group `h`, on the matrices `mats`. -/
def outByteM (mats : ℕ → ℕ → ℕ) (block : ℕ → ℕ) (j h o : ℕ) : ℕ :=
  (List.range 32).foldl (fun acc t ↦
    acc ^^^ nibbleProduct (nibbleTable (mats t o)) (groupByte block j h t)) 0

/-- `RowMaps::rows`' row of group `h` on the matrices `mats`: word `k` of position `j` is output
bytes `8k, …, 8k + 7` (`mapRow` at `mats = matrixOf (images F fold)`). -/
def mapRowM (mats : ℕ → ℕ → ℕ) (block : ℕ → ℕ) (h : ℕ) : ℕ → ℕ :=
  setRow (fun _ ↦ 0) RoundAdd.width fun j k ↦
    (List.range 8).foldl (fun w r ↦ w ||| outByteM mats block j h (8 * k + r) <<< (8 * r)) 0

/-- `mapRowM` at `RowMaps::new`'s matrices is the model's `mapRow`. -/
theorem mapRow_eq (F : PowerField) (fold : ℕ → ℕ → ℕ) (block : ℕ → ℕ) (h : ℕ) :
    mapRow F fold block h = mapRowM (matrixOf (images F fold)) block h := rfl

/-! ## The write -/

/-- **The write's model**: row `j` of the task at row `r` of `segment` is group `j % 2` of block
`r / 2 + j / 2` of round `rounds[segment]`. -/
def tableWr (mats : ℕ → ℕ → ℕ) (V : WitLayer.WitV) (rounds : List ℕ) (segment r j : ℕ) : ℕ → ℕ :=
  mapRowM mats (fun i ↦ (WitLayer.blocksOf V (rounds.getD segment 0) (r / 2 + j / 2) i).toNat) (j % 2)

/-- The write's pointer chain (see the module's docstring), and `maps`' byte. -/
structure TableEnv where
  build : BitVec 64
  rowMaps : BitVec 64
  layer : BitVec 64
  rounds : BitVec 64
  wit : BitVec 64
  maps : BitVec 64

/-- The write's inputs: `RowMaps`' matrices, the witness, the layer's rounds. -/
structure TableModel where
  mats : ℕ → ℕ → ℕ
  V : WitLayer.WitV
  rounds : List ℕ

/-- `RowMaps`' bytes: `32 · 24` matrices of `32` bytes. -/
abbrev rowMapsBytes : Nat := 24576

/-- The pass's model with this write. -/
def TableModel.pass (W : TableModel) (P : PassModel) : PassModel := { P with wr := tableWr W.mats W.V W.rounds }

/-- The slots' layout: the scratch's three words, then the buffer's header. -/
def tableLay (slots dst : BitVec 64) : PassLay := ⟨slots, 24, dst⟩

/-- `.LCPI239_1`: the nibble mask `15`, which `vpbroadcastb` reads. -/
def nibbleMask : Label := ".LCPI239_1"

/-- **The write's bytes**: its pointer chain's words, `maps`, `RowMaps`, the rounds, the witness's
(`WitFp`), the nibble mask. -/
def TableRd [Kraken.Labels] (E : PassEnv) (T : TableEnv) (W : TableModel) (p : BitVec 64) : Prop :=
  InRange E.write 16 p ∨ InRange E.scratch 8 p ∨ InRange T.build 8 p ∨ InRange T.layer 32 p ∨
    InRange T.maps 1 p ∨ InRange T.rowMaps rowMapsBytes p ∨ InRange T.rounds (8 * W.rounds.length) p ∨
    WitLayer.WitFp T.wit W.V p ∨ InRange (addrOf nibbleMask) 1 p

/-- **The write's invariant**: its pointer chain, `maps` set, `RowMaps`' matrices' tables, the
rounds, the witness (`WitAt`), the nibble mask; none wrapping around. -/
def TableInv [Kraken.Labels] (E : PassEnv) (T : TableEnv) (W : TableModel) (d : DataMem) : Prop :=
  WordAt d E.write 8 T.build.toNat ∧ WordAt d (E.write + 8#64) 8 T.layer.toNat ∧
    WordAt d E.scratch 8 T.maps.toNat ∧ BytesAt d T.maps [1] ∧
    WordAt d T.build 8 T.rowMaps.toNat ∧
    WordAt d (T.layer + 8#64) 8 T.rounds.toNat ∧ WordAt d (T.layer + 16#64) 8 W.rounds.length ∧
    WordAt d (T.layer + 24#64) 8 T.wit.toNat ∧
    (∀ s < W.rounds.length, WordAt d (T.rounds + BitVec.ofNat 64 (8 * s)) 8 (W.rounds.getD s 0)) ∧
    (∀ t < 32, ∀ o < 24, ∀ i < 32,
      WordAt d (T.rowMaps + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (W.mats t o) i)) ∧
    WitLayer.WitAt T.wit W.V d ∧ BytesAt d (addrOf nibbleMask) [15] ∧
    NoWrap E.write 16 ∧ NoWrap E.scratch 8 ∧ NoWrap T.build 8 ∧ NoWrap T.layer 32 ∧
    NoWrap T.maps 1 ∧ NoWrap T.rowMaps rowMapsBytes ∧ NoWrap T.rounds (8 * W.rounds.length) ∧
    NoWrap (addrOf nibbleMask) 1 ∧ ∀ p, TableRd E T W p → (d.get? p).isSome

/-- The closure's frame below its entry's RSP, to its callees' RSP: six pushes (`48`), at most `24`
bytes dropped by the 32-alignment (RSP is `8` modulo `16` at the entry), `1408` bytes of locals, a
call's return address. -/
abbrev tableFrame : Nat := 48 + 24 + 1408 + 8

/-- **The one call whose failure is the claim's only stop**: the `calloc` of a new slot's buffer. The scratch is empty, so the code's other `calloc` is not reached. -/
def tableCalls [Host] (k : Nat) : List LibSite := [.c "calloc" (Host.addrOf (k + 700)) VecExit]

/-- **The job at the dispatch's start**: its memory (`PassIn` with the write's `TableInv`), and what refutes the closure's panics. The witness has the blocks of the
layer's rounds, and `live` and `group` are even: a block gives two rows. -/
structure TableIn [Host] (rt : Runtime) (S S' : Nat) (E : PassEnv) (T : TableEnv) (slots dst : BitVec 64) (W : TableModel) (P : PassModel) (R : RoundPtrs)
    (e : DataMem) : Prop where
  mem : PassIn E (tableLay slots dst) (W.pass P) R (TableInv E T W) (TableRd E T W) e
  room : tableFrame + addFrame + S' ≤ S
  budget : rt.budget ≤ S'
  rounds : P.segments ≤ W.rounds.length
  even : 2 ∣ P.live ∧ 2 ∣ P.group
  blocks : ∀ s < P.segments, ∀ g, 2 * g < P.live → WitLayer.HasBlock W.V (W.rounds.getD s 0) g

/-- **What is to be proved of the closure**: placed at `k`, with `Round::add` at `kA`, its claims walk as `PassRun` says and stop only as `tableCalls` says. A claim's
run ends a segment at `__tls_get_addr`, and at the `calloc` of a new slot. -/
def TableRuns : Prop := ∀ [Host] {k kA S S' : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {cell vt : BitVec 64} {stop : MachineState → Prop} {e : DataMem},
  Placed code k → Placed RoundAdd.code kA → (∀ s, ClaimNull (tableCalls k) s → stop s) →
    ∀ {E : PassEnv} {T : TableEnv} {slots dst : BitVec 64} {W : TableModel} {P : PassModel} {R : RoundPtrs}, TableIn rt S S' E T slots dst W P R e →
      PassRun rt S tbs cell E (tableLay slots dst) (W.pass P) R vt (Host.addrOf (k + 0)) (TableRd E T W) (fun _ ↦ 2) stop e

end

public section
variable [Host] {k kA S S' off : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {vt cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- The job does not name the cause of a refused request. -/
theorem TableIn.because {E : PassEnv} {T : TableEnv} {slots dst : BitVec 64} {W : TableModel} {P : PassModel} {R : RoundPtrs} {e : DataMem}
    (h : TableIn rt S S' E T slots dst W P R e) (short : Prop) : @TableIn (Host.because short) rt S S' E T slots dst W P R e := by
  have h1 := h.mem.because short
  because_of h at short

theorem tableCalls_exits : AllocExits (tableCalls k) := fun s hs st h _ ↦ by
  obtain rfl := List.mem_singleton.1 hs
  exact FailStop.alloc h

/-- The claims' walk for each cause of a refused request. -/
theorem table_each (hruns : TableRuns) (hp : Placed code k) (hpA : Placed RoundAdd.code kA) (hst : ∀ s, ClaimNull (tableCalls k) s → stop s)
    {E : PassEnv} {T : TableEnv} {slots dst : BitVec 64} {W : TableModel} {P : PassModel} {R : RoundPtrs} {e : DataMem} (h : TableIn rt S S' E T slots dst W P R e) :
    EachCause (fun h s ↦ @PassRun h rt S tbs cell E (tableLay slots dst) (W.pass P) R vt (Host.addrOf (k + 0)) (TableRd E T W) (fun _ ↦ 2) s e) stop :=
  ⟨_, (CauseStops.null (calls := fun h ↦ @tableCalls h k) (fun h ↦ @tableCalls_exits h k) fun short hs ↦ .cons (LibSite.vecTo short hs) .nil).mono hst, fun short ↦ by
    have t := @hruns (Host.because short)
    exact t hp hpA (fun _ h ↦ h) (h.because short)⟩

/-- **`Layer::table`'s dispatch**, from its claims' walk (`pass_dispatch`): every row of the table is `RowMaps::rows`' (`tableWr`). -/
theorem table_dispatch (hruns : TableRuns) (hp : Placed code k) (hpA : Placed RoundAdd.code kA) (hst : ∀ s, ClaimNull (tableCalls k) s → stop s)
    {E : PassEnv} {T : TableEnv} {slots dst : BitVec 64} {W : TableModel} {P : PassModel} {R : RoundPtrs}
    (h : TableIn rt S S' E T slots dst W P R m.dmem)
    (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S (W.pass P).T tbs off (passJob E (W.pass P) vt (Host.addrOf (k + 0))) cell σ lines wp o m slot priv out J₀ I stop)
    (hJ : ∀ stk mem, PassPlace E (tableLay slots dst) (W.pass P) R (TableRd E T W)
      (dispOf rt S (W.pass P).T tbs off (passJob E (W.pass P) vt (Host.addrOf (k + 0))) cell σ lines 0 m slot priv stop stk mem))
    (hhu : HoleUnmapped m.dmem) (hnw : ∀ w < (W.pass P).T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      PassLeft (tableLay slots dst) (W.pass P) (dispOf rt S (W.pass P).T tbs off (passJob E (W.pass P) vt (Host.addrOf (k + 0))) cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) st.data.dmem) o :=
  pass_dispatch hd hA h.mem (.inr rfl) (table_each hruns hp hpA hst h) hJ hhu hnw

#guard_axioms table_dispatch

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
