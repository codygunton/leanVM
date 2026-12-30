module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.State
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Model
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the placed write's cuts between its pieces

The placed write `cc` (`flags.place = some cc`) on the cells `outs cc base`, in three pieces
joined at two cuts, then the frees:

| piece | from | to | what |
|---|---|---|---|
| the cells (K8) | 6768 | 7823 (`.LBB520_1308`) | `AtCells`: the cells' block, the prior words' |
| the prior words (K9) | 7823 | 7929, after `place_value` | `AtPlaced`: `PriorSpec` |
| the put (K10) | 7929 | 8125 (`.LBB520_1364`) | `AtPut`: `PutSpec` |
| the frees | 8125 | 8143 | `RowPre` |

Each cut holds `PAt` with the temporary blocks `T`: the cells' block `(cp, 16)` (capacity `4`),
the prior words' `(pp, 16 n)` (capacity `n`), and from 7929 `place_value`'s `hv.block 16`.
`Hdrs` are the frame's words the frees read: the cells' pointer (`96`) and capacity (`112`), the
prior words' pointer (`144`) and capacity (`472`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells placeValue placeFillsOf)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk (CountsFit LimbsAt)

@[expose] public section

/-- The placed write's cells: `base + j`, `j < placedCells cc`. -/
abbrev outs (cc : Fin 8) (base : Nat) : List Nat := (List.range (placedCells cc)).map (base + ·)

/-- The words `place_value` gives for the prior words read from `s`. -/
abbrev placedWords (lanes : KeccakState) (cc : Fin 8) (base : Nat) (s : SegMem GPow) :
    List (K × K) :=
  placeValue (priorOf (getRun (outs cc base) s).1) (keccakF1600 lanes) cc

/-- The fills `place_value` gives for the prior words read from `s`. -/
abbrev placedFills (cc : Fin 8) (base : Nat) (s : SegMem GPow) : Vector UInt64 4 :=
  placeFillsOf (priorOf (getRun (outs cc base) s).1) (2 * cc.val)

/-- **The row's words after the first `j` puts** from `s0`: the reads' counts and fill `w`, the
put cells' counts, the placed fills `pl`. -/
def putV (w : List Nat × UInt64) (base : Nat) (s0 : SegMem GPow) (pl : Vector UInt64 4) (j : Nat) :
    RowV :=
  ⟨w.1 ++ readCountsN ((List.range j).map (base + ·)) (segCnt s0), w.2, pl⟩

/-- The temporary blocks before `place_value`: the cells' and the prior words'. -/
abbrev cpBlocks (cc : Fin 8) (cp pp : BitVec 64) : List Region :=
  [(cp, 16), (pp, 16 * placedCells cc)]

/-- **The frame's words the frees read**: the cells' pointer and capacity `4`, the prior words'
pointer and capacity `n`. -/
structure Hdrs (c : OpCtx) (cc : Fin 8) (cp pp : BitVec 64) (d : DataMem) : Prop where
  cellsP : WordAt d (c.R + 96#64) 8 cp.toNat
  cellsCap : WordAt d (c.R + 112#64) 8 4
  priorP : WordAt d (c.R + 144#64) 8 pp.toNat
  priorCap : WordAt d (c.R + 472#64) 8 (placedCells cc)

/-- The cells at the cells' block: `u32` `j` the cell `base + j`. -/
def CellsW (cc : Fin 8) (base : Nat) (cp : BitVec 64) (d : DataMem) : Prop :=
  ∀ j < placedCells cc, WordAt d (cp + BitVec.ofNat 64 (4 * j)) 4 (base + j)

/-- What each cut keeps of the machine `s`: room for the put's counts (`Rounds.fit`,
`Rounds.nbump`). -/
structure Room (s : SegMem GPow) : Prop where
  fit : CountsFit 1 s
  nbump : s.seg.nbump + 13 < 2 ^ 8

variable [Kraken.Labels]

/-- **At 7823** (`.LBB520_1308`), the machine at `s`: the cells, all below `MAX_CELLS`, in their
block; the prior words' block; RBP `n`; the output's lanes at `848`, `2 cc` at `1320`, the row's words so far `w`. -/
def AtCells (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (cc : Fin 8) (base : Nat) (w : List Nat × UInt64) (s : SegMem GPow)
    (m : MachineData) : Prop :=
  ∃ σ1 h1 tb1 hk' cp pp, PAt c la hk ks lanes σ1 h1 s tb1 hk' (cpBlocks cc cp pp) m ∧
    Hdrs c cc cp pp m.dmem ∧ CellsW cc base cp m.dmem ∧ (reg m .rbp).toNat = placedCells cc ∧
    LanesW c m.dmem (keccakF1600 lanes) ∧ WordAt m.dmem (c.R + 1320#64) 8 (2 * cc.val) ∧
    Room s ∧ base + placedCells cc ≤ maxCells ∧ RowW c m.dmem w

/-- **At 7929**, back from `place_value`, the machine after the prior words' reads from `s`:
`place_value`'s `Vec` at `528` holding `placedWords`, its block a temporary one; RBP `n`, RBX the
segment; its fills at `552`, the row's words so far `w`. -/
def AtPlaced (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (cc : Fin 8) (base : Nat) (w : List Nat × UInt64) (s : SegMem GPow)
    (m : MachineData) : Prop :=
  ∃ (σ1 : RtState) (h1 : SegHdrs) (tb1 : Option GPowHdr) (hk' : VecHdr) (cp pp : BitVec 64)
      (hv : VecHdr), PAt c la hk ks lanes σ1 h1 (getRun (outs cc base) s).2 tb1 hk'
      (cpBlocks cc cp pp ++ hv.block 16) m ∧
    Hdrs c cc cp pp m.dmem ∧ CellsW cc base cp m.dmem ∧ (reg m .rbp).toNat = placedCells cc ∧
    reg m .rbx = c.sa ∧ VecHdrAt m.dmem (c.R + 528#64) hv (placedCells cc) ∧
    LimbsAt m.dmem hv.ptr (placedWords lanes cc base s) ∧
    Room (getRun (outs cc base) s).2 ∧ base + placedCells cc ≤ maxCells ∧ RowW c m.dmem w ∧
    ∀ i (hi : i < 4), WordAt m.dmem (c.R + BitVec.ofNat 64 (552 + 8 * i)) 8
      (placedFills cc base s)[i].toNat

/-- **At 8125** (`.LBB520_1364`), after the put, the machine at `s`: the three blocks,
`place_value`'s capacity at `512` and pointer at `160`; RBX the segment; the row's words `v`. -/
def AtPut (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (cc : Fin 8) (v : RowV) (s : SegMem GPow) (m : MachineData) : Prop :=
  ∃ (σ1 : RtState) (h1 : SegHdrs) (tb1 : Option GPowHdr) (hk' : VecHdr) (cp pp : BitVec 64)
      (hv : VecHdr), PAt c la hk ks lanes σ1 h1 s tb1 hk'
      (cpBlocks cc cp pp ++ hv.block 16) m ∧
    Hdrs c cc cp pp m.dmem ∧ WordAt m.dmem (c.R + 512#64) 8 hv.cap.toNat ∧
    WordAt m.dmem (c.R + 160#64) 8 hv.ptr.toNat ∧ reg m .rbx = c.sa ∧ RowP c m.dmem v

section
variable [Host]

/-- **The prior words** (7823 to 7929, K9): `observe` of each cell, its two low limbs in the
prior words' block, then `place_value`. -/
def PriorSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags lanes cc base w s m, Pre c mo tail b8 cap out x flags la hk ks →
    Side c → flags.place = some cc → AtCells c la hk ks lanes cc base w s m → SegWalk.Room ρ s 4 1 →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 7929) ∧ AtPlaced c la hk ks lanes cc base w s st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7823)⟩

/-- **The put** (7929 to 8125, K10): `put_counted` of each cell with `place_value`'s word. -/
def PutSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags lanes cc base w s m, Pre c mo tail b8 cap out x flags la hk ks →
    Side c → flags.place = some cc → AtPlaced c la hk ks lanes cc base w s m →
    SegWalk.Room ρ (getRun (outs cc base) s).2 1 4 →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8125) ∧
          AtPut c la hk ks lanes cc
            (putV w base (getRun (outs cc base) s).2 (placedFills cc base s) (placedCells cc))
            (putRun ((outs cc base).zip (placedWords lanes cc base s)) (getRun (outs cc base) s).2)
            st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7929)⟩

end

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed
