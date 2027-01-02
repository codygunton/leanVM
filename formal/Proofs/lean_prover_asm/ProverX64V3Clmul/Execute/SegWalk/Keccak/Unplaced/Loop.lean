module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: the loop

The unplaced write is a loop over `j < written` (`.LBB520_1193`, directive 7336), each iteration
`put_counted(base + j, outW j)`. Its state at the head (`HeadAt`): the handler's state after the
push (`MidL`) at the model's machine after `j` writes (`wrun`); RBP `j`, R13 the cell `j`'s second
lane's address, RCX the base, RBX the segment; `written` at `64(%rsp)`, the base at `112(%rsp)`;
the thirteen output cells' lanes from `544(%rsp)` (`CellsW`).

- `Goal`: `WriteSpec`'s end for the unplaced write;
- `EntryOk`: from the write's entry (6768), the head at `j = 0`, or a stop entry;
- `IterOk`: from the head at `j`, the head at `j + 1` or `Goal`;
- `unplaced_of`: `UnplacedSpec` from the two, by `PutEach.loop`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells keccakWriteS keccakWriteE Fault)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The output cells' lanes in the frame**: cell `i`'s at `544 + 16 i` and `552 + 16 i`, for
`i < 13`. -/
def CellsW (c : OpCtx) (output : KeccakState) (odd : Bool) (d : DataMem) : Prop :=
  ∀ i < 13, WordAt d (c.R + BitVec.ofNat 64 (544 + 16 * i)) 8 (outW output odd i).c0.lane.toNat ∧
    WordAt d (c.R + BitVec.ofNat 64 (552 + 16 * i)) 8 (outW output odd i).c1.lane.toNat

section
variable [Host]

/-- **At the loop's head after `j` writes**, the write's machine at its entry `s0`. -/
structure HeadAt (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (flags : KeccakFlags) (w : List Nat × UInt64) (base : Nat)
    (s0 : SegMem GPow) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 7336)
  mid : MidL c la hk ks lanes
    (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) st.data
  rbp : reg st.data .rbp = BitVec.ofNat 64 j
  r13 : reg st.data .r13 = c.R + BitVec.ofNat 64 (552 + 16 * j)
  rcx : reg st.data .rcx = BitVec.ofNat 64 base
  rbx : reg st.data .rbx = c.sa
  writtenW : WordAt st.data.dmem (c.R + 64#64) 8 flags.written
  baseW : WordAt st.data.dmem (c.R + 112#64) 8 base
  cellsW : CellsW c (keccakF1600 lanes) flags.outOdd st.data.dmem
  room : base + j ≤ maxCells
  /-- The row's counts so far: the reads', then the written cells'. -/
  wLen : w.1.length = 17
  cnts : Keccak.CntsW c st.data.dmem
    (w.1 ++ readCountsN ((List.range j).map (base + ·)) (segCnt s0))
  fillW : WordAt st.data.dmem (c.R + 1792#64) 8 w.2.toNat

/-- **The unplaced write's end**: the row's entry with `RowPre` and the model's machine, the error
exit 10166 with the model's fault, or a stop entry. -/
def Goal (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (flags : KeccakFlags) (w : List Nat × UInt64) (base : Nat)
    (s0 : SegMem GPow)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 8143) ∧ ∃ pl s',
      keccakWriteE base flags (keccakF1600 lanes) s0 = .ok (pl, s') ∧
      RowPre c la hk ks lanes ⟨w.1 ++ readCountsN (outsOf base flags) (segCnt s0), w.2, pl⟩ s'
        st.data) ∨
    (∃ f, keccakWriteS base flags (keccakF1600 lanes) s0 = .error f ∧
      ErrAtExit k c la hk ks [10166] f st) ∨ ρ.Stp st

end

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **The entry's obligation**: from the write's entry (6768) to the loop's head at `j = 0`, or a
stop entry (`EntryRun.entry_head`). -/
@[expose] def EntryOk (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags lanes w s base m, flags.place = none →
    Pre c mo tail b8 cap out x flags la hk ks → BaseDone c la hk ks lanes out w s base m → Room ρ s 1 14 →
    Eventually ρ.tr
      (fun st ↦ HeadAt k c la hk ks lanes flags w base s 0 st ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 6768)⟩

/-- **An iteration's obligation**: from the head at `j < written`, the head at `j + 1` or the
write's end (`Iter.iter`). -/
@[expose] def IterOk (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags lanes w s base, flags.place = none →
    Pre c mo tail b8 cap out x flags la hk ks → Side c → CountsFit 1 s →
    s.seg.nbump + 13 < 2 ^ 8 → Room ρ s 1 14 → ∀ j, j < flags.written → ∀ st,
    HeadAt k c la hk ks lanes flags w base s j st →
    Eventually ρ.tr
      (fun st' ↦ (j + 1 < flags.written ∧ HeadAt k c la hk ks lanes flags w base s (j + 1) st') ∨
        Goal ρ k c la hk ks lanes flags w base s st') st

omit [Host] in
/-- `written` for an unplaced write: `2` or `13`. -/
theorem written_le {flags : KeccakFlags} (h : flags.place = none) :
    0 < flags.written ∧ flags.written ≤ 13 := by
  simp only [KeccakFlagBits.written, h]
  split <;> decide

/-- **The writes from the loop's head** before the first one: `written` iterations. -/
theorem unplaced_loop (hI : IterOk ρ k c la hk ks) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState} {w : List Nat × UInt64}
    {s : SegMem GPow} {base : Nat} (hpl : flags.place = none) (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (hfit : CountsFit 1 s) (hnb : s.seg.nbump + 13 < 2 ^ 8)
    (hrm : Room ρ s 1 14) {st : MachineState} (hH : HeadAt k c la hk ks lanes flags w base s 0 st) :
    Eventually ρ.tr (Goal ρ k c la hk ks lanes flags w base s) st := by
  refine PutEach.loop (n := flags.written)
    (fun j st ↦ j < flags.written ∧ HeadAt k c la hk ks lanes flags w base s j st)
    (Q := Goal ρ k c la hk ks lanes flags w base s)
    (fun j hj st ⟨_, hH⟩ ↦ (hI mo tail b8 cap out x flags lanes w s base hpl P sd hfit hnb hrm j
      hj st hH).monoR fun st' h ↦ ?_)
    (fun st ⟨h, _⟩ ↦ absurd h (Nat.lt_irrefl _)) ⟨(written_le hpl).1, hH⟩
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1, h2⟩
  · exact .inr h

/-- **The unplaced write** (`UnplacedSpec`): the entry to the loop's head, then `written`
iterations. -/
theorem unplaced_of (hE : EntryOk ρ k c la hk ks) (hI : IterOk ρ k c la hk ks) :
    UnplacedSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes w s base m hpl P sd B hrm
  have hpl' : flags.place = none := by
    cases h : flags.place with
    | none => rfl
    | some _ => rw [h] at hpl; cases hpl
  refine (hE mo tail b8 cap out x flags lanes w s base m hpl' P B (hrm.mono (by decide) le_rfl)).bindR fun st hst ↦ ?_
  rcases hst with hH | hS
  · exact unplaced_loop hI hpl' P sd B.fit B.nbump (hrm.mono (by decide) le_rfl) hH
  · exact .done _ (.inr (.inr hS))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
