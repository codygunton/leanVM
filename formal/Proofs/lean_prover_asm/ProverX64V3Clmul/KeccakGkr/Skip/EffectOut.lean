module

public import ProverX64V3Clmul.KeccakGkr.Skip.Empty
public import ProverX64V3Clmul.KeccakGkr.Skip.Reduce

/-!
# What Closure1's run on a claim leaves (x86-64)

The interface between the run (`closure1_run`, from Closure1's entry to its return) and the
contract's effect (`closure1_contract`): the memory and the runtime's state at the return, in the
terms the run's pieces give them.

- `claimModel`: the model's state after a claim, from the slot's; `claimVal` is it as a slot's.
- `NewOut`: an empty slot's new blocks, at the return.
- `ClaimOut`: the return's memory and runtime state.
- `Closure1Run`: on every claim, from `JobSpec`'s precondition, a stop in `Stp` or a return with `ClaimOut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- **A claim's model state**: from the slot's state `v`, or `SkipBlock::new(ws)` and zero totals
on an empty slot, `skipTask` on each of the claim's tasks in order. -/
def claimModel (M : SkipModel) (v : Option SlotVal) (c : Claim) : SkipBlock × (ℕ → ℕ → BitVec 64) :=
  (List.range' c.start (c.stop - c.start)).foldl (skipTask M.W M.step M.blocks M.gs)
    (match v with
      | none => (SkipBlock.new M.ws, fun _ _ ↦ 0#64)
      | some v => v.model M.ws)

theorem claimVal_eq (M : SkipModel) (v : Option SlotVal) (c : Claim) :
    claimVal M v c = SlotVal.ofModel (claimModel M v c) := rfl

/-- **An empty slot's new blocks at `pl`**, at Closure1's return `m'` from its entry `m` (its stack
of `S` bytes), the runtime from `σ` to `σ'`: live in `σ'`; each nonzero, not wrapping around, its
bytes the runtime's or unmapped at `m`, and not the runtime's in `σ'`; pairwise
apart, the box `32`-aligned; the slot's words the box, `65`, the totals and `65`; the box's three
vector headers (capacity `1600`, the vector, length `1600`); word `c` of each of the first `1600`
weights in vector `c`. -/
structure NewOut (σ σ' : RtState) (S : Nat) (E : SkipEnv) (M : SkipModel) (w : Nat) (pl : Place)
    (m m' : MachineData) : Prop where
  live : ∀ b ∈ pl.blocks, b ∈ σ'.live
  ne : ∀ b ∈ pl.blocks, b.1 ≠ 0
  noWrap : ∀ b ∈ pl.blocks, NoWrap b.1 b.2
  fresh : ∀ b ∈ pl.blocks, ∀ j < b.2, σ.own (b.1 + BitVec.ofNat 64 j) ∨
    (m.dmem.get? (b.1 + BitVec.ofNat 64 j)).isNone
  notOwn : ∀ b ∈ pl.blocks, ∀ j < b.2, ¬ σ'.own (b.1 + BitVec.ofNat 64 j)
  apart : pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
  boxAl : pl.box.toNat % 32 = 0
  ws : 1600 ≤ M.ws.size
  slotW : WordsAt m'.dmem (slotAddr E w) 4 (fun t ↦ [pl.box, 65#64, pl.buf, 65#64].getD t 0)
  hdr : WordsAt m'.dmem (pl.box + 30016#64) 9
    (fun t ↦ [1600#64, pl.wb 0, 1600#64, 1600#64, pl.wb 1, 1600#64, 1600#64, pl.wb 2, 1600#64].getD t 0)
  weights : ∀ c < 3, ∀ e < 1600, WordAt m'.dmem (pl.wb c + BitVec.ofNat 64 (8 * e)) 8
    (wordOf m.dmem (E.weights + BitVec.ofNat 64 (8 * c + 24 * e)) 8)

/-- **Closure1's return `m'` on the claim `c`**, from its entry `m` (its stack of `S` bytes), the
runtime from `σ` to `σ'`, the worker's slot at the placement `pl`: the callee-saved registers
kept, the direction flag clear; memory changed (`Frame`, giving the runtime nothing) only below the entry's RSP, in the box's sums and the totals, and on an empty slot in the
slot's words and the new blocks; the runtime keeps its live blocks live; a full slot keeps its
placement, an empty one gets new blocks (`NewOut`), and a block live in `σ'` and not in `σ` is
one of them; the totals the claim's model's (`claimModel`). -/
structure ClaimOut [Kraken.Labels] (rt : Runtime) (S : Nat) (E : SkipEnv) (M : SkipModel)
    (σ σ' : RtState) (pl : Place) (c : Claim) (m m' : MachineData) : Prop where
  saved : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  df : m'.df = false
  frame : Frame rt σ σ' (fun p ↦ scratch m S p ∨ InRange pl.box hdrOff p ∨
      InRange pl.buf totBytes p ∨ (¬ SlotFull m.dmem E c.worker ∧
        (InRange (slotAddr E c.worker) 32 p ∨ ∃ b ∈ pl.blocks, InRange b.1 b.2 p)))
    (fun _ ↦ False) m m'
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  slot : (SlotFull m.dmem E c.worker ∧ pl = slotPlace m.dmem E c.worker) ∨
    (¬ SlotFull m.dmem E c.worker ∧ NewOut σ σ' S E M c.worker pl m m')
  newLive : ∀ b ∈ σ'.live, b ∉ σ.live → ¬ SlotFull m.dmem E c.worker ∧ b ∈ pl.blocks
  tot : ∀ i < 65, TotAt m'.dmem pl.buf i ((claimModel M (slotAbs m.dmem E c.worker) c).2 i)

/-- **Closure1's run** on every claim, from `JobSpec`'s precondition with the runtime at `σ` and
the scratches holding `lines`: a stop in `Stp`, or the return with `ClaimOut` at some `σ'` and placement. -/
def Closure1Run [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (E : SkipEnv)
    (M : SkipModel) (vt : BitVec 64) (WitInv : DataMem → Prop) (WitFp Keep : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) : Prop :=
  let J := SkipJ E M WitFp Keep
  ∀ c, ClaimOf M.T M.tasks c → ∀ σ lines, ProverAsm.Contract.Commit.Room.SpecVia Stp (skipJob E M vt).entry
    (fun m ↦ ClaimPre S (skipJob E M vt) E.cell (SkipInv E M WitInv WitFp Keep) J Ready c m ∧
      HeapPre S σ M.T tbs off lines (skipHeap E M) m ∧ RtAt rt σ m.dmem ∧
      TlsScratch σ M.T tbs off lines m.dmem ∧ ∀ p, J p ∨ scratchRet m S p → OffRt σ M.T tbs off lines p)
    (fun m m' ↦ ∃ σ' pl, ClaimOut rt S E M σ σ' pl c m m')

end

/-- A run with its stops in `Stp` is one with its stops in a larger set. -/
public theorem Closure1Run.mono [Host] {Stp Stp' : MachineState → Prop} {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {E : SkipEnv} {M : SkipModel} {vt : BitVec 64} {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} (h : Closure1Run Stp rt S tbs off E M vt WitInv WitFp Keep Ready)
    (hs : ∀ st, Stp st → Stp' st) : Closure1Run Stp' rt S tbs off E M vt WitInv WitFp Keep Ready :=
  fun c hc σ lines m hm ↦ (h c hc σ lines m hm).mono fun _ h ↦ h.imp_right (hs _)

end ProverX64V3Clmul.KeccakGkr.Skip
