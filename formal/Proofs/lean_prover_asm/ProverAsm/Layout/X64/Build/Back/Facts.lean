module

public import ProverAsm.Layout.X64.Build.Back.Free
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Common
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Commit.X64.StandardWords

/-!
# The build's back part (x86-64): the facts of its cuts

- `BackF F`: **the one structure that the parts before 2126 give** (with `F := fun _ b ↦ b`): `split_stack`'s and
`place`'s results in the model, the
  tables' columns in memory, the runtime along the build with the `Blocks`' buffer given back, no block of the witness
  a
  worker's line. After the memory's and the bytecode's fills the same with `F` those fills (`memF`, `bcF`).
- `BackF.next`: the facts after a fill, from the slots that it writes.
- `bufsAt_iff`, `bufsAt_stage`: the model's buffers in memory, slot by slot, across a fill of the model's.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs

set_option Elab.async false

@[expose] public section

/-- The blocks given back before the back part: the `Blocks`' buffer. -/
def freed1 (a : BuildArgs) : List (BitVec 64 × Nat) :=
    if a.blocksCap = 0 then [] else [(a.blocksBuf, 200 * a.blocksCap)]

/-- `build`'s windows, from `split_stack`'s. -/
def winsB (a : BuildArgs) (wins : Array Win) : Array Win :=
  spareWindows (winsV (stepsOf a) wins) (wins.getD 5 Win.empty) (stepsOf a)

/-- **The model up to the tables' fills**: `split_stack`'s windows, `place`'s buffers, the tables' columns. -/
structure ModelAt (a : BuildArgs) (qLen : Nat) (wins : Array Win) (b : Bufs) : Prop where
  ex : ∃ b0 bP, splitStack (bufs0 qLen (stepsOf a)) a.stackLayout.placements = some (b0, wins) ∧
    place b0 ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off, qkeccakSlots * stepsOf a⟩ a.blocks
        a.trace.keccak.size = some bP ∧
    b = fillTables bP (winsB a wins) a.fill
  size : wins.size = nCols
  states : qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len

/-- **The facts of the back part's cuts**, with the fills `F` done after the tables', the blocks `fr` given back. -/
structure BackF [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (F : Array Win → Bufs → Bufs) (fr : List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  base : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d
  /-- The stack's length and address are those of `Q`, so the buffer is the one of 1856. -/
  sbuf : (g 94, g 95) = Q
  rows : g 214 = BitVec.ofNat 64 (nStepsLog a.trace.keccak.size)
  ex : ∃ wins b l σ ba, ModelAt a (g 94).toNat wins b ∧
    PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d ∧
    (∀ x ∈ blocksE g ba b, ∀ i < T, x ≠ lineBlock (l i)) ∧ BufMem σ0 m0 a g ba (F (winsB a wins) b) (winsB a wins) σ d

/-- The memory's fill (its chunk a block). -/
def memF (a : BuildArgs) (W : Array Win) (b : Bufs) : Bufs :=
  if a.mem.len < block then fillMemorySmall b W (gPowers a.run.span) a.mem else fillMemoryLarge 1 b W
      (gPowers a.run.span) a.mem

/-- The memory's and the bytecode counters' fills. -/
def bcF (a : BuildArgs) (W : Array Win) (b : Bufs) : Bufs := fillBytecode (memF a W b) W (gPowers a.run.span)
    a.bytecodeCount

/-- The word of a slot of a buffer, as an `F64`. -/
noncomputable def slotK (d : DataMem) (ba : BufAddrs) (buf : Buf) (p : Nat) : K :=
  K.ofLane (UInt64.ofBitVec (BitVec.ofNat 64 (wordOf d (ba.at buf + BitVec.ofNat 64 (8 * p)) 8)))

end

public section

/-- A buffer's address and bytes, when it has some, are a block. -/
theorem at_block (ba : BufAddrs) (b : Bufs) {buf : Buf} (h : 0 < b.len buf) : (ba.at buf, 8 * b.len buf) ∈ ba.blocks
    b := by
  have lt : ∀ {l : Array (Array (Option K))} {w : Nat}, 0 < (l.getD w #[]).size → w < l.size := fun {l w} h ↦ by
    rcases Nat.lt_or_ge w l.size with hw | hw
    · exact hw
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hw] at h
      exact absurd h (Nat.lt_irrefl _)
  cases buf with
  | stack => exact List.mem_append_left _ List.mem_cons_self
  | word w => exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨w, List.mem_range.2 (lt h), rfl⟩))
  | input w => exact List.mem_append_right _ (List.mem_map.2 ⟨w, List.mem_range.2 (lt h), rfl⟩)

theorem getD_some {l : Array (Option K)} {p : Nat} {v : K} (h : l.getD p none = some v) : l[p]? = some (some v) := by
  rw [Array.getD_eq_getD_getElem?] at h
  cases hc : l[p]? with
  | none => rw [hc] at h; cases h
  | some x => rw [hc] at h; exact congrArg some h

/-- A written slot is in its buffer. -/
theorem get_lt {b : Bufs} {buf : Buf} {p : Nat} {v : K} (h : b.get buf p = some v) : p < b.len buf := by
  cases buf <;> exact (Array.getElem?_eq_some_iff.1 (getD_some h)).1

/-- **The buffers in memory, slot by slot.** -/
theorem bufsAt_iff {d : DataMem} {ba : BufAddrs} {b : Bufs} :
    BufsAt d ba b ↔ ∀ buf p v, b.get buf p = some v → KsAt d (ba.at buf + BitVec.ofNat 64 (8 * p)) [v] := by
  constructor
  · rintro ⟨h1, h2, h3⟩ buf p v h
    cases buf with
    | stack => exact h1 p v (getD_some h)
    | word w => exact h2 w p v (getD_some h)
    | input w => exact h3 w p v (getD_some h)
  · intro h
    exact ⟨fun j v hj ↦ h .stack j v (PadTail.getD_of_some hj), fun w j v hj ↦
        h (.word w) j v (PadTail.getD_of_some hj),
      fun w j v hj ↦ h (.input w) j v (PadTail.getD_of_some hj)⟩

/-- An `F64` in memory is the word read there. -/
theorem slotK_of {d : DataMem} {ba : BufAddrs} {buf : Buf} {p : Nat} {v : K}
    (h : WordAt d (ba.at buf + BitVec.ofNat 64 (8 * p)) 8 (kWord v).toNat) :
    v = slotK d ba buf p := by
  unfold slotK
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- An `F64`'s word in memory. -/
theorem ksAt_one {d : DataMem} {x : BitVec 64} {v : K} (hn : NoWrap x 8) (h : WordAt d x 8 (kWord v).toNat) :
    KsAt d x [v] :=
  ProverAsm.Commit.X64.Standard.ksAt_of_words (ws := [kWord v]) hn fun g hg ↦ by
    obtain rfl : g = 0 := Nat.lt_one_iff.1 hg
    intro i hi
    show d.get? (x + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 i) = _
    rw [show x + BitVec.ofNat 64 (8 * 0) = x from BitVec.add_zero x, h.byte hi,
        ← ProverAsm.Commit.X64.Keep.byteOf_digit]
    rfl

/-- **The buffers across a fill** of the model's: the slots written before keep their bytes, and the fill's target is
the memory after it. -/
theorem bufsAt_stage {d d' : DataMem} {ba : BufAddrs} {b b' : Bufs} (h : BufsAt d ba b)
    (hs : ∀ buf p, (b.get buf p).isSome → ∀ i < 8, d'.get? (ba.at buf + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 i) =
      d.get? (ba.at buf + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 i))
    (hb : ∀ buf p, p < b.len buf → NoWrap (ba.at buf + BitVec.ofNat 64 (8 * p)) 8 ∧
    Mapped d' (ba.at buf + BitVec.ofNat 64 (8 * p)) 8)
    (hst : Bufs.Stage (slotK d' ba) b b') : BufsAt d' ba b' := by
  have hw : ∀ buf p v, b.get buf p = some v → WordAt d' (ba.at buf + BitVec.ofNat 64 (8 * p)) 8 (kWord v).toNat :=
      fun buf p v hv ↦ by
    have h1 := Counters.KsAt.wordAt (bufsAt_iff.1 h buf p v hv) (c := 0) (by simp)
    simp only [Nat.mul_zero, List.getElem_cons_zero] at h1
    rw [show ba.at buf + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 0 = ba.at buf + BitVec.ofNat 64 (8 * p) from
        BitVec.add_zero _] at h1
    exact h1.of_agree fun i hi ↦ hs buf p (by rw [hv]; rfl) i hi
  have hg : b'.Good (slotK d' ba) := hst.good fun buf p v hv ↦ slotK_of (hw buf p v hv)
  refine bufsAt_iff.2 fun buf p v hv ↦ ?_
  have hlt := get_lt hv
  rw [hst.len] at hlt
  obtain ⟨h1, h2⟩ := hb buf p hlt
  refine ksAt_one h1 ?_
  rw [hg buf p v hv]
  refine ⟨h2, ?_⟩
  unfold slotK kWord
  show _ = (BitVec.ofNat 64 _).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (Nat.le_refl 8))]

/-- The blocks of buffers of the same sizes. -/
theorem blocksE_stage {T : Buf → Nat → K} {b b' : Bufs} (h : Bufs.Stage T b b') (g : Nat → BitVec 64) (ba : BufAddrs) :
    blocksE g ba b' = blocksE g ba b := by
  have h1 : b'.q.size = b.q.size := h.len .stack
  have h2 : ∀ w, (b'.words.getD w #[]).size = (b.words.getD w #[]).size := fun w ↦ h.len (.word w)
  have h3 : ∀ w, (b'.inputs.getD w #[]).size = (b.inputs.getD w #[]).size := fun w ↦ h.len (.input w)
  simp only [blocksE, BufAddrs.blocks, h1, h2, h3, h.sizes.1, h.sizes.2]

end

end ProverAsm.Layout.X64.Build.Back
