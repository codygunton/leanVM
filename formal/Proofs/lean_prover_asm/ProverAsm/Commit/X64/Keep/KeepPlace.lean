module

public import ProverAsm.Commit.X64.Keep.PlaceJob
public import ProverAsm.Commit.X64.Keep.Run
public import ProverAsm.Commit.X64.Keep.SegArriveRep
import ProverAsm.Heavy

/-!
# `commit_keeping`'s place of its Merkle sink

- `keepPlace`: the builder at `1344(%rsp)`, the closure's environment at `296(%rsp)`, the blocks that the windows' loop holds fixed (`JPins`), the plan's rows and blocks.
- `KeepCtx.place`: the context of the loop is the place's.
- `readJ`, `readJobP`, `readHeap`, `readTabs`: the job at this place, its bytes, its heap and its read bytes, from the start `m0` and the pins.
- `ReadImage.place`: the sink's read-only data, from `CommitPre` and `ReadImage`.
- `errno_start`: from two threads on, `CommitPre` places the GOT slot of `__errno_location` (one of `threadSyms`, not of `runtimeSyms`) off the stack, the runtime, its GOT slots, the scratches, the frame and the commitment's regions.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Semantics

@[expose] public section

/-! ## The block's size -/

/-- **The block log is at most `18`** from `2^12` rows on: at most a cache budget's rows. -/
theorem chosenLog_le {T N r ρ : Nat} (hN : 12 ≤ N) (hρ1 : 1 ≤ ρ) (hρ : ρ < N) : chosenLog T N r ρ ≤ 18 := by
  have pos : ∀ w, 1 ≤ planFit w r := fun w => by
    unfold planFit
    exact le_log2_of_pow_le (Nat.le_max_right _ _)
  have h17 := planFit_lt (w := 2 ^ 17) (rw := r) (by omega)
  have h18 := planFit_lt (w := 2 ^ 18) (rw := r) le_rfl
  have p17 := pos (2 ^ 17)
  have p18 := pos (2 ^ 18)
  have hpar : planParLog T N ≤ N - 8 := by
    unfold planParLog; simp only [hN, ↓reduceIte]; exact Nat.min_le_right _ _
  unfold chosenLog planDeepStart
  dsimp only
  generalize planFit (2 ^ 17) r = f17 at *
  generalize planFit (2 ^ 18) r = f18 at *
  generalize planParLog T N = pl at *
  have hdeep : (if N - ρ ≤ f18 then f18 else f17) ≤ 18 ∧ 1 ≤ (if N - ρ ≤ f18 then f18 else f17) := by
    split <;> omega
  generalize (if N - ρ ≤ f18 then f18 else f17) = dp at *
  have hc : 0 < max (max (N - dp) pl) ρ ∧ max (max (N - dp) pl) ρ < N := by omega
  simp only [hc, and_self, ↓reduceIte]
  omega

/-! ## The place -/

/-- **`commit_keeping`'s place of its sink**, from its start `m0` with the runtime at `σ0`, at the blocks `pin`. -/
@[reducible] def keepPlace [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (msg : List K) (pin : JPins) : Place where
  hdr := frameAt m0 1344
  env := frameAt m0 296
  vt := addrOf commitSinkVtableLabel
  np := pin.np
  up := pin.up
  ups := pin.ups
  N := codeLogOf m0
  cut := (builder0 lanes m0).cut
  lh := (builder0 lanes m0).leaves
  T := T
  b := pin.b
  k := keepLog T m0
  rw := rwOf m0
  rate := proveCommitLoc.rate m0
  lane := laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0))
  Arena := keepArena σ0 T sc lanes m0 pin
  Free := keepFree T sc
  d0 := m0.dmem

section
variable [Host]

/-- The builder's regions at the pins, without tables. -/
abbrev pinRegions (lanes : Nat) (m0 : MachineData) (pin : JPins) : List (BitVec 64 × Nat) :=
  merkleRegions (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
    (builder0 lanes m0).cut []

/-- The addresses of the read bytes. -/
abbrev readAddrs (m0 : MachineData) : List (BitVec 64) := readAddrsAt (frameAt m0 296)

/-- A read byte's value: the environment word holds the builder's address, `1344(%rsp)`; any other byte is as at the start. -/
abbrev readByte (m0 : MachineData) : BitVec 64 → UInt8 := readByteAt (frameAt m0 296) (frameAt m0 1344) m0.dmem

/-- **The read bytes as tables of one byte**, each address once. -/
abbrev readTabs (m0 : MachineData) : List (BitVec 64 × List UInt8) := readTabsAt (frameAt m0 296) (frameAt m0 1344) m0.dmem

/-- **The job's bytes with the read bytes** (`merkleJ`): all the bytes the job reads, its writes among them. -/
abbrev readJ (m0 : MachineData) (lanes : Nat) (pin : JPins) : BitVec 64 → Prop :=
  merkleJ (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (readTabs m0)

/-- **The Merkle sink's job at the pins with the read bytes and the flags' publication apart**: `readJob` with the
precondition `MerklePreP`, which also admits memory with the flags allocated and no block begun. -/
noncomputable abbrev readJobP (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) : SinkJob :=
  (keepPlace σ0 T sc lanes m0 msg pin).readJobP cx a

/-- **The sink's heap**: the flags' block once allocated, and the builder's blocks. -/
abbrev readHeap (lanes : Nat) (m0 : MachineData) (pin : JPins) : DataMem → List (BitVec 64 × Nat) :=
  fun d ↦ merkleHeap (frameAt m0 1344) d ++ (pinRegions lanes m0 pin).tail

/-- **What `CommitPre` does not say of `absorb`'s read-only data at the start** `m0`; the loaded image and the frame's
place.
- `tab`: each table but the round constants (`CommitPre` has these) holds its bytes, aligned, not wrapping around, off
  the environment word of the frame.
- `slot`: the `call_mut` slot, whose value `CommitPre` has, is off that word.
- `apart`: the tables and the slot are pairwise apart. Only `absorb`'s precondition asks it (`Regions` of `AbsorbPreW`);
  the job does not.
- `errno`: the GOT slot of `__errno_location` does not wrap around. -/
structure ReadImage (m0 : MachineData) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    ProverAsm.Statement.TableDataAt m0.dmem t ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬ InRange (frameAt m0 296) 8 q
  slot : ∀ q, InRange claimOnceSlot.1 8 q → ¬ InRange (frameAt m0 296) 8 q
  apart : (ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]).Pairwise
    fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  errno : NoWrap (gotAddr "__errno_location") 8

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **A block's rows are below `2^63` bytes**: at most `2^18` rows of at most `64` words. -/
theorem blockWords_lt (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    8 * (2 ^ keepLog T m0 * rwOf m0) < 2 ^ 63 := by
  obtain ⟨hLρ, -, hρ1, -, h64, -, -⟩ := plan_vals h
  have h6 : 6 < proveCommitLoc.logN m0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlr : logRowsOf m0 = proveCommitLoc.logN m0 - 6 := rfl
  have h18 : keepLog T m0 ≤ 18 := by
    rcases Nat.lt_or_ge (codeLogOf m0) 12 with h12 | h12
    · exact Nat.le_trans keepLog_le (by omega)
    · exact chosenLog_le h12 hρ1 (by omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h18) h64)) (by decide)

/-- **`new`'s leaf hasher is one `absorb` takes** (`LeafOk`): rows of `8 · rwOf m0` bytes, `8 ≤ rwOf m0 ≤ 64`, an
image of at most `512` bytes, not empty. -/
theorem leafOk_builder0 (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    LeafOk (builder0 lanes m0).leaves := by
  obtain ⟨-, -, -, h8, h64, -, -⟩ := plan_vals h
  refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
  · show 0 < 8 * rwOf m0
    omega
  · show 0 < 8 * 64 - (8 * 64 - 8 * nLanesOf m0) / LeanVM.Protocol.KeccakHash.rate * LeanVM.Protocol.KeccakHash.rate
    rw [show LeanVM.Protocol.KeccakHash.rate = 136 from rfl]
    generalize 8 * nLanesOf m0 = y
    omega
  · show 8 * 64 - (8 * 64 - 8 * nLanesOf m0) / LeanVM.Protocol.KeccakHash.rate * LeanVM.Protocol.KeccakHash.rate ≤
      ProverAsm.Statement.Keccak.stageTileBytes
    exact Nat.le_trans (Nat.sub_le _ _) (by decide)
  · show ProverAsm.Statement.Keccak.stageTileBytes * (8 * rwOf m0) < 2 ^ 64
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 h64)) (by decide)

/-- **The rows of block `t` of the codeword that the sink's call has are those of the model's task `t`.** -/
theorem keepRows_eq
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {t : Nat}
    (ht : t < 2 ^ (codeLogOf m0 - keepLog T m0)) :
    ProverAsm.Contract.Commit.Merkle.rowsOf (8 * rwOf m0) (keepBlk T m0 msg (t * 2 ^ keepLog T m0)) =
      keepRows msg m0 (keepLog T m0) t := by
  obtain ⟨-, h57, -, h8, -⟩ := plan_vals h
  have hk : keepLog T m0 ≤ codeLogOf m0 := keepLog_le
  have hlen : proveCommitLoc.msgLen m0 = msg.length := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlen, -⟩ := h
    exact hlen
  have hnl : msg.toArray.size >>> (proveCommitLoc.logN m0 - 6) = nLanesOf m0 := by
    rw [nLanesOf, hlen, List.size_toArray, Nat.shiftRight_eq_div_pow]
  have hrw : ProverAsm.Model.Merkle.rowWordsOf (nLanesOf m0) = rwOf m0 := rfl
  have hκ : codeLogOf m0 - proveCommitLoc.rate m0 = proveCommitLoc.logN m0 - 6 := by
    unfold codeLogOf; omega
  unfold keepBlk blockRows
  rw [rowsOf_range (r := rwOf m0) (by omega)]
  unfold keepRows commitRows
  rw [hnl, hrw]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  refine congrArg (fun l : List K ↦ l.flatMap K.toBytes) (List.map_congr_left fun l hl ↦ ?_)
  rw [List.mem_range] at hl
  have e1 : (i * rwOf m0 + l) / rwOf m0 = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero]
  have e2 : (i * rwOf m0 + l) % rwOf m0 = l := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  have hq : t * 2 ^ keepLog T m0 + i < 2 ^ codeLogOf m0 := by
    have := Nat.mul_le_mul_right (2 ^ keepLog T m0) (show t + 1 ≤ _ from ht)
    rw [← Nat.pow_add, Nat.sub_add_cancel hk, Nat.succ_mul] at this
    omega
  simp only [e1, e2, hκ]
  exact (encodeBuf_codeword (κ := proveCommitLoc.logN m0 - 6) (R := proveCommitLoc.rate m0)
    (Nat.le_trans h57 (by decide)) msg (nLanesOf m0) (rwOf m0) _ l hq).symm

/-- **The context of the windows' loop is the place's.** -/
theorem KeepCtx.place (hcx : KeepCtx cx T lanes m0 msg) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    (keepPlace σ0 T sc lanes m0 msg pin).CtxOk cx lanes := by
  refine .of_fields hcx.hh hcx.hb hcx.hc hcx.hl hcx.hπ hcx.hlh fun t ht ↦ ?_
  rw [hcx.hrows]
  exact keepRows_eq h ht

/-- The place's rows are the commit's. The unfolding is by hand: `rfl` evaluates the block size. -/
theorem keepPlace_blk : (keepPlace σ0 T sc lanes m0 msg pin).blk = keepBlk T m0 msg := by
  unfold Place.blk keepBlk
  dsimp only [keepPlace]

/-- The place's job without the read bytes is the commit's. -/
theorem keepPlace_keepJob (cx : Ctx) (a : BitVec 64) : keepJob cx σ0 T sc lanes m0 msg pin a = (keepPlace σ0 T sc lanes m0 msg pin).keepJob cx a := by
  unfold keepJob Place.keepJob
  rw [keepPlace_blk]

theorem keepPlace_sink : (keepPlace σ0 T sc lanes m0 msg pin).sink = keepSink m0 := rfl

theorem keepPlace_readJ : (keepPlace σ0 T sc lanes m0 msg pin).readJ = readJ m0 lanes pin := rfl

theorem keepPlace_readHeap : (keepPlace σ0 T sc lanes m0 msg pin).readHeap = readHeap lanes m0 pin := rfl

/-- `transform`'s arguments at the window `w` are those of the place. -/
theorem keepPlace_args (w : Nat) : (keepPlace σ0 T sc lanes m0 msg pin).ArgsOk w (keepArgs m0 msg pin.b w pin.buf) where
  N := rfl
  start := rfl
  numNtts := rfl
  lane := rfl
  sink := rfl
  first := rfl
  rows := rfl
  block := by dsimp only [keepPlace, TransformArgs.blockLog, keepArgs]

/-- **The sink's read-only data at the start**: the round constants and the `call_mut` slot from `CommitPre`, the others from `ReadImage`. -/
theorem ReadImage.place (hR : ReadImage m0) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : (keepPlace σ0 T sc lanes m0 msg pin).Image := by
  obtain ⟨-, -, -, -, -, -, -, -, hvt0, hrc, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
  have htab : ∀ t ∈ absorbTables, ProverAsm.Statement.TableDataAt m0.dmem t ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬ InRange (frameAt m0 296) 8 q := fun t ht => by
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      have hm : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      refine ⟨⟨hrc, ?_⟩, ?_, fun q hq he => ?_⟩
      · rw [show ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel = 1 by decide, Nat.mod_one]
      · show NoWrap _ ProverAsm.Statement.Keccak.rcBytes.length
        rw [rcBytes_length]; exact (h.regionEntry hm).1.1
      · have hq : InRange _ ProverAsm.Statement.Keccak.rcBytes.length q := hq
        rw [rcBytes_length] at hq
        exact hap q (slot_loc h (o' := 296) (n' := 8) (by decide) le_rfl le_rfl (by decide) (by decide) he) ⟨_, hm, hq⟩
    · exact hR.tab t ht hl
  exact ⟨htab, hvt0, hR.slot, hR.apart, hR.errno⟩

/-- **`CommitPre` places the GOT slot of `__errno_location` from two threads on**: it is one of `threadSyms`, so
`SharedApart` and `StartReady` speak of it. `GotApart` of the runtime's functions (`runtimeSyms`) does not. -/
theorem errno_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : InRange (gotAddr "__errno_location") 8 q) :
    (m0.dmem.get? q).isSome ∧ ¬ scratchRet m0 S q ∧ ¬ σ0.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRegions ((proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0) q := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hro, hst⟩, -⟩ := h.2.2.1
  have hth : ThreadRo q := .inl (.inl ⟨"__errno_location", by decide, hq⟩)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hro hT q hth
  exact ⟨(hst hT).1 q (.inr hth), h1, h2, h3, h4, fun hf => commitRo_not_frame (h5 _ List.mem_cons_self hf),
    fun ⟨r, hr, hin⟩ => h.regionsRo.not_ro hr hin (h5 r (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))) hin)⟩

end

end

#guard_axioms leafOk_builder0
#guard_axioms keepRows_eq
#guard_axioms KeepCtx.place
#guard_axioms ReadImage.place
#guard_axioms errno_start

end ProverAsm.Commit.X64.Keep
