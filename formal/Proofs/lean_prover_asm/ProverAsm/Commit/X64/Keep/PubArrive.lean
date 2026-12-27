module

public import ProverAsm.Commit.X64.Keep.PubAnchor
public import ProverAsm.Commit.X64.Keep.SegReturn
import ProverAsm.Heavy

/-!
# The segment of a sink call from boundary `2` through the block's first `lock xadd`

Segment `2` of `pSegs` is the claimed block's next three steps: its nodes at the cut, the climb, and the arrival at the
unit's counter. The call starts at `SinkAt2`, so other claims can have written nodes, counters and flags since the
call's entry. In the segment itself no other claim takes a step.

- `arriveWr`, `arriveRd`: the segment's access sets, from the call's registers and the job's pins. `arriveWr` holds the
  whole nodes' buffer, as `Complete.completeWr` does. It is not the set of the nodes that the block owns.
- `climbNd`, `blockClimb`: the nodes of a group's climb and of the block's. `arriveWrN`, `arriveRdN`: the access sets
  with any set of the nodes' bytes in place of the buffer. `sinkAt2_runN` and `sinkAt2_arriveN` are the theorems for
  each such set that holds `blockClimb`. The theorems for the whole buffer are corollaries.
- `sinkAt2_run`: the run of the machine, with the memories at its ends given for the builder alone.
- `sinkAt2_arriveT`: the segment. It ends at a stop, at the `lock xadd`, or at `absorb`'s epilogue. The last case is a
  block whose group is the whole level of the cut: it has no `lock xadd`. In the model its climb goes to the root and
  its third step changes nothing. After the `lock xadd`, or at the epilogue, memory represents the model's state after
  the segment. The theorem also gives what the next boundary keeps: the claim's place in the model, the counter that the
  `lock xadd` counts, the bytes that stay mapped, and `complete`'s return in some memory (`RetIn`).
- `sinkAt2_arrive`: the same without the last sentence.

`absorb`'s facts compare the nodes and the counters with an entry's memory. The entry here is `sinkAt2_absorbT`'s: the
memory at the start of the segment, with the block's flag clear.

Not here: the boundary after the `lock xadd`, and what another claim's step does to the facts there.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- **What the segment writes** before its `lock xadd`, for the call entered with the data `m`: its stack and return
address, and the nodes' buffer. -/
def arriveWr (Ss : Nat) (m0 : MachineData) (pin : JPins) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m Ss q ∨ InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)) q

/-- **What the segment reads** before its `lock xadd`: what it writes, the counters' outer box, the builder's header
without its `OnceLock`, the `len` words of the rows, the tables, and the GOT slots of `memset` and `memcpy`. -/
def arriveRd [Kraken.Labels] (Ss : Nat) (m0 : MachineData) (pin : JPins) (len : Nat) (m : MachineData)
    (q : BitVec 64) : Prop :=
  arriveWr Ss m0 pin m q ∨ InRange pin.up (16 * pin.ups.length) q ∨ Absorb.headO (frameAt m0 1344) q ∨
    InRange (reg m .rdx) (8 * len) q ∨ (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨
    InRange (gotAddr "memset") 8 q ∨ InRange (gotAddr "memcpy") 8 q

/-- **The nodes of the climb of a group**, `n` nodes of level `L` from `F`, in the job's tree (`climbSet`). -/
abbrev climbNd (m0 : MachineData) (pin : JPins) (L F n : Nat) : BitVec 64 → Prop :=
  climbSet pin.np (2 ^ codeLogOf m0) (builder0 4 m0).cut L F n

/-- The nodes of the climb of the block from row `first`: its nodes at the cut and their ancestors, up to the block's
first `lock xadd`. -/
abbrev blockClimb (cx : Ctx) (m0 : MachineData) (pin : JPins) (first : Nat) : BitVec 64 → Prop :=
  climbNd m0 pin (builder0 4 m0).cut (first >>> (builder0 4 m0).cut) (2 ^ cx.sh.b >>> (builder0 4 m0).cut)

/-- `arriveWr` with any set `Nd` of the nodes' bytes in place of the whole buffer. -/
def arriveWrN (Ss : Nat) (m : MachineData) (Nd : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  scratchRet m Ss q ∨ Nd q

/-- `arriveRd` with any set `Nd` of the nodes' bytes in place of the whole buffer. -/
def arriveRdN [Kraken.Labels] (Ss : Nat) (m0 : MachineData) (pin : JPins) (len : Nat) (m : MachineData)
    (Nd : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  arriveWrN Ss m Nd q ∨ InRange pin.up (16 * pin.ups.length) q ∨ Absorb.headO (frameAt m0 1344) q ∨
    InRange (reg m .rdx) (8 * len) q ∨ (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨
    InRange (gotAddr "memset") 8 q ∨ InRange (gotAddr "memcpy") 8 q

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The machine's run of the segment**, from boundary `2`: `cXs_to_arriveN` from the entry of `sinkAt2_absorbT`. The
entry `m1` has the memory `D` of `st` with the block's flag clear. `D` represents the configuration `x`, in which the
block is at its first step. The memories at the ends are given for the builder alone (`RepMem`), not for the model's
state.

The sets have any set `Nd` of the nodes' bytes that holds the nodes of the block's climb (`blockClimb`). -/
theorem sinkAt2_runN {Nd : BitVec 64 → Prop} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) {σ₀ : RtState}
    {pr : RtState → Prop}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl Sc S0 : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop}
    (hNd : ∀ q, blockClimb cx m0 pin (callRow cx m0 msg pin w i) q → Nd q)
    (hRd : ∀ q, arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m Nd q → Rd q)
    (hWr : ∀ q, arriveWrN Ss m Nd q → Wr q) :
    let p := frameAt m0 1344
    let uptr := fun j => pin.ups.getD j 0
    let first := callRow cx m0 msg pin w i
    let xs := callRows cx m0 msg pin w i
    let D := clearFlag p st.data.dmem (first / 2 ^ cx.sh.b)
    ∃ (d0 : DataMem) (x : MerkleConf) (m1 : MachineData) (g : Nat → BitVec 64),
      RepP cx p pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 (keepArena σ0 T sc 4 m0 pin) (keepFree T sc) 0
        (D, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧ Sink.Tail { m with dmem := D } m1 ∧ reg m1 .rdi = p ∧
      AbsorbPreW rt Ss 4 σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs m1 ∧
      Absorb.HashedOk x.1 first xs ∧ Absorb.Shape x.1 xs g ∧ Absorb.Block x.1 first g ∧
      RepMem pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 D x.1 ∧
      let Ret := fun st₁ : MachineState ↦ ∃ g', AtF ka m1 Absorb.fsz σ₀ Ss
        (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D)) Absorb.cC
        (Absorb.PC rt Ss 4 σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D))
          (Xn m1 x.1 pin.np pin.up pin.ups) x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs) g' st₁
        (rtRel σ₀.own)
      let n := (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut
      let F := first >>> x.1.cut
      let L := x.1.cut + Builder.climbHeight 4 n
      let r := runAbsorb keccakF1600 2 (.node 64 x.1.cut F n) (Absorb.hashedSt x.1 first xs)
      runAbsorb cx.π 3 (.claimed (first / 2 ^ cx.sh.b * 2 ^ cx.sh.b) (cx.rows (first / 2 ^ cx.sh.b))) x.1 = r ∧
      Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
        ((∀ q, HeapAt (merkleHeap p) st.data.dmem q → ¬ scratchRet m Ss q) ∧
          ((Ret st₁ ∧ r.2 = .done ∧
              RepMem pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 st₁.data.dmem r.1 ∧
              ∀ q, ¬ scratchRet m Ss q → ¬ InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
                st₁.data.dmem.get? q = st.data.dmem.get? q) ∨
            ∃ C : Complete.Call, XaddCall kq Sc S0 m1 x.1 pin.np pin.up pin.ups first xs Ret C st₁ ∧
              AtomicAt Host.exe [(unitAddr uptr L
                ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)), 8)] st₁ ∧
              step1 Host.exe st₁ fun st₂ ↦ XAt kq C r.1 r.2 st₂ ∧
                RepMem pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 st₂.data.dmem r.1 ∧
                ∀ q, ¬ scratchRet m Ss q → ¬ InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
                  st₂.data.dmem.get? q = st.data.dmem.get? q))) st := by
  intro p uptr first xs D
  have hL := layout_of_pin h hS hps
  have hups := ups_of_pin hps
  obtain ⟨d0, x, m1, g, hR, hst, hA, hX, hd27, hT, hp1⟩ := sinkAt2_absorbT h hS hRI hps hcx hfa hSs h2 hsees
    (t := first / 2 ^ cx.sh.b) (D₁ := D) rfl rfl
  obtain ⟨s₁, h0, -⟩ := h2.claimed
  -- the call's facts in the memory `D`
  obtain ⟨σ, hpre⟩ := h0.callPre h hS hps hfa
  obtain ⟨-, -, -, -, -, hInv, -⟩ := hpre
  have hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (builder0 4 m0).leaves (readTabs m0) (keepArena σ0 T sc 4 m0 pin)
      (keepFree T sc) D := hInv
  have hfit : MerkleFits (frameAt m0 1344) cx.sh.b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i).length
      s₁.1 := h0.fits
  obtain ⟨hxs, -⟩ := id h0.pre
  obtain ⟨hC, e3⟩ := block_facts h hcx hR hst hxs hfit.2.1
  have hrx := repMem_of_repP hL hInv hR
  have hrx1 : RepMem pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 m1.dmem x.1 := by
    rw [hT.1]; exact hrx
  -- the access sets, at the entry `m1`
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail hT).trans rfl
  have hrdx : reg m1 .rdx = reg m .rdx := hT.2.2.2 .rdx (by decide)
  have hsr : ∀ q, scratchRet m1 Ss q → scratchRet m Ss q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [hrsp] at hq
  have hsr' : ∀ q, scratchRet m Ss q → scratchRet m1 Ss q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [hrsp]
  have hW1 : ∀ q, segWrN Ss m1 Nd q → arriveWrN Ss m Nd q := fun q hq ↦ Or.imp_left (hsr q) hq
  obtain ⟨-, h27, hPS⟩ := hX.p
  obtain ⟨-, -, -, hsh, hbk, -⟩ := hPS (by rw [← h27]; exact hd27)
  -- the nodes of the block's climb
  have hlr : (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length = 2 ^ cx.sh.b := by
    obtain ⟨hr0, hl8⟩ := rowBlock_readP h hcx hR hxs
    exact (Absorb.rows_length hsh).trans (hbk.1.trans (congrArg (2 ^ ·) (blockLog_of hsh hbk hr0 hl8)))
  have hNd1 : ∀ q, blockSet x.1 pin.np first xs q → Nd q := fun q hq ↦ hNd q (by
    unfold blockSet at hq
    rw [hlr, hrx.numLeaves_eq, hrx.cut_eq] at hq
    exact hq)
  have hR1 : ∀ q, segRdN Ss m1 x.1 pin.np pin.up pin.ups first xs Nd q → Rd q := fun q hq ↦ hRd q (by
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inl (hW1 q hq)
    · exact .inr (.inl hq)
    · exact .inl (hW1 q (blockWr_segN hA hsh hbk hNd1 hq))
    · rw [hp1] at hq
      exact .inr (.inr (.inl hq))
    · rw [hrdx] at hq
      exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq))))
  have hrun0 := cXs_to_arriveN (rt' := { rt with pre := pr }) (Rd := Rd) (Wr := Wr) hpa hpq hA hC hSs hbl hleaf hSl hSc
    hb hHM hS0 hNd1 hR1 (fun q hq ↦ hWr q (hW1 q hq)) hrx1 hups.2 hX
  have hrun : Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) _ _ := hrun0.of_imp fun _ _ h' ↦ Or.inl h'
  refine ⟨d0, x, m1, g, hR, hst, hT, hp1, hA, hC, hsh, hbk, hrx, ?_⟩
  intro Ret n F L r
  refine ⟨e3, hrun.monoR fun st₁ hs1 ↦ ?_⟩
  rcases hs1 with hs1 | ⟨-, hheap, hs1⟩
  · exact .inl hs1
  rw [hp1] at hheap
  refine .inr ⟨fun q hq hq' ↦ hheap q hq (hsr' q hq'), ?_⟩
  rcases hs1 with ⟨hr, hdn, hM, hf⟩ | ⟨C, hxC, hat, hstep⟩
  · exact .inl ⟨hr, hdn, hM, fun q hq hnb ↦ hf q (fun h' ↦ hq (hsr q h')) hnb⟩
  · exact .inr ⟨C, hxC, hat, step1_mono hstep fun st₂ ⟨q1, q2, q3⟩ ↦
      ⟨q1, q2, fun q hq hnb ↦ q3 q (fun h' ↦ hq (hsr q h')) hnb⟩⟩

/-- `sinkAt2_runN` for the whole nodes' buffer. -/
theorem sinkAt2_run {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) {σ₀ : RtState}
    {pr : RtState → Prop}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl Sc S0 : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, arriveRd Ss m0 pin (callRows cx m0 msg pin w i).length m q → Rd q)
    (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) :
    let p := frameAt m0 1344
    let uptr := fun j => pin.ups.getD j 0
    let first := callRow cx m0 msg pin w i
    let xs := callRows cx m0 msg pin w i
    let D := clearFlag p st.data.dmem (first / 2 ^ cx.sh.b)
    ∃ (d0 : DataMem) (x : MerkleConf) (m1 : MachineData) (g : Nat → BitVec 64),
      RepP cx p pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 (keepArena σ0 T sc 4 m0 pin) (keepFree T sc) 0
        (D, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧ Sink.Tail { m with dmem := D } m1 ∧ reg m1 .rdi = p ∧
      AbsorbPreW rt Ss 4 σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs m1 ∧
      Absorb.HashedOk x.1 first xs ∧ Absorb.Shape x.1 xs g ∧ Absorb.Block x.1 first g ∧
      RepMem pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 D x.1 ∧
      let Ret := fun st₁ : MachineState ↦ ∃ g', AtF ka m1 Absorb.fsz σ₀ Ss
        (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D)) Absorb.cC
        (Absorb.PC rt Ss 4 σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D))
          (Xn m1 x.1 pin.np pin.up pin.ups) x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs) g' st₁
        (rtRel σ₀.own)
      let n := (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut
      let F := first >>> x.1.cut
      let L := x.1.cut + Builder.climbHeight 4 n
      let r := runAbsorb keccakF1600 2 (.node 64 x.1.cut F n) (Absorb.hashedSt x.1 first xs)
      runAbsorb cx.π 3 (.claimed (first / 2 ^ cx.sh.b * 2 ^ cx.sh.b) (cx.rows (first / 2 ^ cx.sh.b))) x.1 = r ∧
      Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
        ((∀ q, HeapAt (merkleHeap p) st.data.dmem q → ¬ scratchRet m Ss q) ∧
          ((Ret st₁ ∧ r.2 = .done ∧
              RepMem pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 st₁.data.dmem r.1 ∧
              ∀ q, ¬ scratchRet m Ss q → ¬ InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
                st₁.data.dmem.get? q = st.data.dmem.get? q) ∨
            ∃ C : Complete.Call, XaddCall kq Sc S0 m1 x.1 pin.np pin.up pin.ups first xs Ret C st₁ ∧
              AtomicAt Host.exe [(unitAddr uptr L
                ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)), 8)] st₁ ∧
              step1 Host.exe st₁ fun st₂ ↦ XAt kq C r.1 r.2 st₂ ∧
                RepMem pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 st₂.data.dmem r.1 ∧
                ∀ q, ¬ scratchRet m Ss q → ¬ InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
                  st₂.data.dmem.get? q = st.data.dmem.get? q))) st :=
  sinkAt2_runN (Nd := InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)))
    hpa hpq h hS hRI hps hcx hfa hSs h2 hsees hbl hleaf hSl hSc hb hHM hS0
    (fun _ hq ↦ climbSet_buf rfl hq) hRd hWr

/-- **From boundary `2` through the block's first `lock xadd`.** The call is at `SinkAt2` in `st`, the model in `s`, and
`s'` is the model's state after segment `2`. `D` is the memory of `st` with the block's flag clear. `D` represents some
builder, that of `x`, and `absorb`'s precondition holds of it at an entry `m1` in `D`. From `st`, each step within `Rd`
and `Wr`, the machine gets to one of:

- a stop;
- the first `lock xadd` of the call `C` of `complete` (`XaddCall`). It is at an atomic access to the counter of the unit
  that the block's group arrives at. One machine step then gives the boundary `XAt` of `C` at the model's builder and
  place `r`, and memory that represents `s'`;
- `absorb`'s epilogue after `complete` returned (`Ret`). The model's task is done, and memory represents `s'`.

In the last two, a byte off the call's stack, the nodes and the counters is as in `st`, and each byte that is not the
runtime's stays mapped. The claim holds its task at `r`'s place.

The sets have any set `Nd` of the nodes' bytes that holds the nodes of the block's climb (`blockClimb`). -/
theorem sinkAt2_arriveN {Nd : BitVec 64 → Prop} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) {σ₀ : RtState}
    {pr : RtState → Prop}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl Sc S0 : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop}
    (hNd : ∀ q, blockClimb cx m0 pin (callRow cx m0 msg pin w i) q → Nd q)
    (hRd : ∀ q, arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m Nd q → Rd q)
    (hWr : ∀ q, arriveWrN Ss m Nd q → Wr q) :
    let p := frameAt m0 1344
    let uptr := fun j => pin.ups.getD j 0
    let first := callRow cx m0 msg pin w i
    let xs := callRows cx m0 msg pin w i
    let D := clearFlag p st.data.dmem (first / 2 ^ cx.sh.b)
    let segs := pSegs cx p pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin)
      (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    ∃ (x : MerkleConf) (m1 : MachineData), Sink.Tail { m with dmem := D } m1 ∧ reg m1 .rdi = p ∧
      (x.1.leaves = cx.lh ∧ x.1.cut = cx.sh.c ∧ x.1.numLeaves = 2 ^ cx.sh.h) ∧
      AbsorbPreW rt Ss 4 σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs m1 ∧
      let Ret := fun st₁ : MachineState ↦ ∃ g', AtF ka m1 Absorb.fsz σ₀ Ss
        (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D)) Absorb.cC
        (Absorb.PC rt Ss 4 σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D))
          (Xn m1 x.1 pin.np pin.up pin.ups) x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs) g' st₁
        (rtRel σ₀.own)
      let n := (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut
      let F := first >>> x.1.cut
      let L := x.1.cut + Builder.climbHeight 4 n
      let r := runAbsorb keccakF1600 2 (.node 64 x.1.cut F n) (Absorb.hashedSt x.1 first xs)
      let Frame := fun d : DataMem ↦ ∀ q, ¬ scratchRet m Ss q →
        ¬ InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut q → d.get? q = st.data.dmem.get? q
      s'.2 c (first / 2 ^ cx.sh.b) = some r.2 ∧
      InUnits (2 ^ codeLogOf m0) L ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)) ∧
      Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
        (∃ C : Complete.Call, XaddCall kq Sc S0 m1 x.1 pin.np pin.up pin.ups first xs Ret C st₁ ∧
          AtomicAt Host.exe
            [(unitAddr uptr L ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)), 8)] st₁ ∧
          step1 Host.exe st₁ fun st₂ ↦ XAt kq C r.1 r.2 st₂ ∧ readPRep cx σ0 T sc 4 m0 pin w st₂.data.dmem s' ∧
            Frame st₂.data.dmem ∧ KeptOff σ₀.own st.data.dmem st₂.data.dmem ∧
            RetIn Ret C (InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut) st₂.data.dmem) ∨
        (Ret st₁ ∧ r.2 = .done ∧ readPRep cx σ0 T sc 4 m0 pin w st₁.data.dmem s' ∧ Frame st₁.data.dmem ∧
          KeptOff σ₀.own st.data.dmem st₁.data.dmem)) st := by
  intro p uptr first xs D segs s'
  have hL := layout_of_pin h hS hps
  have hups := ups_of_pin hps
  obtain ⟨d0, x, m1, g, hR, hst, hT, hp1, hA, hC, hsh, hbk, hrx, e3, hrun⟩ := sinkAt2_runN (pr := pr) hpa hpq h hS hRI
    hps hcx hfa hSs h2 hsees hbl hleaf hSl hSc hb hHM hS0 hNd hRd hWr
  obtain ⟨s₁, h0, hs⟩ := h2.claimed
  -- the call's facts in the memory `D`
  obtain ⟨σ, hpre⟩ := h0.callPre h hS hps hfa
  obtain ⟨-, -, -, -, -, hInv, -, -, -, -, -, hsJ, -⟩ := hpre
  have hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (builder0 4 m0).leaves (readTabs m0) (keepArena σ0 T sc 4 m0 pin)
      (keepFree T sc) D := hInv
  have hrx1 : RepMem pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 m1.dmem x.1 := by
    rw [hT.1]; exact hrx
  -- the claim holds the block's task in the model
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h hS hps
  have hc : callRow cx m0 msg pin w i / 2 ^ cx.sh.b ∈ Ctx.claimBlocks (winTask cx pin w) c := by
    rw [callRow_task h hps hcx w i]
    have h1 := h0.lo
    have h3 := h0.hi
    exact List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩
  have hcw : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := h0.claim.2.1
  have hrep2 := h2.rep
  rw [hs] at hrep2
  have hs' : s' = runSteps (List.replicate 3 (liftStep c (cstep cx (frameAt m0 1344) pin.np
      (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) c
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)))) s :=
    (pSegs_two_run cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i s).trans
        (congrArg (fun t ↦ runSteps (List.replicate 3 (liftStep c (cstep cx (frameAt m0 1344) pin.np
          (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a)
          c t))) s) (callRow_task h hps hcx w i)).symm
  rw [hs] at hs'
  -- the nodes and the counters in `st` are those of `D`: the flag's byte is neither
  have htG : callRow cx m0 msg pin w i / 2 ^ cx.sh.b < cx.G0 := lt_of_atStartP hR hst
  have hgD := samePRep_flags hL h2.rep h2.once
  have hAD := hgD.1.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (by rw [hgD.2]; exact htG)
  have hsD := clearFlag_out (p := frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
  have hMe : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
      st.data.dmem.get? q = D.get? q := fun q hq ↦
    (hsD q fun h' ↦ hL.arena _ hAD (by rw [← eq_of_sub_lt_one h']; exact hq)).symm
  have hm1 : ∀ q, (st.data.dmem.get? q).isSome → (m1.dmem.get? q).isSome := fun q hm ↦ by
    rw [hT.1]
    show ((clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)).get? q).isSome
    rw [clearFlag_get]
    split
    · rfl
    · exact hm
  refine ⟨x, m1, hT, hp1, repP_shape hR, hA, ?_⟩
  intro Ret n F L r Frame
  have hloc : s'.2 c (first / 2 ^ cx.sh.b) = some r.2 := by
    rw [hs']
    exact (arrive_place hL hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hc hcw hRy hy hrep2 hR hst hrx hMe).trans
      (congrArg (fun q ↦ some q.2) e3)
  refine ⟨hloc, block_inUnits hsh hbk hrx.numLeaves_eq, hrun.monoR fun st₁ hs1 ↦ ?_⟩
  rcases hs1 with hs1 | ⟨hheap, hs1⟩
  · exact .inl hs1
  -- memory after the three steps represents the model's state after them
  have hfin : ∀ M : DataMem, RepMem pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 M r.1 →
      Frame M → readPRep cx σ0 T sc 4 m0 pin w M s' := fun M hM hf ↦ by
    rw [hs']
    refine samePRep_arrive hL hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hc hcw hRy hy hrep2 hR hst hrx hMe ?_
      fun q hj hnb ↦ hf q (fun hq ↦ Or.elim hj (hsJ q hq) fun hh ↦ hheap q hh hq) hnb
    exact (congrArg (fun q ↦ RepMem pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 M q.1)
      e3).mpr hM
  rcases hs1 with ⟨hr, hdn, hM, hf⟩ | ⟨C, hxC, hat, hstep⟩
  · obtain ⟨g', hr'⟩ := id hr
    exact .inr (.inr ⟨hr, hdn, hfin _ hM hf, hf, fun q ho hm ↦ hr'.kept.getRt ho (hm1 q hm)⟩)
  refine .inr (.inl ⟨C, hxC, hat, step1_mono hstep fun st₂ ⟨q1, q2, q3⟩ ↦ ?_⟩)
  -- `complete`'s return, in a memory with the block's other steps done
  obtain ⟨dF, t1, t2, t3, t4⟩ := arrive_rest hL (free_of_inv hInv) hfa hR hst hcx.hπ e3 q2
  obtain ⟨k1, k2⟩ := hxC.keptRet hA hC hsh hbk hups.2 hrx1 q1 t1 t2 t3 t4
  exact ⟨q1, hfin _ q2 q3, q3, fun q ho hm ↦ k1 q ho (hm1 q hm), k2⟩

/-- `sinkAt2_arriveN` for the whole nodes' buffer. -/
theorem sinkAt2_arriveT {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) {σ₀ : RtState}
    {pr : RtState → Prop}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl Sc S0 : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, arriveRd Ss m0 pin (callRows cx m0 msg pin w i).length m q → Rd q)
    (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) :
    let p := frameAt m0 1344
    let uptr := fun j => pin.ups.getD j 0
    let first := callRow cx m0 msg pin w i
    let xs := callRows cx m0 msg pin w i
    let D := clearFlag p st.data.dmem (first / 2 ^ cx.sh.b)
    let segs := pSegs cx p pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin)
      (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    ∃ (x : MerkleConf) (m1 : MachineData), Sink.Tail { m with dmem := D } m1 ∧ reg m1 .rdi = p ∧
      (x.1.leaves = cx.lh ∧ x.1.cut = cx.sh.c ∧ x.1.numLeaves = 2 ^ cx.sh.h) ∧
      AbsorbPreW rt Ss 4 σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs m1 ∧
      let Ret := fun st₁ : MachineState ↦ ∃ g', AtF ka m1 Absorb.fsz σ₀ Ss
        (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D)) Absorb.cC
        (Absorb.PC rt Ss 4 σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D))
          (Xn m1 x.1 pin.np pin.up pin.ups) x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs) g' st₁
        (rtRel σ₀.own)
      let n := (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut
      let F := first >>> x.1.cut
      let L := x.1.cut + Builder.climbHeight 4 n
      let r := runAbsorb keccakF1600 2 (.node 64 x.1.cut F n) (Absorb.hashedSt x.1 first xs)
      let Frame := fun d : DataMem ↦ ∀ q, ¬ scratchRet m Ss q →
        ¬ InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut q → d.get? q = st.data.dmem.get? q
      s'.2 c (first / 2 ^ cx.sh.b) = some r.2 ∧
      InUnits (2 ^ codeLogOf m0) L ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)) ∧
      Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
        (∃ C : Complete.Call, XaddCall kq Sc S0 m1 x.1 pin.np pin.up pin.ups first xs Ret C st₁ ∧
          AtomicAt Host.exe
            [(unitAddr uptr L ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)), 8)] st₁ ∧
          step1 Host.exe st₁ fun st₂ ↦ XAt kq C r.1 r.2 st₂ ∧ readPRep cx σ0 T sc 4 m0 pin w st₂.data.dmem s' ∧
            Frame st₂.data.dmem ∧ KeptOff σ₀.own st.data.dmem st₂.data.dmem ∧
            RetIn Ret C (InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut) st₂.data.dmem) ∨
        (Ret st₁ ∧ r.2 = .done ∧ readPRep cx σ0 T sc 4 m0 pin w st₁.data.dmem s' ∧ Frame st₁.data.dmem ∧
          KeptOff σ₀.own st.data.dmem st₁.data.dmem)) st :=
  sinkAt2_arriveN (Nd := InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)))
    hpa hpq h hS hRI hps hcx hfa hSs h2 hsees hbl hleaf hSl hSc hb hHM hS0
    (fun _ hq ↦ climbSet_buf rfl hq) hRd hWr

/-- **From boundary `2` through the block's first `lock xadd`**: `sinkAt2_arriveT` without what the next boundary
keeps. -/
theorem sinkAt2_arrive {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) {σ₀ : RtState}
    {pr : RtState → Prop}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl Sc S0 : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, arriveRd Ss m0 pin (callRows cx m0 msg pin w i).length m q → Rd q)
    (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) :
    let p := frameAt m0 1344
    let uptr := fun j => pin.ups.getD j 0
    let first := callRow cx m0 msg pin w i
    let xs := callRows cx m0 msg pin w i
    let D := clearFlag p st.data.dmem (first / 2 ^ cx.sh.b)
    let segs := pSegs cx p pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin)
      (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    ∃ (x : MerkleConf) (m1 : MachineData), Sink.Tail { m with dmem := D } m1 ∧
      AbsorbPreW rt Ss 4 σ₀ x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs m1 ∧
      let Ret := fun st₁ : MachineState ↦ ∃ g', AtF ka m1 Absorb.fsz σ₀ Ss
        (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D)) Absorb.cC
        (Absorb.PC rt Ss 4 σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsHeld m0 D))
          (Xn m1 x.1 pin.np pin.up pin.ups) x.1 pin.np pin.up pin.ups (flagsHeld m0 D) (flagsDone p D) first xs) g' st₁
        (rtRel σ₀.own)
      let n := (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut
      let F := first >>> x.1.cut
      let L := x.1.cut + Builder.climbHeight 4 n
      let r := runAbsorb keccakF1600 2 (.node 64 x.1.cut F n) (Absorb.hashedSt x.1 first xs)
      let Frame := fun d : DataMem ↦ ∀ q, ¬ scratchRet m Ss q →
        ¬ InBuilder pin.np uptr (2 ^ codeLogOf m0) (builder0 4 m0).cut q → d.get? q = st.data.dmem.get? q
      Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
        (∃ C : Complete.Call, XaddCall kq Sc S0 m1 x.1 pin.np pin.up pin.ups first xs Ret C st₁ ∧
          AtomicAt Host.exe
            [(unitAddr uptr L ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)), 8)] st₁ ∧
          step1 Host.exe st₁ fun st₂ ↦ XAt kq C r.1 r.2 st₂ ∧ readPRep cx σ0 T sc 4 m0 pin w st₂.data.dmem s' ∧
            Frame st₂.data.dmem) ∨
        (Ret st₁ ∧ r.2 = .done ∧ readPRep cx σ0 T sc 4 m0 pin w st₁.data.dmem s' ∧ Frame st₁.data.dmem)) st := by
  intro p uptr first xs D segs s'
  obtain ⟨x, m1, hT, -, -, hA, -, -, hrun⟩ := sinkAt2_arriveT (pr := pr) hpa hpq h hS hRI hps hcx hfa hSs h2 hsees hbl
    hleaf hSl hSc hb hHM hS0 hRd hWr
  refine ⟨x, m1, hT, hA, hrun.monoR fun st₁ hs ↦ ?_⟩
  rcases hs with hs | ⟨C, hxC, hat, hstep⟩ | ⟨hr, hd, h1, h2', -⟩
  · exact .inl hs
  · exact .inr (.inl ⟨C, hxC, hat, step1_mono hstep fun _ ⟨q1, q2, q3, _⟩ ↦ ⟨q1, q2, q3⟩⟩)
  · exact .inr (.inr ⟨hr, hd, h1, h2'⟩)

end

end

#guard_axioms sinkAt2_runN
#guard_axioms sinkAt2_run
#guard_axioms sinkAt2_arriveN
#guard_axioms sinkAt2_arriveT
#guard_axioms sinkAt2_arrive

end ProverAsm.Commit.X64.Keep
