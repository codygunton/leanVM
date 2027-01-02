module

public import ProverAsm.Commit.X64.Keep.LoneRun
public import ProverAsm.Commit.X64.Absorb.Placed
import ProverAsm.Heavy

/-!
# The sink's own contract from the four contracts of the C library

`transform`'s contract takes two facts of its sink: the code's steps between the threads (`Keep/SinkCallees.lean`), and
`SinkSpec`, the contract of one call. `SinkSpec` says nothing of a call alone on the builder: its precondition holds in
a memory where other claims are in the middle of their blocks. There `absorb`'s precondition does not hold
(`Keep/AbsorbSeq.lean`), so `absorb_spec_stack` does not give it. Its weak precondition holds (`AbsorbPreW`), and the
run of the model gives what else `complete` asks (`HashedOk`). So the run goes through `absorb`'s own steps and the
contracts of its callees: `leaf_hash_correct`, `hash_many_spec_placed` and `complete_runs`.

The premises on the runtime are `OnceCallSpec`, `CallocSpec`, `MemsetSpec` and `MemcpySpec`, no more.

- `Framed W`: a run of the program that writes only `W`, as one step. The runs of `absorb` for each step relation
  (`Absorb.cS_to_intoR_any`) hold under it, so they give what the call leaves as it was.
- `cXs_to_ret`: from `absorb`'s claimed flag to its epilogue. The bytes written are the stack's, the nodes' and the
  counters'.
- `samePRep_rest`: the model's part, for any count of steps of the claimed block.
- `sinkAt1_call`: from boundary `1` to the block's claim, boundary `2`. `sinkAt2_call`: from there to the return.
- `sink_call`: the call with its exact stop, at a runtime with a stronger invariant. `sinkSpec_call`: the contract, its
only stop that of `calloc`'s call.
  `sinkSpec_callees` (`Keep/SinkCallees.lean`) has it from the placed code.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Statement.Keccak
open ProverAsm.Bus.X64.Coarsen (usize_known)
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn blockRd blockWr)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## A run with its writes, as one step -/

/-- **A run of the program that writes only `W`**, taken as one step. -/
def Framed [Host] (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  Eventually (step1 Host.exe) (fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem W) s

section
variable [Host] {W : BitVec 64 → Prop}

/-- A run of such steps is one run of the program with the same writes. -/
theorem framed_run {P : MachineState → Prop} {s : MachineState} (h : Eventually (Framed W) P s) :
    Eventually (step1 Host.exe) (fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem W) s := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl⟩
  | step s mid h _ ih =>
    exact Eventually.bindR (R := step1 Host.exe) h fun s1 ⟨hm, hs⟩ ↦
      (ih s1 hm).monoR fun _ ⟨hp, hs2⟩ ↦ ⟨hp, fun q hq ↦ (hs2 q hq).trans (hs q hq)⟩

/-- **A function's contract as one such step**, for the calls `P2` whose posts write only `W`. -/
theorem framed_spec {entry : Int64} {P P2 : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec entry P Q) (hf : ∀ m m', P2 m → Q m m' → SameOutside m.dmem m'.dmem W) :
    SpecR (Framed W) entry (fun m ↦ P m ∧ P2 m) Q := fun m ⟨h1, h2⟩ ↦
  .step _ (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data)
    ((h m h1).monoR fun st hs ↦ ⟨hs, hf m st.data h2 hs.2.2⟩) fun _ hs ↦ .done _ hs

/-- `absorb`'s own steps write only its stack. -/
theorem liftO_framed {S : Nat} {m0 : MachineData} (hW : ∀ q, scratchRet m0 S q → W q) :
    Absorb.LiftO S m0 (Framed W) := fun _ _ h ↦
  .step _ _ (NativeRustcX64.Eventually.bind (Kraken.Effects.AllAcc.step1 (step1Acc_frame h)) fun _ ⟨h1, h2⟩ ↦
    .done _ ⟨h1, fun q hq ↦ h2 q fun h ↦ hq (hW q h)⟩) fun _ h ↦ .done _ h

/-- **The callees of `absorb` before `complete`, from their contracts**, writing only the block's bytes. -/
theorem blockCalls_framed {rt : Runtime} {S Sl Sh Sm : Nat} {m0 : MachineData} {st : Builder} {np : BitVec 64} {first : Nat}
    {xs : List K} (hleaf : LeafHashSpec rt Sl) (hhm : HashManySpec rt Sh) (hmc : MemcpySpec rt Sm) :
    Absorb.BlockCalls rt (Framed (blockWr S m0 st np first xs)) S m0 st np first xs Sl Sh Sm where
  leaf := framed_spec hleaf fun _ _ h hQ q hq ↦ hQ.2.1.1 q fun h' ↦ hq (h.2 q (h'.elim .inr fun h' ↦
    .inl (Absorb.scratchRet_of_scratch h')))
  many := framed_spec hhm fun _ _ h hQ q hq ↦ hQ.2.1.1 q fun h' ↦ hq (h.2 q (h'.elim .inr fun h' ↦
    .inl (Absorb.scratchRet_of_scratch h')))
  copy m h := framed_spec (P2 := fun m ↦
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m Sm q → blockRd S m0 st np first xs q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m Sm q → blockWr S m0 st np first xs q) hmc
    (fun _ _ h hQ ↦ upToScratch_frame hQ.1 (fun _ hq ↦ hq.2.2.1) h.2) m ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

end

/-! ## `absorb` from the claimed flag to its epilogue -/

section
variable [Host] {ka : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData}

/-- **From the claimed flag to `absorb`'s epilogue**, or a stop if the flag was set before, by the program's own steps,
from the contracts of its callees. The run writes only the call's stack, the nodes and the counters. -/
theorem cXs_to_ret {rt' : Runtime} {Sl Sh Sm Sc : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hcomp : Complete.CompleteRuns rt Sc 4)
    (hleaf : LeafHashSpec rt' Sl) (hhm : HashManySpec rt' Sh) (hmc : MemcpySpec rt' Sm)
    (hfix : ∀ p b, rt'.Fixes p b → rt.Fixes p b)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSh : hashManyStack Sh + Absorb.fsz ≤ S)
    (hSm : Sm + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (Absorb.PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun s ↦ (AtStop s ∧ done (g 27).toNat = true) ∨
      ((∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
        (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) ∧
        SameOutside s0.data.dmem s.data.dmem fun q ↦ scratchRet m0 S q ∨ Xn m0 st np up ups q)) s0 := by
  refine (framed_run (Absorb.cXs_stepR (liftO_framed (W := scratchRet m0 S) fun _ h ↦ h) hpa h hS hA)).bindR
    fun s1 ⟨hs, e1⟩ ↦ ?_
  rcases hs with hs | ⟨g1, hA1⟩
  · exact .done _ (.inl hs)
  obtain ⟨-, -, -, hsh, hbk, -⟩ := hA1.p
  refine (framed_run (Absorb.cS_to_intoR_any
    (liftO_framed (W := blockWr S m0 st np first xs) fun _ h ↦ .inl h)
    (blockCalls_framed hleaf hhm hmc) hpa hfix h hC hS hSl hSh hSm hSc hA1)).bindR fun s2 ⟨hs, e2⟩ ↦ ?_
  obtain ⟨hpc, hrsp, hrdi, -, fp1, hP, hK⟩ := hs
  obtain ⟨d2, pc2⟩ := s2
  change pc2 = _ at hpc
  subst hpc
  refine (hcomp _ np up ups fp1 _ _ _ d2 hP).monoR fun s3 hs ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hs
  · refine .inr ⟨hK s3 h1 h2 h3, fun q hq ↦ ?_⟩
    have hn1 : ¬ scratchRet m0 S q := fun h' ↦ hq (.inl h')
    have hn2 : ¬ blockWr S m0 st np first xs q := fun h' ↦ (blockWr_seg h hsh hbk h').elim hn1 fun hb ↦
      hq (.inr ⟨(np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)), by simp [builderRegions], hb⟩)
    refine (h3.2.2.1 q fun h' ↦ ?_).trans ((e2 q hn2).trans (e1 q hn1))
    rcases h' with h' | h'
    · exact hn1 (Finish.callee_stack (Absorb.apre_rt h) hSc hrsp (Absorb.scratchRet_of_scratch h')).1
    · refine hq (.inr (Absorb.builderWrites_xn h ?_ ?_ (by rw [← hrdi]; exact h')))
      · rw [Builder.complete_numLeaves, Absorb.hashedSt_numLeaves]
      · rw [Builder.complete_cut, Absorb.hashedSt_cut]

/-- **The frame at `cC` holds the call's return address.** -/
theorem cC_retWord {S : Nat} {σ₀ : RtState} {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {m1 : MachineData} {s : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : AtF ka m1 Absorb.fsz σ₀ S X Absorb.cC P g s rel) :
    word s.data.dmem (rspOf m1) = word m1.dmem (rspOf m1) := by
  have hb0 : (Absorb.cC.envAt ka g s.data).regions[0]? = some (g 17, Absorb.fsz + 8) := rfl
  have hu := usize_known hA.m hA.m hb0 (off := Absorb.fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
  rw [hA.fixed.base] at hu
  refine Eq.trans ?_ hA.fixed.ret
  rw [ProverAsm.Bus.X64.word_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

end

/-- **The counters' outer box is the same** in two memories that hold builders of one size with the same buffers: its
words are the boxes' addresses and lengths. -/
theorem upBox_same {d d' : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)} {lanes : Nat} {st st' : Builder}
    {fp fp' : Option (BitVec 64 × Nat)} (hB : BuilderAt d p lanes st np up ups fp)
    (hB' : BuilderAt d' p lanes st' np up ups fp') (hN : st'.numLeaves = st.numLeaves) {q : BitVec 64}
    (hq : InRange up (16 * ups.length) q) : d'.get? q = d.get? q := by
  obtain ⟨j, hj, hin⟩ := inRange_slice (by decide) hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcs, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcs', -⟩ := hB'
  obtain ⟨c0, c8, -⟩ := hcs j hj
  obtain ⟨c0', c8', -⟩ := hcs' j hj
  have hu : ProverAsm.Contract.Commit.Merkle.unitCount st' j = ProverAsm.Contract.Commit.Merkle.unitCount st j := by
    unfold ProverAsm.Contract.Commit.Merkle.unitCount Builder.width
    rw [hN]
  rw [hu] at c8'
  have ht : (q - (up + BitVec.ofNat 64 (16 * j))).toNat < 16 := hin
  have e := eq_add_of_inRange hin
  generalize (q - (up + BitVec.ofNat 64 (16 * j))).toNat = t at ht e
  subst e
  rcases Nat.lt_or_ge t 8 with h8 | h8
  · exact (Absorb.usizeAt_byte c0' h8).trans (Absorb.usizeAt_byte c0 h8).symm
  · have e2 : up + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 t =
        off up (16 * j + 8) + BitVec.ofNat 64 (t - 8) := by
      unfold off
      rw [add_ofNat_add, add_ofNat_add]
      congr 2
      omega
    rw [e2]
    exact (Absorb.usizeAt_byte c8' (by omega)).trans (Absorb.usizeAt_byte c8 (by omega)).symm

/-! ## The model's part -/

/-- The block's steps after its claim: `130` finish it, and more change nothing. -/
theorem absorb_claimed_rest {cx : Ctx} (hπ : cx.π = keccakF1600) {b : Builder} {first : Nat} {xs : List K}
    {pc : AbsorbPc} (e3 : runAbsorb cx.π 3 pc b = runAbsorb keccakF1600 2 (.node 64 b.cut (first >>> b.cut)
      ((ProverAsm.Contract.Commit.Merkle.rowsOf b.leaves.rowBytes xs).length >>> b.cut)) (Absorb.hashedSt b first xs))
    {n : Nat} (hn : 127 ≤ n) : runAbsorb cx.π (3 + n) pc b = (Absorb.absorbSt b first xs, .done) := by
  rw [runAbsorb_add 3 n pc b, e3, hπ]
  refine (runAbsorb_add (π := keccakF1600) 2 n _ _).symm.trans ?_
  refine (runAbsorb_node keccakF1600 64 _ _ _ _ (2 + n) (by omega)).trans ?_
  exact congrArg (fun b' ↦ (b', AbsorbPc.done)) (Absorb.absorb_hashed b first xs).symm

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {a : BitVec 64}

/-- **A block's steps are the flags' allocation, the claim, and `130` steps more.** -/
theorem pSegs_all_run (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first0 : Nat) (c : Claim) (i : Nat)
    (s : DataMem × (Claim → MLoc)) :
    runSteps ((pSegs cx p base uptr N cut Arena fa first0 c i).flatten.map (liftStep c)) s =
      runSteps (List.replicate 130 (liftStep c (cstep cx p base uptr N cut Arena fa c (first0 + i))))
        (runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD 1 []).map (liftStep c))
          (runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD 0 []).map (liftStep c)) s)) := by
  rw [pFlat, pSegs_zero_run, pSegs_one_run]
  unfold pBsteps mBsteps
  rw [List.map_cons, List.map_replicate, show (131 : Nat) = 130 + 1 from rfl, List.replicate_succ]
  rfl

/-- **`n` steps of the claimed block** (`samePRep_arrive` is this for three). The premises are the same: `M2` represents
the model's state after the claim's step, `Me` is the memory at the call's entry, and `M3` represents the builder of `x`
after `n` steps of the claimed block. It is as `M2` on the other bytes of the job and its heap. -/
theorem samePRep_rest (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt) (n : Nat)
    {s1 : DataMem × (Claim → MLoc)} {d1 : DataMem} {y : MerkleConf}
    (hRy : RepP cx p base uptr N cut d1 Arena Free first0 s1 y) (hy : AtStart (y.2 t)) {M2 : DataMem}
    (h2 : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M2 (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s1))
    {d0 Me : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hRx : RepP cx p base uptr N cut d0 Arena Free 0 (Me, ls) x) (hx : AtStart (x.2 t))
    (hrx : RepMem base uptr N cut d0 Me x.1)
    (hMe : ∀ q, InBuilder base uptr N cut q → M2.get? q = Me.get? q) {M3 : DataMem}
    (hr3 : RepMem base uptr N cut d0 M3 (runAbsorb cx.π n (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1)
    (hk3 : ∀ q, JobByte (merkleJ p base units uptr N cut tabs) (merkleHeap p) M2 q → ¬ InBuilder base uptr N cut q →
      M3.get? q = M2.get? q) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M3 (runSteps (List.replicate n (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t)))
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s1)) := by
  have hF := free_of_inv h2.1.1
  obtain ⟨-, hs, -⟩ := claimed_step hL hF hfa hc hRy hy
  have h3 := samePRep_heldRun hL hfa hw0 hw hc hcw n h2 hs
  -- the claim step at the entry's configuration
  obtain ⟨E, hE, hEs, hEf⟩ : ∃ E : DataMem × (Claim → MLoc), Rep cx p base uptr N cut d0 Arena Free 0 E
        (x.1, upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) ∧
      E.2 (blockClaim t) t = some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) ∧
      ∀ c', c' ≠ blockClaim t → E.2 c' t = none :=
    ⟨_, claimed_step (c := blockClaim t) (first := 0) hL hF hfa
      (by rw [claimBlocks_blockClaim]; exact List.mem_singleton_self _) hRx hx⟩
  have hEr : RepMem base uptr N cut d0 E.1 x.1 := hE.1
  have hag : ∀ q, InBuilder base uptr N cut q → E.1.get? q = M2.get? q := fun q hq ↦
    (hEr.builder_eq hrx hq).trans (hMe q hq).symm
  -- the steps from there
  obtain ⟨ls2, x2, hR2, e2⟩ := rep_heldRun (c := blockClaim t) hL n (d := E.1) (ls := E.2) hE hEs hEf
  have h5 : RepMem base uptr N cut d0
      (heldRun cx base uptr N cut n (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) E.1).1
      (runAbsorb cx.π n (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 := by
    have e2 : x2.1 = (runAbsorb cx.π n (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 := e2
    rw [← e2]; exact hR2.1
  have hH : merkleHeap p M3 = merkleHeap p M2 := merkleHeap_hdr _ _ fun q ⟨i, hi, e⟩ ↦
    hk3 q (.inl (merkleJ_hdr ⟨i, hi, e⟩)) (by rw [e]; exact (hL.hdr i hi).1)
  refine samePRep_frame (fun i hi ↦ merkleJ_hdr ⟨i, hi, rfl⟩) h3 fun q hq ↦ ?_
  by_cases hb : InBuilder base uptr N cut q
  · exact (hr3.builder_eq h5 hb).trans
      ((heldRun_agree (X := InBuilder base uptr N cut) (fun _ h ↦ h) n _ hag).2 q hb)
  · have hq2 : JobByte (merkleJ p base units uptr N cut tabs) (merkleHeap p) M2 q := by
      unfold JobByte at hq ⊢; rwa [hH] at hq
    exact (hk3 q hq2 hb).trans (heldRun_get n _ _ hb).symm

end

/-! ## The call -/

section
variable [Host] {rt : Runtime} {S Ss Sc : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **`LoneInv` after a write of the call's stack and the job's bytes** that leaves the builder's header, to a memory
that represents a state of the model. -/
theorem lone_write (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {rt' : Runtime} {σ σ' : RtState}
    {m : MachineData} {d d' : DataMem} {s : DataMem × (Claim → MLoc)}
    (hI : LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m d)
    (hs : ∀ q, ¬ scratchRet m Ss q → ¬ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) d q → d'.get? q = d.get? q)
    (hhd : ∀ q, Hdr (frameAt m0 1344) q → d'.get? q = d.get? q)
    (hstk : ∀ q, scratchRet m Ss q → (d'.get? q).isSome) (hr : readPRep cx σ0 T sc 4 m0 pin w d' s) :
    LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m d' := by
  have hh : readHeap 4 m0 pin d' = readHeap 4 m0 pin d :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions 4 m0 pin).tail) (merkleHeap_hdr _ _ hhd)
  refine hI.next hs hh fun q hq ↦ hq.elim (hstk q) fun hq ↦ job_mapped (msg := msg) h hS hps hfa hr ?_
  unfold JobByte at hq ⊢
  rwa [hh]

/-- **From boundary `1` to the block's claim**, boundary `2`, by the program's own steps. No step is a call.
-/
theorem sinkAt1_call {kc ka ki : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hF : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {rt' : Runtime} {σ σ' : RtState} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (ht : callRow cx m0 msg pin w i / 2 ^ cx.sh.b < cx.G0)
    (h1 : SinkAt1 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m st s)
    (hI : LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st.data.dmem)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ' m st.data.dmem) (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 4 pin q) :
    Eventually (step1 Host.exe) (fun st' ↦
      (SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st' (segTo cx σ0 T sc 4 m0 pin a w c i 1 s) ∧
        LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st'.data.dmem)) st := by
  obtain ⟨h0, ho, hkept, hret, d0, x, hR, hst, hA, hrun⟩ := sinkAt1_run hpc hpa hpi h hS hRI hps hcx hfa hF h1 hsees
  have hs' : segTo cx σ0 T sc 4 m0 pin a w c i 1 s =
      claimStep cx σ0 T sc 4 m0 pin a c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s :=
    (pSegs_one_run cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i s).trans
        (congrArg (fun t ↦ claimStep cx σ0 T sc 4 m0 pin a c t s) (callRow_task h hps hcx w i)).symm
  rw [hs']
  refine (eventually_accFrame hrun).step1.bindR fun sx ⟨hs, hk⟩ ↦ ?_
  obtain ⟨hx, hrep⟩ := hs
  have h3 := claim_sinkAt2 hpa h hS hRI hps hcx hfa hF h0 hkept hret hsees hR hst hA hx hrep hk
  have hat : AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) sx.data.dmem) sx := by
    obtain ⟨k, op, sz, h2, h3, h4, b, hb, h5⟩ := hrep.2.2.2.1
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨k, op, sz, h2, h3, h4, _, sinkL_flag _ hrep.2.1 _ hrep.2.2.1, h5⟩
  have hh1 : ∀ q, Hdr (frameAt m0 1344) q → sx.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hk q (hdr_not_stack hsJ hq)
  have hrs := sinkAt1_rep c i m st s h1
  obtain ⟨y, hy, h4⟩ := atomicAt_word hat h3
  have hxh : ∀ q, InRange y.1 y.2 q → ¬ Hdr (frameAt m0 1344) q := fun q hq ↦
    sinkL_not_hdr h hS hps (fun _ hq ↦ ctrWords_in hq) hrs hh1 hy hq
  have hxj : ∀ q, InRange y.1 y.2 q → JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q := fun q hq ↦ by
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
      rw [merkleHeap_hdr st.data.dmem sx.data.dmem hh1] at hb
      refine .inr ⟨b, readHeap_sub _ _ hb, ?_⟩
      have e : q = b.1 + BitVec.ofNat 64 t := eq_of_sub_lt_one hq
      rw [e]
      exact ProverAsm.Runtime.inRange_add (List.mem_range.mp ht)
    · exact .inl (merkleJ_builder (ctrWords_in ⟨y, hy, hq⟩))
  refine NativeRustcX64.Eventually.bind (.one (h4)) fun s2 ⟨h5, h6⟩ ↦ .done _ (⟨h5, lone_write h hS hps hfa hI (fun q a1 a2 ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ h5.mapped h hS hps ht hq) h5.rep⟩)
  · exact (h6 q fun hq ↦ a2 (hxj q hq)).trans (hk q a1)
  · exact (h6 q fun hy' ↦ hxh q hy' hq).trans (hh1 q hq)

/-- **From the block's claim to the call's return**, by the program's own steps and the contracts of the
callees. At the return the registers and the return address are the entry's, the memory represents the model's state
after the block's other steps, and `LoneInv` holds. -/
theorem sinkAt2_call {rt' : Runtime} {ka Sl Sh Sm Sy : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hcomp : Complete.CompleteRuns rt Sy 4)
    (hleaf : LeafHashSpec rt Sl) (hhm : HashManySpec rt Sh) (hmc : MemcpySpec rt Sm)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hF : Absorb.fsz ≤ Ss) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSh : hashManyStack Sh + Absorb.fsz ≤ Ss)
    (hSm : Sm + Absorb.fsz ≤ Ss) (hSy : Sy + Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {σ σ' : RtState}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s)
    (hI : LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st.data.dmem)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ' m st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = false ∧
        word st'.data.dmem (rspOf m) = word m.dmem (rspOf m) ∧
        readPRep cx σ0 T sc 4 m0 pin w st'.data.dmem
          (runSteps (List.replicate 130 (claimStep cx σ0 T sc 4 m0 pin a c (winTask cx pin w + i))) s) ∧
        LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st'.data.dmem)) st := by
  have hL := layout_of_pin h hS hps
  have hups := ups_of_pin hps
  obtain ⟨d0, x, m1, g, hR, hst, hA, hX, hclr, hT, hp1⟩ := sinkAt2_absorbT h hS hRI hps hcx hfa hF h2 hsees
    (t := callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
    (D₁ := clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) rfl rfl
  obtain ⟨s₁, h0, hs⟩ := h2.claimed
  -- the call's facts in the memory with the flag cleared
  obtain ⟨σ₁, hpre⟩ := h0.callPre h hS hps hfa
  obtain ⟨-, -, -, -, -, hInv, -, -, -, -, -, hsJ, -⟩ := hpre
  have hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (builder0 4 m0).leaves (readTabs m0) (keepArena σ0 T sc 4 m0 pin)
      (keepFree T sc) (clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) := hInv
  have hfit : MerkleFits (frameAt m0 1344) cx.sh.b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i).length
      s₁.1 := h0.fits
  obtain ⟨hxs, -⟩ := id h0.pre
  obtain ⟨hC, e3⟩ := block_facts h hcx hR hst hxs hfit.2.1
  have hrx := repMem_of_repP hL hInv hR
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
  -- the flag's byte
  have htG : callRow cx m0 msg pin w i / 2 ^ cx.sh.b < cx.G0 := lt_of_atStartP hR hst
  have hgD := samePRep_flags hL h2.rep h2.once
  have hAD := hgD.1.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (by rw [hgD.2]; exact htG)
  have hsD := clearFlag_out (p := frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
  have hMe : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
      st.data.dmem.get? q =
        (clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)).get? q := fun q hq ↦
    (hsD q fun h' ↦ hL.arena _ hAD (by rw [← eq_of_sub_lt_one h']; exact hq)).symm
  have hHD : readHeap 4 m0 pin (clearFlag (frameAt m0 1344) st.data.dmem
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) = readHeap 4 m0 pin st.data.dmem := readHeap_flag hL hAD hsD
  obtain ⟨σ₂, hcall, -⟩ := id h0.call
  have hheap : ∀ q, HeapAt (merkleHeap (frameAt m0 1344)) st.data.dmem q → ¬ scratchRet m Ss q :=
    fun q ⟨b, hb, hin⟩ hsq ↦ by
      have hb' := readHeap_sub (lanes := 4) (pin := pin) _ _ hb
      rw [← hHD] at hb'
      exact sinkCallAt_off hcall hb' hin (Or.inl hsq)
  -- the entry `m1` of `absorb`
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail hT).trans rfl
  have hsr : ∀ q, scratchRet m1 Ss q → scratchRet m Ss q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [hrsp] at hq
  have hsr' : ∀ q, scratchRet m Ss q → scratchRet m1 Ss q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [hrsp]
  have hrt := Absorb.apre_rt hA
  have hSlt : Ss < 2 ^ 64 := Nat.lt_of_le_of_lt hrt.1.1 (rspOf m1).isLt
  have hrsplt : Absorb.fsz ≤ (rspOf m1).toNat := Nat.le_trans hF hrt.1.1
  refine (cXs_to_ret hpa hcomp hleaf hhm hmc (fun _ _ h ↦ h) hA hC hF hSl hSh hSm hSy hX).bindR fun s2 hs2 ↦ ?_
  rcases hs2 with hs2 | ⟨⟨g', hr⟩, hfr⟩
  · exact absurd (hclr.symm.trans hs2.2) (by decide)
  obtain ⟨hM, hbuf⟩ := ret_repMem hA hC hrx1 hups.2 hr
  obtain ⟨-, -, -, -, -, ⟨σ₃, fl, hσ, -, hol, -⟩, -, hB⟩ := hr.p
  -- a byte off the stack, the nodes and the counters is as at the claim
  have hf : ∀ q, ¬ scratchRet m Ss q →
      ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
      s2.data.dmem.get? q = st.data.dmem.get? q := fun q hq hnb ↦ by
    by_cases hXn : Xn m1 x.1 pin.np pin.up pin.ups q
    · have hdq : MerkleOwn (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
          (builder0 4 m0).cut (readTabs m0) q → m1.dmem.get? q = st.data.dmem.get? q := fun hown ↦ by
        rw [hT.1]
        exact hsD q fun h' ↦ (hInv.1 q hown).1 (by rw [eq_of_sub_lt_one h']; exact hAD)
      obtain ⟨r, hrm, hin⟩ := hXn
      simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil, List.mem_cons, List.mem_map,
        List.mem_range] at hrm
      rcases hrm with rfl | rfl | ⟨j, hj, rfl⟩
      · refine (hbuf q hin hnb).trans (hdq (.inr (.inr (.inl ?_))))
        unfold nodesLen
        rw [← hrx.numLeaves_eq, ← hrx.cut_eq]
        exact hin
      · refine (upBox_same (Absorb.apre_b hA) (hB fl hol) (hM.numLeaves_eq.trans hrx.numLeaves_eq.symm) hin).trans
          (hdq (.inr (.inl ?_)))
        obtain ⟨j, hj, hin'⟩ := inRange_slice (by decide) hin
        exact ⟨j, by rw [hups.1] at hj; omega, hin'⟩
      · obtain ⟨u, hu, hin'⟩ := inRange_slice (by decide) hin
        refine (hnb (.inr ⟨j, u, ⟨by rw [hups.1] at hj; omega, ?_⟩, hin'⟩)).elim
        have hu' : u < (x.1.numLeaves >>> j + unitNodes - 1) / unitNodes := hu
        rwa [hrx.numLeaves_eq] at hu'
    · exact hfr q fun h' ↦ h'.elim (fun h' ↦ hq (hsr q h')) hXn
  have hrep3 : readPRep cx σ0 T sc 4 m0 pin w s2.data.dmem
      (runSteps (List.replicate 130 (claimStep cx σ0 T sc 4 m0 pin a c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)))
        s) := by
    rw [hs]
    refine samePRep_rest hL hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hc hcw 130 hRy hy hrep2 hR hst hrx hMe ?_
      fun q hj hnb ↦ hf q (fun hq ↦ Or.elim hj (hsJ q hq) fun hh ↦ hheap q hh hq) hnb
    have e : runAbsorb cx.π 130 (.claimed (callRow cx m0 msg pin w i / 2 ^ cx.sh.b * 2 ^ cx.sh.b)
        (cx.rows (callRow cx m0 msg pin w i / 2 ^ cx.sh.b))) x.1 =
          (Absorb.absorbSt x.1 (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i), .done) :=
      absorb_claimed_rest hcx.hπ e3 (n := 127) (Nat.le_refl _)
    rw [e]
    exact hM
  -- what was data memory still is
  have hm1 : ∀ q, (st.data.dmem.get? q).isSome → (m1.dmem.get? q).isSome := fun q hm ↦ by
    rw [hT.1]
    show ((clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)).get? q).isSome
    rw [clearFlag_get]
    split
    · rfl
    · exact hm
  have hstk2 : ∀ q, scratchRet m Ss q → (s2.data.dmem.get? q).isSome := fun q hq ↦
    hr.kept.getRt (hrt.2.2.2.1 q (hsr' q hq)) (ProverAsm.Runtime.mapped_of_scratchRet hrt.1 (hsr' q hq))
  -- the return
  refine (absorbEnd_exitR (tr := step1 Host.exe) (Rd := fun _ ↦ True) (Wr := fun _ ↦ True)
    (fun _ _ h' ↦ Kraken.Effects.AllAcc.step1 h') hpa (dF := s2.data.dmem) ⟨g', hr⟩ (fun _ _ ↦ rfl)
    (hσ.2.2.1.1 "memcpy" (by decide)).1
    (fun i hi ↦ hr.kept.getRt ((Absorb.aRs_off hA (r := (reg m1 .rdi, builderBytes))
      (by simp [Absorb.aRs, builderRegions])).2 i hi) (Absorb.apre_pmap hA i hi))
    hrsplt (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ _ ↦ trivial) fun _ _ ↦ trivial).monoR fun s3 hs3 ↦ ?_
  obtain ⟨e1, e2, e4, e5, e6, e7⟩ := hs3
  have wret : word s2.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    obtain ⟨c1, c2⟩ := cXs_ret hX
    rw [hrsp] at c1 c2
    have c3 := cC_retWord hr
    rw [hrsp] at c3
    exact c3.trans (c2.symm.trans (c1.symm.trans h2.ret))
  have hlow : ∀ q, InRange (rspOf m1 - BitVec.ofNat 64 Absorb.fsz) Absorb.fsz q → scratchRet m Ss q := fun q hq ↦
    hsr q (Absorb.scratchRet_of_scratch (scratch_low hF hSlt hq))
  have hword3 : word s3.data.dmem (rspOf m) = word s2.data.dmem (rspOf m) := by
    refine word_same fun j hj ↦ e7 _ ?_
    rw [← hrsp]
    exact below_apart (by show 16528 + j < 2 ^ 64; omega)
  have hrep4 := readPRep_reads w _ s3.data.dmem _ hrep3 fun q hq ↦ e7 q fun hl ↦ by
    have hH2 : merkleHeap (frameAt m0 1344) s2.data.dmem = merkleHeap (frameAt m0 1344) st.data.dmem :=
      merkleHeap_hdr _ _ fun q hq ↦ hf q (hdr_not_stack hsJ hq) (by
        obtain ⟨j, hj, e⟩ := hq
        rw [e]; exact (hL.hdr j hj).1)
    rcases hq with hq | hq
    · exact hsJ q (hlow q hl) hq
    · obtain ⟨b, hb, hin⟩ := hq
      rw [hH2] at hb
      exact hheap q ⟨b, hb, hin⟩ (hlow q hl)
  refine ⟨e1.trans (retOf_same (m := m) (m' := { m1 with dmem := s2.data.dmem }) hrsp wret),
    e2.trans (congrArg (· + 8#64) hrsp), fun r hr' ↦ (e4 r hr').trans (hT.2.2.2 r fun e ↦ ?_), e5,
    hword3.trans wret, by rw [← callRow_task h hps hcx w i]; exact hrep4, ?_⟩
  · subst e; exact absurd hr' (by decide)
  · refine lone_write h hS hps hfa hI (fun q a1 a2 ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ e6 q (hstk2 q hq)) hrep4
    · exact (e7 q fun hl ↦ a1 (hlow q hl)).trans (hf q a1 fun hb ↦ a2 (.inl (merkleJ_builder hb)))
    · refine (e7 q fun hl ↦ hdr_not_stack hsJ hq (hlow q hl)).trans (hf q (hdr_not_stack hsJ hq) ?_)
      obtain ⟨j, hj, e⟩ := hq
      rw [e]; exact (hL.hdr j hj).1

/-- **A call of the sink from the contracts of its callees**, at the runtime state `σ`. The premises are the placed code
of the closure, `absorb` and `OnceLock::initialize`, the facts of the start and the pin, the contracts of the callees,
and the stack each needs. The call stops only in `Full`, as the initializer's closure does (`hcl`). `rt'` is a
runtime with a stronger invariant than the start's, which holds at the entry (`hinv`) and then at the return. -/
theorem sink_call {Full : MachineState → Prop} {rt' : Runtime} (hwk : Room.Weaker rt' rt) {kc ka ki Sl Sh Sm Sy : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (honce : OnceCallSpec rt' (Sc + Once.closureFrame)) (hcomp : Complete.CompleteRuns rt Sy 4)
    (hleaf : LeafHashSpec rt Sl) (hhm : HashManySpec rt Sh) (hmc : MemcpySpec rt Sm)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss)
    (hSh : hashManyStack Sh + Absorb.fsz ≤ Ss) (hSm : Sm + Absorb.fsz ≤ Ss) (hSy : Sy + Absorb.fsz ≤ Ss)
    {σ : RtState} (hcl : ∀ n ≤ 2 ^ codeLogOf m0, n < 2 ^ 63 → 0 < n → Once.ClosureAt rt' Sc σ n Full)
    {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) σ k first xs m) (hinv : rt'.Inv σ m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        Sink.SinkCallPost rt' Ss σ (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
          ((readJobP cx σ0 T sc 4 m0 msg pin a).eff first xs m.dmem) m st.data) ∨ (AtStop st ∧ Full st))
      ⟨m, (keepSink m0).entry⟩ := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hfr,
    hHS⟩ := hpre
  have hFs : Absorb.fsz ≤ Ss := by omega
  have hL := layout_of_pin h hS hps
  have hC := readHeap_composes (msg := msg) h hS hps hfa
  obtain ⟨hxs, d0, x, hR, hxst, hout⟩ := id hP
  -- the size of the call's block is the plan's
  have hlen : xs.length = 2 ^ cx.sh.b * rwOf m0 := by rw [hxs, hcx.hb]; simp [keepBlk, blockRows]
  have hrw := (log_rw_pos h).2
  obtain rfl : k = cx.sh.b := by
    have h1 : 8 * xs.length = 2 ^ k * mbRows (frameAt m0 1344) m.dmem := hF.1
    rw [inv_rows hInv, show (builder0 4 m0).leaves.rowBytes = 8 * rwOf m0 from rfl, hlen] at h1
    have h2 : 2 ^ k * (8 * rwOf m0) = 2 ^ cx.sh.b * (8 * rwOf m0) := by
      rw [← h1, Nat.mul_left_comm]
    exact Nat.pow_right_injective (Nat.le_refl 2) (Nat.eq_of_mul_eq_mul_right (by omega) h2)
  have ht : first / 2 ^ cx.sh.b < cx.G0 := lt_of_atStartP hR hxst
  -- the call is that of block `i` of the window `w`
  obtain ⟨w, i, hi, hfirst, hwin⟩ := callRow_exists h hps hcx (first := first) hF.2.1
  have hT : 1 ≤ T := by
    obtain ⟨-, -, -, -, hpool, -⟩ := h
    obtain ⟨_, _, -, -, -, -, hT⟩ := hpool.1.1
    exact hT
  have hxs' : xs = callRows cx m0 msg pin w i := by
    rw [hxs, hfirst]
    exact congrArg (fun k ↦ blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) k
      (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0)))
      (callRow cx m0 msg pin w i)) hcx.hb.symm
  have htask : first / 2 ^ cx.sh.b = winTask cx pin w + i := by rw [hfirst]; exact callRow_task h hps hcx w i
  have hstart : AtStart (x.2 (winTask cx pin w + i)) := by rw [← htask]; exact hxst
  -- the model's state that the call's memory represents
  have hrep : readPRep cx σ0 T sc 4 m0 pin w m.dmem (m.dmem, windowLs (winTask cx pin w) x.2) := by
    have hr := samePRep_window (Nat.two_pow_pos (cx.sh.h - cx.sh.b - pin.b)) (t := first / 2 ^ cx.sh.b) hInv hR hout
    rw [← hwin] at hr
    exact hr
  have hl0 : windowLs (winTask cx pin w) x.2 (blockClaim i) = l0 (blockClaim i) := windowLs_start hstart
  have hcall : SinkCallAt rt Ss (keepSink m0) (readJ m0 4 pin) (readHeap 4 m0 pin) σ first xs m :=
    ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩
  -- the job's effect is the model's
  have hj : (readJobP cx σ0 T sc 4 m0 msg pin a).eff = merkleEff cx (frameAt m0 1344) pin.np
      (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) a := merkleJob_eff
  have heff : (runSteps ((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) (blockClaim i) i).flatten.map
        (liftStep (blockClaim i))) (m.dmem, windowLs (winTask cx pin w) x.2)).1 =
      (readJobP cx σ0 T sc 4 m0 msg pin a).eff first xs m.dmem := by
    rw [hj]
    exact lone_eff hL hfa xs (s := (m.dmem, windowLs (winTask cx pin w) x.2)) hl0 htask
  rw [pSegs_all_run] at heff
  have hrows : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → ¬ σ.own q ∧ (m.dmem.get? q).isSome := fun q hq ↦ by
    rw [eq_add_of_inRange hq]
    refine ⟨hrown _ hq, ?_⟩
    refine mapped_of_bytes hks.2 _ ?_
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]
    exact hq
  have hI0 : LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ m m.dmem :=
    .start ⟨hrt.1, hinv, hrt.2.2⟩ hJo (fun q hq ↦ hC.mapped _ q hInv hq) hHl
  have h0 : SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w (blockClaim i) i m ⟨m, (keepSink m0).entry⟩
      (m.dmem, windowLs (winTask cx pin w) x.2) := by
    rw [hfirst, hxs'] at hcall hP hF
    rw [hfirst] at hD
    refine sinkAt0_start (blockClaim i) i σ m _ ⟨Nat.lt_succ_self i, hi, hT⟩ (Nat.le_refl i) (Nat.lt_succ_self i) hcall
      hfr hrep (fun t _ ↦ ?_) hInv hP hD hF
    exact congrFun hl0 t
  rw [hfirst] at ht
  rw [hxs'] at hrows
  -- the run
  refine (sinkAt0_lone hwk hpc hpa hpi honce h hS hRI hps hcx hfa hSs hcl h0 hI0 ((hI0.weak hwk).sees hfr hrows)).bindR
    fun s1 hs ↦ ?_
  rcases hs with ⟨h1, σ', hI1⟩ | hs
  swap
  · exact .done _ (.inr hs)
  refine (sinkAt1_call hpc hpa hpi h hS hRI hps hcx hfa hFs ht h1 hI1 ((hI1.weak hwk).sees hfr hrows) hsJ).bindR
    fun s2 ⟨h2, hI2⟩ ↦ ?_
  refine (sinkAt2_call hpa hcomp hleaf hhm hmc h hS hRI hps hcx hfa hFs hSl hSh hSm hSy h2 hI2
    ((hI2.weak hwk).sees hfr hrows)).monoR fun s3 ⟨e1, e2, e3, e4, e5, hrep3, hI3⟩ ↦ ?_
  exact .inl ⟨e1, e2, lonePost h hS hps hfa hI3 hrt.1 hrt.2.2.2.1 hsJ hHS hfr hrep3 heff e3 e4 e5⟩

/-- **The sink's contract from the contracts of its callees** (`sink_call`), with `calloc`'s contract, which does not
say when it fails: the stop names the call. -/
theorem sinkSpec_call {kc ka ki kf Sl Sh Sm Sy : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc) (hcomp : Complete.CompleteRuns rt Sy 4)
    (hleaf : LeafHashSpec rt Sl) (hhm : HashManySpec rt Sh) (hmc : MemcpySpec rt Sm)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss)
    (hSh : hashManyStack Sh + Absorb.fsz ≤ Ss) (hSm : Sm + Absorb.fsz ≤ Ss) (hSy : Sy + Absorb.fsz ≤ Ss) :
    Sink.SinkSpecTo (ClaimNull (Once.boxCalls kf)) rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) :=
  fun _ _ _ _ _ hpre ↦
    (sink_call Room.Weaker.rfl hpc hpa hpi honce hcomp hleaf hhm hmc h hS hRI hps hcx hfa hSs hSl hSh hSm hSy
      (fun _ _ hn h0 ↦ Once.closure_at_spec hpf hcal hn h0) hpre hpre.1.2.1).mono fun _ h ↦ h.imp_right And.right

end

end

#guard_axioms cXs_to_ret
#guard_axioms samePRep_rest
#guard_axioms sinkAt1_call
#guard_axioms sinkAt2_call
#guard_axioms sink_call
#guard_axioms sinkSpec_call

end ProverAsm.Commit.X64.Keep
