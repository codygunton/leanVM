module

public import ProverAsm.Commit.X64.Keep.RunAlloc
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The opener publishes the flags

From the closure right after `calloc`, the opener writes the box of the `OnceLock` and returns. The end of `Once::call`
sets the word COMPLETE. The model's step is the allocation of the flags (`RunStep.publishes` of `pstep`), at this end.

- `RunJob.publish`: the job's part of a boundary after the end. The model's flags are allocated, the call is closed, and
  the job's heap has the block.
- `run_seg4`: the segment from `RunAt4`. Its end has only `RunPast`: every call is past the initializer there.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 (b3Offset)

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {first0 wt : Nat}
  {s : DataMem × (Claim → MLoc)}

/-- **A block that is ready stays ready through the allocation of the flags**, by any claim and for any task `t`. -/
theorem mqP_pstep_ready (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h) (hw0 : 0 < wt)
    (hw : wt ∣ first0) (c : Claim) (t : Nat) (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s)
    {i fr : Nat} (hi : i < wt) (hfr : fr / 2 ^ cx.sh.b = first0 + i) {blk : Nat → List K} {xs : List K}
    (hP : MerklePreP cx p base uptr N cut Arena Free wt blk fr xs s.1) :
    MerklePreP cx p base uptr N cut Arena Free wt blk fr xs (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s).1 ∧
      ¬ MerkleDone p (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s).1 fr ∧
      ∀ n, MerkleFits p cx.sh.b fr n s.1 →
        MerkleFits p cx.sh.b fr n (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s).1 := by
  have hQ' := mqP_pstep hL hfa c t hQ
  obtain ⟨hI, d0, x, hR, -, -⟩ := id hQ
  obtain ⟨hxs, d1, y, hRy, hy, -⟩ := hP
  have hst : AtStart (x.2 (fr / 2 ^ cx.sh.b)) :=
    (atStart_detP (d := s.1) (ls' := s.2) hL hRy hR (lt_of_atStartP hRy hy)).mp hy
  have hR' : RepP cx p base uptr N cut d0 Arena Free first0 (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s) x := by
    rcases hR with hR | hR
    · rcases rep_pstep hfa c t hR with h | h
      · exact .inr h.2.2.2
      · rw [h.2]; exact .inl hR
    · rw [pub_pstep hL _ c t hR]; exact .inr hR
  exact mqP_ready hL hN hw0 hw hI hQ' hi hfr hxs hR' hst

end

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i : Nat} {m : MachineData} {M M' : DataMem} {γ : Ghost} {s : DataMem × (Claim → RLoc)}

/-- **The model's step at the end of the opener's call**: the call is closed and the flags of the job are allocated,
for the block of row `i` in window `w`. -/
noncomputable def pubStep (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (pin : JPins) (a : BitVec 64) (w i : Nat) : DataMem × RLoc → DataMem × RLoc :=
  RunStep.fn (frameAt m0 1344)
    (.publishes (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w + i)))

omit [Host] in
/-- A byte of `Once::call`'s word, by its offset in the box of the `OnceLock`. -/
theorem lockWord_at {q : BitVec 64} (hq : InRange (lockWord m0) 4 q) :
    ∃ k < 4, q = lockAt m0 + BitVec.ofNat 64 (16 + k) :=
  ⟨(q - lockWord m0).toNat, hq, (ProverAsm.Runtime.eq_add_of_inRange hq).trans
    ((congrArg (· + BitVec.ofNat 64 (q - lockWord m0).toNat) (lockAt_word m0).symm).trans (add_ofNat_add _ _ _))⟩

omit [Host] in
/-- `Once::call`'s word is in the 20 bytes from the flags' pointer. -/
theorem lockWord_box {q : BitVec 64} (hq : InRange (lockWord m0) 4 q) : InRange (lockAt m0) 20 q := by
  obtain ⟨k, hk, rfl⟩ := lockWord_at hq
  exact ProverAsm.Runtime.inRange_add (by omega)

omit [Host] in
/-- The box's second word, from the header's base. -/
theorem box_len8 (p : BitVec 64) :
    p + BitVec.ofNat 64 288 + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 296 := by
  rw [add_ofNat_add]

omit [Host] in
/-- Byte `j` of the box's second word, from the header's base. -/
theorem box_len (p : BitVec 64) (j : Nat) :
    p + BitVec.ofNat 64 288 + BitVec.ofNat 64 (8 + j) = p + BitVec.ofNat 64 296 + BitVec.ofNat 64 j := by
  rw [add_ofNat_add, add_ofNat_add, ← Nat.add_assoc]

omit [Host] in
/-- The word is not in the box's first 16 bytes. -/
theorem box_off_word {q : BitVec 64} (hq : InRange (lockAt m0) 16 q) : ¬InRange (lockWord m0) 4 q := fun h ↦ by
  obtain ⟨k, hk, rfl⟩ := lockWord_at h
  have h : (lockAt m0 + BitVec.ofNat 64 (16 + k) - lockAt m0).toNat < 16 := hq
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at h
  omega

/-- **The job's part of a boundary after the opener's publication.** The word is COMPLETE, the box names the block at
`f` of `cx.G0` clear bytes, and memory changed only in the box, the word and the call's stack. The model's flags are
then allocated and the call is closed. -/
theorem RunJob.publish (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) (hop : Opens s c)
    (hsM : SameOutside M M' fun q ↦ scratchRet m Ss q ∨ InRange (lockAt m0) 20 q) (hk : Kept M M') {f : BitVec 64}
    (hB : GotBlock Ss σ0 T sc lanes m0 msg pin cx w i m γ M f) (hw : WordAt M' (lockWord m0) 4 0)
    (hp : WordAt M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8 f.toNat)
    (hn : WordAt M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen) 8 cx.G0) :
    RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M' γ
        (liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s) ∧
      ¬Opens (liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s) c ∧
      OnceDone (frameAt m0 1344) (liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s).1 := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  obtain ⟨hrt, -, -, -, -, -, -, -, hJo, hHl, -, -, -, -, hrH, hHS⟩ := id hJ.call
  have hboxJ : ∀ q, InRange (lockAt m0) 20 q → readJ m0 lanes pin q := fun q hq ↦ lockBox_job (by decide) hq
  have hoffW : ∀ q, scratchRet m Ss q ∨ InRange (lockAt m0) 20 q → ¬γ.rt.own q := fun q hq ↦
    hq.elim (fun h ↦ (hJ.stack_off h).2) fun h ↦ (hJo q (hboxJ q h)).1
  -- the runtime's facts
  have hrt' : ProverAsm.Runtime.RtAt rt γ.rt M' :=
    ⟨rt.inv_frame _ _ _ hrt.2.1 fun q hq ↦ hsM q fun hw ↦ hoffW q hw hq,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.2.1 hk,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.2.2.1 hsM fun l hl j hj h ↦
        h.elim (hrt.2.2.2.2.2 l hl j hj) fun h ↦ (hJo _ (hboxJ _ h)).2 l hl j hj (by
          unfold InRange; rw [BitVec.sub_self]; decide)⟩
  -- the block is not in what changed
  have hz : ∀ j < cx.G0, M'.get? (f + BitVec.ofNat 64 j) = some 0 := fun j hj ↦
    (hsM _ fun h ↦ h.elim (hB.apart j hj).1 fun h ↦ (hB.apart j hj).2.2 (hboxJ _ h)).trans (hB.clear j hj)
  -- the block's task
  have htask := callRow_task hs.pre hps hs.ctx w i
  obtain ⟨M1, ⟨hQ, -⟩, -⟩ := hJ.rep.model
  have hlt : winTask cx pin w + i < cx.G0 := by
    obtain ⟨-, d1, y, hRy, hy, -⟩ := hJ.pre
    have h := lt_of_atStartP hRy hy
    rwa [htask] at h
  have hrep := hJ.rep.publish hs.pre hs.stack hps hs.place hop ⟨hrt', hJ.rep.1.2⟩ ⟨hB.wrap, hB.arena⟩ hw hp hn hz
    hB.held (fun q hq hn' ↦ hsM q fun h ↦ h.elim (fun h ↦ (hJ.stack_off h).1 hq) hn') hlt
  have hrep : RunRep rt cx σ0 T sc lanes m0 pin a w M' γ (liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s) := hrep
  have hC := hrep.closed (.inr hw)
  have hdone : OnceDone (frameAt m0 1344) (liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s).1 :=
    (samePRep_once (J := readJ m0 lanes pin) readJ_header hC.rep.1).mp hw.2
  -- the block's clauses
  have hdrop : dropRun (liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s) = liftStep c
      (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w + i))
      (dropRun s) := dropRun_publishes _
  have hmem : (liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s).1 = (liftStep c
      (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w + i))
      (dropRun s)).1 := (congrArg Prod.fst hdrop :)
  have hloc : ((liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s).2 c).1 = (s.2 c).1 := by
    have e1 := congrFun (congrArg Prod.snd hdrop) c
    have e2 := congrFun (pstep_snd (cx := cx) (p := frameAt m0 1344) (Arena := keepArena σ0 T sc lanes m0 pin)
      (fun _ ↦ a) c (winTask cx pin w + i) (dropRun s)) c
    exact e1.trans e2
  have hlo := hJ.lo
  have hhi := hJ.hi
  have hstop : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := hJ.claim.2.1
  obtain ⟨h1, h2, h3⟩ := mqP_pstep_ready (layout_of_pin hs.pre hs.stack hps) hs.place (by rw [hs.ctx.hh])
    (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) c (winTask cx pin w + i) hQ (i := i) (by omega) htask hJ.pre
  -- the heap has the block
  have hheap : ∀ b ∈ readHeap lanes m0 pin M', b = (f, cx.G0) ∨ b ∈ readHeap lanes m0 pin M := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨-, hbe⟩ := mem_merkleHeap_iff.mp hb
      refine .inl (hbe.trans (Prod.ext ?_ hn.2))
      show BitVec.ofNat 64 (wordOf M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8) = f
      rw [show wordOf M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8 = f.toNat from hp.2]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact .inr (List.mem_append_right _ hb)
  refine ⟨?_, hC.idle c, hdone⟩
  exact
    { claim := hJ.claim
      lo := hJ.lo
      hi := hJ.hi
      call := sinkCallAt_change (m := { m with dmem := M }) (M' := M') hJ.call
        (fun q hq ↦ hk q (mapped_of_scratchRet (m := { m with dmem := M }) hrt.1 hq))
        (fun q hq ↦ hsM q fun h ↦ h.elim (hJ.rows_off hq).1 fun h ↦ (hJ.rows_off hq).2.1 (hboxJ q h)) hrt'
        (fun b hb ↦ (hheap b hb).elim (fun e ↦ by rw [e]; exact hB.held.1) (hHl b))
        (fun q hq ↦ hq.elim (fun h ↦ (hJ.stack_off h).2) fun h ↦ h.elim (fun h ↦ (hJ.rows_off h).2.2) fun h ↦
          (hJo q h).1)
        fun b hb ↦ (hheap b hb).symm.imp_right fun e q hq h ↦ by
          subst e
          have hq : InRange f cx.G0 q := hq
          have hx := hB.apart _ hq
          rw [← ProverAsm.Runtime.eq_add_of_inRange hq] at hx
          exact h.elim hx.1 hx.2.1
      fresh := by
        rintro q (hq | hq | ⟨_, hi, -⟩)
        · exact hJ.fresh q (.inl hq)
        · refine hJ.fresh q (.inr (.inl ?_))
          cases he : M.get? q with
          | none => rfl
          | some _ => exact absurd (hk q (by rw [he]; rfl)) (not_isSome hq)
        · exact absurd hi (Nat.not_lt_zero _)
      rep := hrep
      bl := by rw [hloc]; exact hJ.bl
      pre := Eq.mpr (congrArg ((readJobP cx σ0 T sc lanes m0 msg pin a).Pre (callRow cx m0 msg pin w i)
        (callRows cx m0 msg pin w i)) hmem) h1
      notDone := fun h ↦ h2 (Eq.mp (congrArg (fun d ↦ (readJobP cx σ0 T sc lanes m0 msg pin a).Done d
        (callRow cx m0 msg pin w i)) hmem) h)
      fits := Eq.mpr (congrArg ((readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b (callRow cx m0 msg pin w i)
        (callRows cx m0 msg pin w i).length) hmem) (h3 _ hJ.fits) }

/-- **The segment from boundary `4`.** The opener writes the box, returns to `Once::call`, and the call ends. The
model's step is the publication (`pubStep`). For a call that is past the initializer the model takes no step.

- `hRd`, `hWr`: the footprint is the call's stack and the box of the `OnceLock` (16 bytes).
- `hsh`, `hquiet`: the word is shared, and while the call is open no other claim reads it plainly.
- `hnull`: the stops hold that of `calloc`'s call when it gave no block. The sink's segments make no other stop. -/
theorem run_seg4 {ka ki kk : Nat} {on : Option OnceRun} {st : MachineState}
    (h4 : RunAt4 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki kk w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hpk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kk)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    {tb : BitVec 64} {Rd Wr oR oW held Sh : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hRd : ∀ q, scratchRet m Ss q ∨ InRange (lockAt m0) 16 q → Rd q)
    (hWr : ∀ q, scratchRet m Ss q ∨ InRange (lockAt m0) 16 q → Wr q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q) (hnull : ∀ st, ClaimNull (Once.boxCalls kk) st → Stp st)
    (hquiet : on ≠ none → ∀ q, InRange (lockWord m0) 4 q → ¬oR q)
    (hG : ∀ on' s' z, (z = s ∧ on = none ∨ z = liftStep c (pubStep cx σ0 T sc lanes m0 pin a w i) s ∧ on ≠ none) →
      RunPast rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on' s' z →
      ClaimMove c.worker γ γ st.data.dmem s'.data.dmem (fun q ↦ scratchRet m Ss q ∨ InRange (lockAt m0) 20 q) →
      (on ≠ none → (reg st.data .rax, cx.G0) ∈ merkleHeap (frameAt m0 1344) s'.data.dmem) →
      G (fun _ ↦ False) on' s') :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr)
      (fun st₁ ↦ Stp st₁ ∨ SegEnd Host.exe (rt.at γ.rt) tb on Rd Wr oR oW held Sh Stp st₁ G) st := by
  rcases h4 with hP | ⟨o, hon, hJ, hop, hoc, hbk, hbx, hdf, hup, hnul, hgb⟩
  · exact .done _ (.inr (.inl (hG on st s (.inl ⟨rfl, hP.shut⟩) hP
      claimMove_refl fun h ↦ absurd hP.shut h)))
  subst hon
  have hsome : (some o) ≠ none := Option.some_ne_none _
  obtain ⟨n1, n2, hmq⟩ := hJ.nums
  obtain ⟨g1, g2, g3, g4⟩ := hoc.nums n1 n2 hSc
  have hf : Absorb.fsz = 16528 := rfl
  have hi : OnceInit.initStack Sc = Sc + 192 := rfl
  obtain ⟨So, mo, m1⟩ := o
  obtain ⟨hsize, hword, mi, σ₂, hpre, hI, ha, hret, -, hcl, hF, hslot⟩ := hoc
  have hsize : So = Sc + Once.closureFrame := hsize
  subst hsize
  have hword : reg mo .rdi = lockWord m0 := hword
  have hret : retOf mo = Host.addrOf (ki + b3Offset) := hret
  have g1 : (rspOf mo).toNat = (rspOf m).toNat - Absorb.fsz - 48 := g1
  have g2 : (rspOf m1).toNat ≤ (rspOf m).toNat - Absorb.fsz - 48 := g2
  have g3 : (rspOf m).toNat - Absorb.fsz - 160 ≤ (rspOf m1).toNat := g3
  have hup : ∀ q, scratchRet m Ss q → (rspOf m1).toNat ≤ q.toNat →
      (q.toNat < (rspOf mo).toNat + 24 ∨ (rspOf m).toNat - Absorb.fsz ≤ q.toNat) →
      st.data.dmem.get? q = m1.dmem.get? q := hup
  rw [hI.rdi] at hcl
  have e1 : (rspOf mi).toNat = (rspOf m).toNat - Absorb.fsz := by rw [hI.rsp]; exact sub_toNat_of_le (by omega)
  have eF : (stackBelow m1 32).toNat = (rspOf m1).toNat - 32 := sub_toNat_of_le (x := rspOf m1) (by omega)
  have hback : ∀ q, Once.backSet (lockAt m0) m1 q → scratchRet m Ss q ∨ InRange (lockAt m0) 16 q := fun q hq ↦
    hq.imp_left fun h ↦ by
      have h := (NativeRustcX64.Sym.inRange_iff (by rw [eF]; omega)).mp h
      rw [eF] at h
      exact g4 q (by omega) (by omega)
  have hinS : ∀ q, scratchRet mi (OnceInit.initStack Sc) q → scratchRet m Ss q :=
    fun q hq ↦ (callee_in n1 n2 hSc hI.rsp hq).1
  have hbox20 : ∀ q, InRange (lockAt m0) 16 q → InRange (lockAt m0) 20 q := fun q hq ↦ Nat.lt_trans hq (by decide)
  have hboxJ : ∀ q, InRange (lockAt m0) 20 q → readJ m0 lanes pin q := fun q hq ↦ lockBox_job (by decide) hq
  refine (Once.closure_toRet hpk hcl hbk (fun q hq ↦ hRd q (hback q hq)) (fun q hq ↦
    hWr q (hback q hq)) hnul).monoR fun z hz ↦ ?_
  rcases hz with hz | hz
  swap
  · exact .inl (hnull _ hz)
  have hB := hgb hz.block
  -- the word stays RUNNING up to the closure's return
  have hwr : WordKept (lockWord m0) st.data.dmem z.data.dmem := fun q hq ↦ hz.same q fun h ↦ box_off_word h hq
  have hrun : OnceRunning z.data.dmem (reg mo .rdi) := by
    rw [hword]
    rcases hJ.rep.2 with hC | ⟨c', M0, hO⟩
    · exact absurd hop (hC.idle c)
    · exact hO.run.kept hwr
  have hfr : ∀ q, InRange (rspOf m1) ((rspOf mo - rspOf m1).toNat + 8) q →
      (rspOf m1).toNat ≤ q.toNat ∧ q.toNat < (rspOf mo).toNat + 8 := fun q hq ↦ by
    have e : (rspOf mo - rspOf m1).toNat = (rspOf mo).toNat - (rspOf m1).toNat := by
      rw [BitVec.toNat_sub]
      omega
    have h := (NativeRustcX64.Sym.inRange_iff (by rw [e]; omega)).mp hq
    rw [e] at h
    omega
  have hend := OnceInit.once_end_box (Rd := Rd) (Wr := Wr) hpre ha hret (m1' := m1) (fun _ ↦ rfl) rfl hdf hz
    (fun q hq ↦ hup q (g4 q (by have := hfr q hq; omega) (by have := hfr q hq; omega)) (hfr q hq).1
      (.inl (Nat.lt_of_lt_of_le (hfr q hq).2 (Nat.add_le_add_left (by decide) _))))
    (fun q hq h ↦ (hJ.stack_off (g4 q (by have := hfr q hq; omega) (by have := hfr q hq; omega))).1
      (hboxJ q (hbox20 q h)))
    hrun (fun q hq ↦ hRd q (.inl (hinS q hq))) fun q hq ↦ hWr q (.inl (hinS q (ret_of_scratch hq)))
  have hsh' : ∀ q, InRange (reg mo .rdi) 4 q → Sh q ∧ ¬oW q := by rw [hword]; exact hsh
  have hq' : ∀ q, InRange (reg mo .rdi) 4 q → ¬oR q := by rw [hword]; exact hquiet hsome
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, hsh', hq', by rw [hword]; exact (lockWord_aligned hs.pre _ (List.mem_singleton_self _)).2, ?_⟩)))))))
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hend
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, fun s' q1 q2 q3 q4 q5 q6 q7 q8 ↦ ?_⟩
  have hP := p9 s' q1 q2 q3 q4 q5 q6 q7 q8
  have hW : off (reg mi .rdi) 16 = lockWord m0 := by rw [hI.rdi]; exact lockAt_word m0
  have hw0 : WordAt s'.data.dmem (lockWord m0) 4 0 := by rw [← hW]; exact hP.word
  have hoffz : ∀ q, ¬InRange (lockWord m0) 4 q → ¬scratch mi (OnceInit.initStack Sc) q →
      s'.data.dmem.get? q = z.data.dmem.get? q := fun q h1 h2 ↦
    hP.same q fun h ↦ h.elim (fun h ↦ h1 (by rwa [hW] at h)) h2
  have hsM : SameOutside st.data.dmem s'.data.dmem fun q ↦ scratchRet m Ss q ∨ InRange (lockAt m0) 20 q :=
    fun q hq ↦ (hoffz q (fun h ↦ hq (.inr (lockWord_box h))) fun h ↦ hq (.inl (hinS q (ret_of_scratch h)))).trans
      (hz.same q fun h ↦ hq (.inr (hbox20 q h)))
  have hkM : Kept st.data.dmem s'.data.dmem := fun q h ↦ hP.kept q (hz.kept q h)
  -- the box after the call
  have hbox : ∀ j < 16, s'.data.dmem.get? (lockAt m0 + BitVec.ofNat 64 j) =
      z.data.dmem.get? (lockAt m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hin : InRange (lockAt m0) 16 (lockAt m0 + BitVec.ofNat 64 j) := ProverAsm.Runtime.inRange_add hj
    exact hoffz _ (box_off_word hin) fun h ↦ (hJ.stack_off (hinS _ (ret_of_scratch h))).1 (hboxJ _ (hbox20 _ hin))
  have hptr : WordAt s'.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8 (reg st.data .rax).toNat :=
    WordAt.of_agree (ProverAsm.Bus.X64.wordAt_of_usizeAt hz.ptr) fun j hj ↦ hbox j (by omega)
  have hG0 : (reg st.data .rbx).toNat = cx.G0 := by
    obtain ⟨-, -, -, -, -, hu, -⟩ := hcl
    rw [hbx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hu.1
  have hlen : WordAt s'.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen) 8 cx.G0 := by
    have h := ProverAsm.Bus.X64.wordAt_of_usizeAt hz.len
    have e8 : off (lockAt m0) 8 = frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen :=
      box_len8 (frameAt m0 1344)
    rw [hG0, e8] at h
    refine h.of_agree fun j hj ↦ ?_
    have h8 := hbox (8 + j) (by omega)
    have ej : lockAt m0 + BitVec.ofNat 64 (8 + j) =
        frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen + BitVec.ofNat 64 j := box_len (frameAt m0 1344) j
    rwa [ej] at h8
  obtain ⟨hJ5, hid, hdone⟩ := hJ.publish hs hop hsM hkM hB hw0 hptr hlen
  -- `absorb`'s frame is as at the closure's entry
  have hhi : ∀ j < Absorb.fsz + 8, s'.data.dmem.get? (frameBase m + BitVec.ofNat 64 j) =
      m1.dmem.get? (frameBase m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hq : scratchRet m Ss (frameBase m + BitVec.ofNat 64 j) := scratchRet_frame hs.frame hj
    have hn : (frameBase m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - Absorb.fsz + j := by
      rw [← hI.rsp, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine (hoffz _ (fun h ↦ (hJ.stack_off hq).1 (lockWord_job h)) fun h ↦ ?_).trans
      ((hz.same _ fun h ↦ (hJ.stack_off hq).1 (hboxJ _ (hbox20 _ h))).trans
        (hup _ hq (by omega) (.inr (by rw [hn]; exact Nat.le_add_right _ _))))
    have h := (OnceInit.s0_iff hpre _).1 h
    omega
  refine hG none s' _ (.inr ⟨rfl, hsome⟩) ?_ (claimMove_same hsM (fun q hq _ ↦ hq.elim (hmq q) fun h ↦
    hJ.mapped hs (hboxJ q h)) (Kept.toRel hkM)) fun _ ↦ mem_merkleHeap_iff.mpr ⟨hw0.2, Prod.ext ?_ hlen.2.symm⟩
  rotate_left
  · show reg st.data .rax = BitVec.ofNat 64 (wordOf s'.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8)
    rw [hptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact
    { job := hJ5
      idle := hid
      shut := rfl
      once := hdone
      past :=
        { df := hP.df
          frame := (hF.of_regs hP.saved).of_frame fun j _ hj ↦ hhi j hj
          place := .inr ⟨hP.pc, hP.rsp.trans (by rw [stackBelow, hI.rsp]), hslot.of_mem fun q hq ↦ by
            rw [ProverAsm.Runtime.eq_add_of_inRange hq]
            exact hhi _ (Nat.lt_of_lt_of_le hq (by decide))⟩ } }

end

end

#guard_axioms mqP_pstep_ready
#guard_axioms RunJob.publish
#guard_axioms run_seg4

end ProverAsm.Commit.X64.Keep
