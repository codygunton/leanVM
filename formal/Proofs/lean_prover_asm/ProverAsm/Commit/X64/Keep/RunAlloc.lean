module

public import ProverAsm.Commit.X64.Keep.RunOnce
public import ProverAsm.Commit.X64.Absorb.ClosureSplit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The opener allocates the flags

At the closure's entry the call of `Once::call` is open. The closure's first segment ends in its call of `calloc`.

- `RunJob.mapped`, `RunJob.header`: the job's bytes and the builder's header are data memory, the word RUNNING or not.
- `closurePre_now`: the closure's precondition in the memory now, from the one when the call began (`OpenCall`), the
  stack as it was, and the job's facts now.
- `RunJob.alloc`: a call of the allocator keeps the job's part of a boundary, for the ghost state after it
  (`allocGhost`), and is a step of the ghost state.
- `GotBlock`: what is known of the block if `calloc` gave one: `cx.G0` clear bytes, off this call and the job, in the
  job's arena, live, and in no worker's own list.
- `RunAt4`: past the initializer, or the closure right after `calloc`. `run_seg3`: the segment from `RunAt3`. The model
  takes no step.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **The ghost state after a call of the allocator** that took the runtime to `σ'`: no worker's list changes, and a
byte of a live block is not gone. -/
def allocGhost (γ : Ghost) (σ' : RtState) : Ghost :=
  ⟨σ', γ.tok, fun q ↦ γ.gone q ∧ ¬InWords σ'.live q⟩

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i : Nat} {m : MachineData} {M M' : DataMem} {γ γ' : Ghost} {s s' : DataMem × (Claim → RLoc)}

/-! ## The job's bytes -/

/-- The job's bytes are data memory where memory represents the model's state. -/
theorem prep_mapped (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) {s : DataMem × (Claim → MLoc)}
    (hM : readPRep cx σ0 T sc lanes m0 pin w M s) {q : BitVec 64} (hq : readJ m0 lanes pin q) : (M.get? q).isSome := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hC : (readJobP cx σ0 T sc lanes m0 msg pin a).Composes (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) :=
    merkleP_composes (layout_of_pin hs.pre hs.stack hps)
      (fun q hq => ((inv_of_pin hs.pre hs.stack hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1) hs.place _ _
  obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := hM
  have hH : merkleHeap (frameAt m0 1344) d = merkleHeap (frameAt m0 1344) M :=
    merkleHeap_hdr _ _ fun q hq ↦ (ha q (.inl (readJ_hdr hq))).symm
  have hA : AgreeJH (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) d M := fun q hq ↦ by
    refine (ha q ?_).symm
    rcases hq with hq | ⟨b, hb, hin⟩
    · exact .inl hq
    · exact .inr ⟨b, by rw [← hH]; exact hb, hin⟩
  exact hC.mapped _ _ (hC.inv _ _ hA (hC.invSame _ _ (hC.symm d s.1 hd) hi)) hq

/-- **The job's bytes are data memory**, the word RUNNING or not. -/
theorem RunJob.mapped (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) {q : BitVec 64} (hq : readJ m0 lanes pin q) :
    (M.get? q).isSome := by
  rcases hJ.rep.2 with hC | ⟨c', M0, hO⟩
  · exact prep_mapped hs hC.rep.1 hq
  · by_cases hin : InRange (lockWord m0) 4 q
    · obtain ⟨u, -, hu, hwu⟩ := hO.run.word
      rw [hwu.byte4 hu hin]
      rfl
    · rw [hO.same q hq hin]
      exact prep_mapped hs hO.rep.1 hq

/-- **The builder's header is data memory.** -/
theorem RunJob.header (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) : Mapped M (frameAt m0 1344) 328 :=
  fun j hj ↦ hJ.mapped hs (readJ_header j hj)

omit [Host] in
/-- A byte of the `OnceLock`'s box is one of the builder's header. -/
theorem lockBox_hdr {n : Nat} (hn : n ≤ 24) {q : BitVec 64} (hq : InRange (lockAt m0) n q) :
    Hdr (frameAt m0 1344) q := by
  have h : (q - lockAt m0).toNat < n := hq
  exact ⟨288 + (q - lockAt m0).toNat, by unfold mbBytes; omega, (ProverAsm.Runtime.eq_add_of_inRange hq).trans
    (show lockAt m0 + BitVec.ofNat 64 (q - lockAt m0).toNat =
      frameAt m0 1344 + BitVec.ofNat 64 (288 + (q - lockAt m0).toNat) from add_ofNat_add _ _ _)⟩

/-- A byte of the `OnceLock`'s box is the job's. -/
theorem lockBox_job {n : Nat} (hn : n ≤ 24) {q : BitVec 64} (hq : InRange (lockAt m0) n q) : readJ m0 lanes pin q :=
  readJ_hdr (lockBox_hdr hn hq)

/-! ## The closure's precondition now -/

/-- The numbers of an open call: RSP at the closure's entry is at least 48 and at most 160 below `absorb`'s frame, and
the closure's words are in the call's stack. -/
theorem OpenCall.nums {ka ki first : Nat} {xs : List K} {o : OnceRun}
    (h : OpenCall rt Ss Sc m0 pin cx ka ki first xs m o) (h1 : Ss ≤ (rspOf m).toNat)
    (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) :
    (rspOf o.m).toNat = (rspOf m).toNat - Absorb.fsz - 48 ∧ (rspOf o.m1).toNat ≤ (rspOf m).toNat - Absorb.fsz - 48 ∧
      (rspOf m).toNat - Absorb.fsz - 160 ≤ (rspOf o.m1).toNat ∧
      ∀ q, (rspOf m).toNat - Absorb.fsz - (Sc + 192) ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
        scratchRet m Ss q := by
  obtain ⟨-, -, mi, σ₂, hpre, hI, ha, -, ⟨⟨j, hj, hrj⟩, -⟩, -⟩ := h
  have hf : Absorb.fsz = 16528 := rfl
  have hi : OnceInit.initStack Sc = Sc + 192 := rfl
  have hj : j ≤ 112 := hj
  have e1 : (rspOf mi).toNat = (rspOf m).toNat - Absorb.fsz := by rw [hI.rsp]; exact sub_toNat_of_le (by omega)
  have e2 : (rspOf o.m).toNat = (rspOf m).toNat - Absorb.fsz - 48 := by
    rw [ha.rsp, OnceInit.base_toNat hpre, e1]
  have e3 : (rspOf o.m1).toNat = (rspOf o.m).toNat - j := by rw [hrj]; exact sub_toNat_of_le (by omega)
  refine ⟨e2, by omega, by omega, fun q hq hq' ↦ ?_⟩
  have e4 : (rspOf m - BitVec.ofNat 64 Ss).toNat = (rspOf m).toNat - Ss := sub_toNat_of_le h1
  exact (NativeRustcX64.Sym.inRange_iff (by rw [e4]; omega)).mpr (by rw [e4]; omega)

/-- **The closure's precondition in the memory now**: the stack is as at the closure's entry `o.m1`, and the job's facts
hold of the memory now (`RunJob`). -/
theorem closurePre_now {ka ki first : Nat} {xs : List K} {o : OnceRun}
    (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (h : OpenCall rt Ss Sc m0 pin cx ka ki first xs m o)
    (hstk : ∀ q, scratchRet m Ss q → M.get? q = o.m1.dmem.get? q) :
    ∃ b, (∀ q, InRange b 16 q → scratchRet m Ss q ∧ (rspOf o.m).toNat + 24 ≤ q.toNat ∧
        q.toNat < (rspOf m).toNat - Absorb.fsz) ∧
      Once.ClosurePre rt Sc γ.rt b (frameBase m + BitVec.ofNat 64 24) (lockAt m0) cx.G0
        { o.m1 with dmem := M } := by
  obtain ⟨n1, n2, hmq⟩ := hJ.nums
  obtain ⟨g1, g2, g3, g4⟩ := h.nums n1 n2 hSc
  obtain ⟨-, -, mi, σ₂, hpre, hI, ha, -, hcb, hcl, -, -⟩ := h
  have hf : Absorb.fsz = 16528 := rfl
  have hi : OnceInit.initStack Sc = Sc + 192 := rfl
  have hcf : Once.closureFrame = 32 := rfl
  have e1 : (rspOf mi).toNat = (rspOf m).toNat - Absorb.fsz := by rw [hI.rsp]; exact sub_toNat_of_le (by omega)
  have eB : (stackBelow mi 48).toNat = (rspOf mi).toNat - 48 := OnceInit.base_toNat hpre
  have eb : (off (stackBelow mi 48) 24).toNat = (rspOf mi).toNat - 24 := by
    show (stackBelow mi 48 + BitVec.ofNat 64 24).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, eB]
    omega
  have hrt := hJ.rep.1.1
  rw [hI.rdi, hI.rsi] at hcl
  obtain ⟨⟨hst, -, -, -, -, hgo⟩, hdf, u1, u2, u3, u4, hpos, -, hregs, hpw⟩ := hcl
  have hst3 : (rspOf o.m1 - BitVec.ofNat 64 (Sc + Once.closureFrame)).toNat =
      (rspOf o.m1).toNat - (Sc + Once.closureFrame) := sub_toNat_of_le hst.1
  -- the closure's stack and words are in the call's stack
  have kS : ∀ q, scratchRet o.m1 (Sc + Once.closureFrame) q → scratchRet m Ss q := fun q hq ↦ by
    have h := (NativeRustcX64.Sym.inRange_iff (by rw [hst3]; omega)).mp hq
    rw [hst3] at h
    exact g4 q (by omega) (by omega)
  have kb : ∀ q, InRange (off (stackBelow mi 48) 24) 16 q → scratchRet m Ss q ∧ (rspOf o.m).toNat + 24 ≤ q.toNat ∧
      q.toNat < (rspOf m).toNat - Absorb.fsz := fun q hq ↦ by
    have h := (NativeRustcX64.Sym.inRange_iff (by rw [eb]; omega)).mp hq
    rw [eb] at h
    exact ⟨g4 q (by omega) (by omega), by omega, by omega⟩
  have hrd : reg o.m1 .rdi = off (stackBelow mi 48) 16 := hcb.2.2.1.trans ha.rsi
  have ed : (reg o.m1 .rdi).toNat = (rspOf mi).toNat - 32 := by
    rw [hrd]
    show (stackBelow mi 48 + BitVec.ofNat 64 16).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, eB]
    omega
  have kd : ∀ q, InRange (reg o.m1 .rdi) 8 q → scratchRet m Ss q := fun q hq ↦ by
    have h := (NativeRustcX64.Sym.inRange_iff (by rw [ed]; omega)).mp hq
    rw [ed] at h
    exact g4 q (by omega) (by omega)
  have kn : ∀ q, InRange (frameBase m + BitVec.ofNat 64 24) 8 q → scratchRet m Ss q := fun q hq ↦ by
    rw [ProverAsm.Runtime.eq_add_of_inRange hq, add_ofNat_add]
    have h : (q - (frameBase m + BitVec.ofNat 64 24)).toNat < 8 := hq
    exact scratchRet_frame hs.frame (by omega)
  have hown := fun q (hq : scratchRet m Ss q) ↦ (hJ.stack_off hq).2
  have hsame : ∀ (x : BitVec 64) (n : Nat), (∀ q, InRange x n q → scratchRet m Ss q) → 8 ≤ n → ∀ j < 8,
      M.get? (x + BitVec.ofNat 64 j) = o.m1.dmem.get? (x + BitVec.ofNat 64 j) := fun x n hx hn j hj ↦
    hstk _ (hx _ (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hj hn)))
  refine ⟨off (stackBelow mi 48) 24, kb, ⟨⟨hst.1, hst.2.1, fun j hj ↦ hmq _ (kS _ (ProverAsm.Runtime.inRange_add hj))⟩,
    hrt.1, hrt.2.1, fun q hq ↦ hown q (kS q hq), hrt.2.2, hgo⟩, hdf,
    ProverAsm.Bus.X64.UsizeAt.of_eq u1 (hsame _ 8 kd (Nat.le_refl _)),
    ProverAsm.Bus.X64.UsizeAt.of_eq u2 (hsame _ 16 (fun q hq ↦ (kb q hq).1) (by decide)),
    ProverAsm.Bus.X64.UsizeAt.of_eq u3 fun j hj ↦ ?_,
    ProverAsm.Bus.X64.UsizeAt.of_eq u4 (hsame _ 8 kn (Nat.le_refl _)), hpos, fun j hj ↦ ?_, fun r hr ↦ ?_, hpw⟩
  · have e : off (off (stackBelow mi 48) 24) 8 + BitVec.ofNat 64 j =
        off (stackBelow mi 48) 24 + BitVec.ofNat 64 (8 + j) := add_ofNat_add _ _ _
    rw [e]
    exact hstk _ (kb _ (ProverAsm.Runtime.inRange_add (by omega))).1
  · exact hJ.mapped hs (lockBox_job (n := 16) (by decide) (ProverAsm.Runtime.inRange_add hj))
  · obtain ⟨r1, -, r3⟩ := hregs r hr
    refine ⟨r1, fun j hj ↦ ?_, r3⟩
    have hin : InRange r.1 r.2 (off r.1 j) := ProverAsm.Runtime.inRange_add hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hown _ (kd _ hin)
    · exact hown _ (kb _ hin).1
    · exact hown _ (kn _ hin)
    · obtain ⟨-, -, -, -, -, -, -, -, hJo, -⟩ := id hJ.call
      exact (hJo _ (lockBox_job (n := 16) (by decide) hin)).1

/-! ## The allocation -/

/-- **A call of the allocator keeps the job's part of a boundary.** It ran from `d` to `d'` with `Sc` bytes of the
call's stack, and took the runtime to `σ'`. The live blocks are the same, or there is one more, handed out. -/
theorem RunJob.alloc {d d' : MachineData} {σ' : RtState}
    (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m d.dmem γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hpost : RtPost rt Sc γ.rt σ' (fun _ ↦ False) d d') (hstk : ∀ q, scratch d Sc q → scratchRet m Ss q)
    (hlive : σ'.live = γ.rt.live ∨ ∃ b : BitVec 64 × Nat, σ'.live = b :: γ.rt.live ∧
      ∀ q, InRange b.1 b.2 q → γ.rt.own q ∨ (d.dmem.get? q).isNone) (wk : Nat) :
    RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m d'.dmem (allocGhost γ σ') s ∧
      GhostStep wk γ (allocGhost γ σ') d.dmem d'.dmem := by
  obtain ⟨hsv, hinv, hla, hso, hown', hgs, hth⟩ := hpost
  obtain ⟨hrt, -, -, -, hks, -, -, -, hJo, hHl, -, -, -, -, -, hHS⟩ := id hJ.call
  have hsub : ∀ b ∈ γ.rt.live, b ∈ σ'.live := fun b hb ↦ by
    rcases hlive with e | ⟨b', e, -⟩
    · rw [e]; exact hb
    · rw [e]; exact List.mem_cons_of_mem _ hb
  -- a mapped byte that is not the runtime's and off the call's stack is the same
  have hsame : ∀ q, (d.dmem.get? q).isSome → ¬γ.rt.own q → ¬scratchRet m Ss q → d'.dmem.get? q = d.dmem.get? q :=
    fun q h1 h2 h3 ↦ hso q fun h ↦ by
      rcases h with h | h | h | h
      · exact h2 h
      · exact h3 (hstk q h)
      · exact h
      · exact not_isSome h h1
  have hkeep : ∀ q, ¬γ.rt.own q → (d.dmem.get? q).isSome → (d'.dmem.get? q).isSome :=
    fun q h1 h2 ↦ hsv.2 q (fun h ↦ h.elim h1 id) h2
  have hO' : ∀ q, σ'.own q → γ.rt.own q ∨ (d.dmem.get? q).isNone := fun q hq ↦
    (hown' q hq).imp_right fun h ↦ h.elim id False.elim
  have hrowm : ∀ q, InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q → (d.dmem.get? q).isSome :=
    fun q hq ↦ rows_mapped hks hq
  have hjob : ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) d.dmem q →
      d'.dmem.get? q = d.dmem.get? q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hin⟩
    · exact hsame q (hJ.mapped hs hq) (hJo q hq).1 fun h ↦ (hJ.stack_off h).1 hq
    · have hbl := hHl b (readHeap_sub _ _ hb)
      have hla0 := hrt.2.2.1
      have h1 := (hla0.2.2 b hbl).1 _ hin
      have h2 := hla0.1 b hbl _ hin
      rw [← ProverAsm.Runtime.eq_add_of_inRange hin] at h1 h2
      exact hsame q h1 h2 (hHS b (readHeap_sub _ _ hb) q hin)
  have hheap : readHeap lanes m0 pin d'.dmem = readHeap lanes m0 pin d.dmem := by
    show merkleHeap _ _ ++ _ = merkleHeap _ _ ++ _
    rw [merkleHeap_hdr d.dmem d'.dmem fun q hq ↦ hjob q (.inl (readJ_hdr hq))]
  obtain ⟨-, htl, htd, hgone⟩ := hJ.rep.1
  have hG : GhostOk rt T (allocGhost γ σ') d'.dmem :=
    ⟨⟨hinv, hla, hgs⟩, fun v hv b hb ↦ hsub b (htl v hv b hb), htd, fun q hq ↦ hq.2⟩
  have hrep := hJ.rep.silent (γ' := allocGhost γ σ') (M' := d'.dmem) hG (fun b hb ↦ ⟨hsub b hb.1, hb.2⟩) hjob
  have hcall : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ'
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) { m with dmem := d'.dmem } := by
    refine sinkCallAt_change (m := { m with dmem := d.dmem }) (M' := d'.dmem) hJ.call
      (fun q hq ↦ hkeep q (hJ.stack_off hq).2 (mapped_of_scratchRet (m := { m with dmem := d.dmem }) hrt.1 hq))
      (fun q hq ↦ hsame q (hrowm q hq) (hJ.rows_off hq).2.2 (hJ.rows_off hq).1) ⟨hinv, hla, hgs⟩
      (fun b hb ↦ hsub b (hHl b (by rw [hheap] at hb; exact hb))) (fun q hq ho ↦ ?_)
      fun b hb ↦ .inl (by rw [hheap] at hb; exact hb)
    rcases hq with hq | hq | hq
    · exact (hO' q ho).elim (hJ.stack_off hq).2 fun h ↦ not_isSome h
        (mapped_of_scratchRet (m := { m with dmem := d.dmem }) hrt.1 hq)
    · exact (hO' q ho).elim (hJ.rows_off hq).2.2 fun h ↦ not_isSome h (hrowm q hq)
    · exact (hO' q ho).elim (hJo q hq).1 fun h ↦ not_isSome h (hJ.mapped hs hq)
  have hfresh : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ' d'.dmem := by
    rintro q (hq | hq | ⟨_, hi, -⟩)
    · exact hJ.fresh q ((hO' q hq).imp_right .inl)
    · by_cases ho : γ.rt.own q
      · exact hJ.fresh q (.inl ho)
      · refine hJ.fresh q (.inr (.inl ?_))
        cases he : d.dmem.get? q with
        | none => rfl
        | some _ => exact absurd (hkeep q ho (by rw [he]; rfl)) (not_isSome hq)
    · exact absurd hi (Nat.not_lt_zero _)
  refine ⟨⟨hJ.claim, hJ.lo, hJ.hi, hcall, hfresh, hrep, hJ.bl, hJ.pre, hJ.notDone, hJ.fits⟩,
    fun q hq hm ↦ hkeep q (fun h ↦ hq (.inl h)) hm, fun _ _ ↦ rfl, fun b hb ↦ .inl (hsub b hb),
    fun q hq ↦ (hO' q hq).imp_right .inl, fun b hb hn q hq ↦ ?_, fun b hb ↦ .inl hb, fun q hq ↦ ?_, hth⟩
  · rcases hlive with e | ⟨b', e, hb'⟩
    · have hb : b ∈ σ'.live := hb
      rw [e] at hb
      exact absurd hb hn
    · have hb : b ∈ σ'.live := hb
      rw [e] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hb' q hq).imp_right .inl
      · exact absurd hb hn
  · by_cases hin : InWords σ'.live q
    · obtain ⟨b, hb, hbq⟩ := hin
      exact .inr ⟨b, hb, fun h ↦ hgone q hq ⟨b, h, hbq⟩, hbq⟩
    · exact .inl ⟨hq, hin⟩

/-- **The block that `calloc` gave the opener**, `p` its address: `cx.G0` clear bytes, off the call's stack and rows and
off the job's bytes, in the job's arena, live, and in no worker's own list. -/
structure GotBlock (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (w i : Nat) (m : MachineData) (γ : Ghost) (d : DataMem) (p : BitVec 64) :
    Prop where
  wrap : NoWrap p cx.G0
  arena : ∀ j < cx.G0, keepArena σ0 T sc lanes m0 pin (p + BitVec.ofNat 64 j)
  clear : ∀ j < cx.G0, d.get? (p + BitVec.ofNat 64 j) = some 0
  held : FlagsHeld T γ (p, cx.G0)
  apart : ∀ j < cx.G0, ¬scratchRet m Ss (p + BitVec.ofNat 64 j) ∧
    ¬InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) (p + BitVec.ofNat 64 j) ∧
    ¬readJ m0 lanes pin (p + BitVec.ofNat 64 j)

/-- **Boundary `4`**: the call is past the initializer, or it is the opener, in the closure right after `calloc`, which
gave a block (`GotBlock`) or, on a host that refuses, returned `0`. The call's stack from the closure's return address up, but for the closure's
own words, is as at the closure's entry. -/
def RunAt4 (rt : Runtime) (Ss Sc : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kk w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (γ : Ghost) (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop :=
  RunPast rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s ∨
    ∃ o, on = some o ∧ RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s ∧ Opens s c ∧
      OpenCall rt Ss Sc m0 pin cx ka ki (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m o ∧
      Once.AtBack kk (lockAt m0) o.m1 st ∧ reg st.data .rbx = BitVec.ofNat 64 cx.G0 ∧ st.data.df = false ∧
      (∀ q, scratchRet m Ss q → (rspOf o.m1).toNat ≤ q.toNat →
        (q.toNat < (rspOf o.m).toNat + 24 ∨ (rspOf m).toNat - Absorb.fsz ≤ q.toNat) →
        st.data.dmem.get? q = o.m1.dmem.get? q) ∧
      (reg st.data .rax = 0 → Host.refuses) ∧
      (reg st.data .rax ≠ 0 → GotBlock Ss σ0 T sc lanes m0 msg pin cx w i m γ st.data.dmem (reg st.data .rax))

/-- **The segment from boundary `3`.** The opener runs the closure to its call of `calloc`, which ends the segment. The
model takes no step. The ghost state after it is `allocGhost`: the block is live and in no worker's list.

The footprint is the call's stack and the box of the `OnceLock` (16 bytes), and `calloc`'s GOT slot is read. No byte of
the `Once` word is in it. -/
theorem run_seg3 {ka ki kk : Nat} {on : Option OnceRun} {st : MachineState}
    (h3 : RunAt3 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hpk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kk)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hb : rt.budget ≤ Sc)
    {tb : BitVec 64} {Rd Wr oR oW held Sh : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hRd : ∀ q, scratchRet m Ss q ∨ InRange (lockAt m0) 16 q ∨ InRange (gotAddr "calloc") 8 q → Rd q)
    (hWr : ∀ q, scratchRet m Ss q ∨ InRange (lockAt m0) 16 q → Wr q)
    (hG : ∀ γ' s', RunAt4 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki kk w c i m γ' on s' s →
      ClaimMove c.worker γ γ' st.data.dmem s'.data.dmem (scratchRet m Ss) → γ'.tok = γ.tok →
        (∀ q, γ'.gone q → γ.gone q) →
        (∀ x, FlagsHeld T γ' x → FlagsHeld T γ x ∨ x = (reg s'.data .rax, cx.G0)) → G (fun _ ↦ False) on s') :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr)
      (fun st₁ ↦ Stp st₁ ∨ SegEnd Host.exe (rt.at γ.rt) tb on Rd Wr oR oW held Sh Stp st₁ G) st := by
  rcases h3 with hP | ⟨o, hon, hJ, hop, hoc, hst, hstk⟩
  · exact .done _ (.inr (.inl (hG γ st (.inl hP) claimMove_refl rfl
      (fun _ h ↦ h) fun _ h ↦ .inl h)))
  subst hon
  obtain ⟨M, hst⟩ : ∃ M, st = ⟨{ o.m1 with dmem := M }, Kraken.label! claimOnceClosureLabel⟩ := ⟨_, hst⟩
  subst hst
  have hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s := hJ
  have hstk : ∀ q, scratchRet m Ss q → M.get? q = o.m1.dmem.get? q := hstk
  obtain ⟨n1, n2, hmq⟩ := hJ.nums
  obtain ⟨g1, g2, g3, g4⟩ := hoc.nums n1 n2 hSc
  obtain ⟨b, kb, hcl⟩ := closurePre_now hJ hs hSc hoc hstk
  have hf : Absorb.fsz = 16528 := rfl
  have hi : OnceInit.initStack Sc = Sc + 192 := rfl
  have hcf : Once.closureFrame = 32 := rfl
  have hst1 := hcl.1.1
  have hr1 : (rspOf ({ o.m1 with dmem := M } : MachineData)).toNat = (rspOf o.m1).toNat := rfl
  have eS : (rspOf o.m1 - BitVec.ofNat 64 (Sc + Once.closureFrame)).toNat =
      (rspOf o.m1).toNat - (Sc + Once.closureFrame) := sub_toNat_of_le hst1.1
  have kS : ∀ q, scratchRet o.m1 (Sc + Once.closureFrame) q → scratchRet m Ss q := fun q hq ↦ by
    have h := (NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega)).mp hq
    rw [eS] at h
    exact g4 q (by omega) (by omega)
  have kd : ∀ q, InRange (reg o.m1 .rdi) 8 q → scratchRet m Ss q := by
    obtain ⟨-, -, mi, σ₂, hpre, hI, ha, -, hcb, -⟩ := hoc
    intro q hq
    have e1 : (rspOf mi).toNat = (rspOf m).toNat - Absorb.fsz := by rw [hI.rsp]; exact sub_toNat_of_le (by omega)
    have ed : (reg o.m1 .rdi).toNat = (rspOf mi).toNat - 32 := by
      rw [show reg o.m1 .rdi = off (stackBelow mi 48) 16 from hcb.2.2.1.trans ha.rsi]
      show (stackBelow mi 48 + BitVec.ofNat 64 16).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, OnceInit.base_toNat hpre]
      omega
    have h := (NativeRustcX64.Sym.inRange_iff (by rw [ed]; omega)).mp hq
    rw [ed] at h
    exact g4 q (by omega) (by omega)
  have kn : ∀ q, InRange (frameBase m + BitVec.ofNat 64 24) 8 q → scratchRet m Ss q := fun q hq ↦ by
    rw [ProverAsm.Runtime.eq_add_of_inRange hq, add_ofNat_add]
    have h : (q - (frameBase m + BitVec.ofNat 64 24)).toNat < 8 := hq
    exact scratchRet_frame hs.frame (by omega)
  have hW1 : ∀ q, Once.closureWr Sc b (lockAt m0) { o.m1 with dmem := M } q →
      scratchRet m Ss q ∨ InRange (lockAt m0) 16 q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl (kS q hq)
    · exact .inl (kb q hq).1
    · exact .inr hq
  have hrun := Once.closure_toCalloc (rt := rt.at γ.rt) hpk hcl hb rfl tb (stop := Stp) (Rd := Rd) (Wr := Wr) (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact hRd q ((hW1 q hq).imp_right .inl)
      · exact hRd q (.inl (kd q hq))
      · exact hRd q (.inl (kn q hq))
      · exact hRd q (.inr (.inr hq))) fun q hq ↦ hWr q (hW1 q hq)
  have hrun : Eventually (RunStepIn Host.exe rt.loose Rd Wr) _ _ := hrun
  refine hrun.monoR fun z hz ↦ ?_
  rcases hz with ⟨hc, hcall⟩ | hz
  swap
  · -- neither panic: the captures are in the frame, and there are at most `2 ^ 57` flags
    have hG : cx.G0 ≤ 2 ^ 57 := by
      have h1 := G0_mul cx
      rw [hs.ctx.hh] at h1
      have h2 : cx.G0 ≤ cx.G0 * 2 ^ cx.sh.b := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      exact Nat.le_trans (h1 ▸ h2) (Nat.pow_le_pow_right (by decide) (plan_vals hs.pre).2.1)
    have eB : (frameBase m).toNat = (rspOf m).toNat - Absorb.fsz := sub_toNat_of_le (by omega)
    rcases hz with hz | hz
    · have h1 : (frameBase m + BitVec.ofNat 64 24).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, eB] at h1
      omega
    · omega
  refine .inr (.inr (.inr (.inr (.inr (.inl (hcall.mono fun s' ⟨hbk, hbx, hdf, hpost⟩ ↦ ?_))))))
  -- from the entry to `calloc`
  obtain ⟨hprez, hnz, -, hscz⟩ := hc.pre hcl
  have eF : (stackBelow ({ o.m1 with dmem := M } : MachineData) 32).toNat = (rspOf o.m1).toNat - 32 :=
    sub_toNat_of_le (x := rspOf o.m1) (by omega)
  have hsz : SameOutside M z.data.dmem fun q ↦ InRange (stackBelow ({ o.m1 with dmem := M } : MachineData) 32) 32 q ∨
      InRange b 8 q := hc.same
  have h32 : ∀ q, InRange (stackBelow ({ o.m1 with dmem := M } : MachineData) 32) 32 q →
      q.toNat < (rspOf o.m1).toNat ∧ scratchRet m Ss q := fun q hq ↦ by
    have h := (NativeRustcX64.Sym.inRange_iff (by rw [eF]; omega)).mp hq
    rw [eF] at h
    exact ⟨by omega, g4 q (by omega) (by omega)⟩
  have hb8 : ∀ q, InRange b 8 q → InRange b 16 q := fun q hq ↦ Nat.lt_trans hq (by decide)
  have hsz' : SameOutside M z.data.dmem (scratchRet m Ss) := fun q hq ↦
    hsz q fun h ↦ hq (h.elim (fun h ↦ (h32 q h).2) fun h ↦ (kb q (hb8 q h)).1)
  have hkz : Kept M z.data.dmem := hc.kept
  have hJz := hJ.stack hsz' (Kept.toRel hkz)
  -- the allocation
  obtain ⟨σ', ⟨hrp, hblk, hholez⟩, hzero⟩ := hpost
  have hrp : RtPost rt Sc γ.rt σ' (fun _ ↦ False) z.data s'.data := hrp
  rw [hnz] at hblk hzero
  have hsczS : ∀ q, scratch z.data Sc q → scratchRet m Ss q := fun q hq ↦ kS q (hscz q (ret_of_scratch hq))
  obtain ⟨hJ', hgst⟩ := hJz.alloc hs hrp hsczS (by
      rcases hblk with ⟨-, e, -⟩ | ⟨-, ⟨-, hnw, hby⟩, -, e⟩
      · exact .inl e
      · refine .inr ⟨_, e, fun q hq ↦ ?_⟩
        have h := (hby _ hq).1
        rw [← ProverAsm.Runtime.eq_add_of_inRange hq] at h
        exact h.imp_right fun h ↦ h.elim id False.elim) c.worker
  have hiso : ∀ q, (M.get? q).isSome = (z.data.dmem.get? q).isSome := fun q ↦ by
    by_cases hq : scratchRet m Ss q
    · rw [hmq q hq, hkz q (hmq q hq)]
    · rw [hsz' q hq]
  have hnone : ∀ q, (z.data.dmem.get? q).isNone → (M.get? q).isNone := fun q hq ↦ by
    rw [← Option.not_isSome, hiso q, Option.not_isSome]
    exact hq
  -- the call's stack from the closure's return address up
  have hup : ∀ q, scratchRet m Ss q → (rspOf o.m1).toNat ≤ q.toNat →
      (q.toNat < (rspOf o.m).toNat + 24 ∨ (rspOf m).toNat - Absorb.fsz ≤ q.toNat) →
      s'.data.dmem.get? q = o.m1.dmem.get? q := fun q hq h1 h2 ↦ by
    have hrz : (rspOf z.data).toNat = (rspOf o.m1).toNat - 32 := by rw [hc.rsp, eF]
    have e1 : s'.data.dmem.get? q = z.data.dmem.get? q := hrp.2.2.2.1 q fun h ↦ by
      rcases h with h | h | h | h
      · exact (hJ.stack_off hq).2 h
      · have h := (NativeRustcX64.Sym.inRange_iff (x := rspOf z.data - BitVec.ofNat 64 Sc) (n := Sc) (by
          rw [sub_toNat_of_le hprez.1.1]
          have := hprez.1.2.1
          omega)).mp h
        rw [sub_toNat_of_le hprez.1.1] at h
        have := hprez.1.1
        omega
      · exact h
      · exact not_isSome h (hkz q (hmq q hq))
    have e2 : z.data.dmem.get? q = M.get? q := hsz q fun h ↦ by
      rcases h with h | h
      · have := (h32 q h).1
        omega
      · have := (kb q (hb8 q h)).2
        omega
    rw [e1, e2, hstk q hq]
  refine hG (allocGhost γ σ') s' (.inr ⟨o, rfl, hJ', hop, hoc, ?_, hbx, hdf, hup, fun h0 ↦ cause_of_null hblk h0, fun hp ↦ ?_⟩)
    ⟨ghostStep_congr hgst hiso fun _ ↦ rfl, fun q hq ↦ ?_, fun p hp hn ↦ hholez p hp ?_⟩ rfl (fun _ h ↦ h.1)
    fun x hx ↦ ?_
  · -- the closure's frame, for its entry in the memory when the call began
    exact
      { pc := hbk.pc
        rsp := hbk.rsp
        r14 := hbk.r14
        regs := hbk.regs
        oldRbx := hbk.oldRbx
        oldR14 := hbk.oldR14
        ret := fun j hj ↦ (hbk.ret j hj).trans (hstk _ (kS _ (scratchRet_ret (ProverAsm.Runtime.inRange_add hj))))
        frame := hbk.frame
        slot := hbk.slot }
  · -- the block
    rcases hblk with ⟨h0, -⟩ | ⟨-, ⟨-, hnw, hby⟩, -, e⟩
    · exact absurd h0 hp
    have hold : ∀ j < cx.G0, γ.rt.own (reg s'.data .rax + BitVec.ofNat 64 j) ∨
        (z.data.dmem.get? (reg s'.data .rax + BitVec.ofNat 64 j)).isNone := fun j hj ↦
      (hby j hj).1.imp_right fun h ↦ h.elim id False.elim
    have hrowm : ∀ q, InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q → (z.data.dmem.get? q).isSome :=
      fun q hq ↦ rows_mapped hJz.call.2.2.2.2.1 hq
    refine ⟨hnw, fun j hj ↦ hJz.fresh _ ((hold j hj).imp_right .inl), fun j hj ↦ ?_, ⟨?_, fun v hv hb' ↦ ?_⟩,
      fun j hj ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · have h := (hzero hp).2 j (by rw [List.length_replicate]; exact hj)
      rwa [List.getElem_replicate] at h
    · show (reg s'.data .rax, cx.G0) ∈ σ'.live
      rw [e]
      exact List.mem_cons_self
    · -- a block of a worker's list was live, and this one was not
      have hl : (reg s'.data .rax, cx.G0) ∈ γ.rt.live := hJ.rep.1.2.1 v hv _ hb'
      have hpos : 0 < cx.G0 := Nat.two_pow_pos _
      have hla := hJz.call.1.2.2.1
      exact (hold 0 hpos).elim (hla.1 _ hl 0 hpos) fun h ↦ not_isSome h ((hla.2.2 _ hl).1 0 hpos)
    · exact (hold j hj).elim (hJ.stack_off h).2 fun h' ↦ not_isSome h' (hkz _ (hmq _ h))
    · exact (hold j hj).elim (hJ.rows_off h).2.2 fun h' ↦ not_isSome h' (hrowm _ h)
    · obtain ⟨-, -, -, -, -, -, -, -, hJo, -⟩ := id hJ.call
      exact (hold j hj).elim (hJo _ h).1 fun h' ↦ not_isSome h' (hJz.mapped hs h)
  · refine (hrp.2.2.2.1 q fun h ↦ hq ?_).trans (hsz' q fun h ↦ hq (.inl h))
    rcases h with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl (hsczS q h)
    · exact h.elim
    · exact .inr (.inr (hnone q h))
  · have hn : (M.get? p).isNone := hn
    rw [← Option.not_isSome, ← hiso p, Option.not_isSome]
    exact hn
  · -- the live blocks are those before, and the new one
    have hl : x ∈ σ'.live := hx.1
    have ht : ∀ v < T, x ∉ γ.tok v := hx.2
    rcases hblk with ⟨-, e, -⟩ | ⟨-, -, -, e⟩
    · rw [e] at hl
      exact .inl ⟨hl, ht⟩
    · rw [e] at hl
      exact (List.mem_cons.mp hl).symm.imp_left fun h ↦ ⟨h, ht⟩

/-! ## `stable` -/

/-- **The field `stable` at boundary `4`.** The bytes that the opener needs unchanged are its stack and the block
(`hblk`). The block stays held (`hheld`). -/
theorem RunAt4.stable {ka ki kk : Nat} {on : Option OnceRun} {st : MachineState}
    (h4 : RunAt4 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki kk w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    (h : OtherMove rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s M' γ' s')
    (hheld : ∀ b, FlagsHeld T γ b → FlagsHeld T γ' b)
    (hblk : on ≠ none → reg st.data .rax ≠ 0 → ∀ j < cx.G0, M'.get? (reg st.data .rax + BitVec.ofNat 64 j) =
      st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 j)) :
    RunAt4 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki kk w c i m γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  rcases h4 with h4 | ⟨o, hon, hJ, hop, hoc, hbk, hbx, hdf, hup, hnull, hgb⟩
  · exact .inl (h4.stable hs h)
  have hloc := otherSteps_loc h.step
  have hJ' := hJ.other hs h
  have hsame := fun q (hq : scratchRet m Ss q) ↦ h.same q (.inl hq)
  obtain ⟨n1, n2, -⟩ := hJ.nums
  obtain ⟨g1, g2, g3, g4⟩ := hoc.nums n1 n2 hSc
  have hf : Absorb.fsz = 16528 := rfl
  have hi : OnceInit.initStack Sc = Sc + 192 := rfl
  have eF : (stackBelow o.m1 32).toNat = (rspOf o.m1).toNat - 32 := sub_toNat_of_le (x := rspOf o.m1) (by omega)
  refine .inr ⟨o, hon, hJ', ?_, hoc, hbk.of_mem rfl (fun _ ↦ rfl) (fun q hq ↦ hsame q ?_) (fun j hj ↦ ?_), hbx, hdf,
    fun q hq h1 h2 ↦ (hsame q hq).trans (hup q hq h1 h2), hnull, fun hp ↦ ?_⟩
  · unfold Opens
    rw [hloc]
    exact hop
  · have h := (NativeRustcX64.Sym.inRange_iff (by rw [eF]; omega)).mp hq
    rw [eF] at h
    exact g4 q (by omega) (by omega)
  · exact hJ'.mapped hs (lockBox_job (n := 16) (by decide) (ProverAsm.Runtime.inRange_add hj))
  · have hB := hgb hp
    have hne : on ≠ none := by rw [hon]; exact Option.some_ne_none _
    exact ⟨hB.wrap, hB.arena, fun j hj ↦ (hblk hne hp j hj).trans (hB.clear j hj), hheld _ hB.held, hB.apart⟩

/-- **The machine's record of the open call is the model's** at boundary `4`. -/
theorem RunAt4.link {ka ki kk : Nat} {on : Option OnceRun} {st : MachineState}
    (h4 : RunAt4 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki kk w c i m γ on st s) : OnLink m0 s c on := by
  rcases h4 with h4 | ⟨o, hon, -, hop, hoc, -⟩
  · rw [h4.shut]
    exact .idle h4.idle
  · rw [hon]
    exact .opener hop hoc.word

end

end

#guard_axioms closurePre_now
#guard_axioms RunJob.alloc
#guard_axioms run_seg3
#guard_axioms RunAt4.stable
#guard_axioms RunAt4.link

end ProverAsm.Commit.X64.Keep
