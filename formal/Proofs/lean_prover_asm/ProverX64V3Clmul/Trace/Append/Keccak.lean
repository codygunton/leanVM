module

public import ProverX64V3Clmul.Trace.Append.Xor
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `KECCAK` table's resize, in `RowSet::append` (x86-64)

The `KECCAK` table's dispatch (`kecTab`, from `.LBB507_546`) resizes its chunks by the `XOR` table's
steps (`Xor.lean`) in other registers: `end`'s chunk count in RBX, the table's chunks in R15, the
chunks to add in R14; in the allocation loop (`.LBB507_549`, directive 26) RBX the chunks, R13 past
the chunk's capacity, RBP `malloc`, R12 the buffer; both the loop's end and the equal case on to
`.LBB507_553` (directive 47, `KTest`), which sets R13 to `2^63` and branches to the copy
(`.LBB507_553`'s `dst`, directive 51) or the job.

The copy's states are `KADone` and `KRZero`: as `ADone` and `RZero`, RBX the chunks, R12 the buffer,
R13 `2^63` (`kTls`, as the context's TLS word, which the copy only carries).

**`kresize_spec`**: from the entry (`RStart`), under `MallocSpec` and `do_reserve_and_handle`'s
contract, the machine reaches the copy with `end`'s chunks allocated (`KADone`), the job with none
(`KRZero`), or a stop.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The walks -/

/-- The resize's cuts: the setup, the loop, `.LBB507_553`, the copy, the drop (ruled out), the job. -/
def cutsK : List Nat := [18, 26, 47, 51, 76, 199]

/-- The allocation loop's head: the frame, RBP `malloc`. -/
def kmalS : SState := init [176] [(.rsp, .ptr 0 8), (.rbp, .label "malloc")]

/-- After `malloc`: region 1 the chunk's `Vec` (R13 `+ 16`), region 2 the chunks' length. -/
def kmalPostS (H : Nat) : SState := init [176, 24, 8] [(.rsp, .ptr 0 8), (.rbp, .label "malloc")] [] []
  [(.reg .r13, 1, 16), (.load 0 88 8, 2, -((H + 16 : Nat) : Int))]

set_option Elab.async false

sym_walk wKRsz := run kecTab.seg (jumpTable kecTab.seg) cutsK 0 (rszS kecTab.H)
sym_walk wKR72 := run kecTab.seg (jumpTable kecTab.seg) cutsK 18 (rsz72S kecTab.H)
sym_walk wKMal := run kecTab.seg (jumpTable kecTab.seg) cutsK 26 kmalS
sym_walk wKMalPost := run kecTab.seg (jumpTable kecTab.seg) cutsK 30 (kmalPostS kecTab.H)
sym_walk wKTest := run kecTab.seg (jumpTable kecTab.seg) cutsK 47 frS
sym_walk wKRsv := run kecTab.rsv (jumpTable kecTab.rsv) [] 0 frS
sym_walk wKRsvPost := run kecTab.rsv (jumpTable kecTab.rsv) [] 7 (rsvPostS kecTab.H)
sym_walk wKFail := run kecTab.fail (jumpTable kecTab.fail) [] 0 frS

/-! ## The states -/

/-- R13 at the copy, `2^63`, as the context's TLS word. -/
def kTls : BitVec 64 := BitVec.ofNat 64 9223372036854775808

section
variable [Host]

/-- After the reserve or with room (`.LBB507_548`): as `R72`, R15 the table's chunks, R14 the chunks
to add. -/
def KR72 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 18) ∧ X.c0 < chunksOf X.E ∧ ∃ σ hc,
    AState rt S m0 K X σ hc X.cp0 X.c0 X.c0 st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ reg st.data .rbx = X.sf ∧ reg st.data .r15 = BitVec.ofNat 64 X.c0 ∧
    reg st.data .r14 = BitVec.ofNat 64 (chunksOf X.E - X.c0)

/-- The allocation loop's head (`.LBB507_549`), `j` chunks: R13 past chunk `j`'s capacity, RBX `j`,
R14 the chunks to go, RBP `malloc`, R12 the buffer. -/
def KMLoop (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 26) ∧ X.c0 ≤ j ∧ j < chunksOf X.E ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp j X.c0 st.data.dmem ∧ reg st.data .rsp = X.F ∧ st.data.df = false ∧
    reg st.data .r13 = centry hc.ptr j + 16#64 ∧
    reg st.data .rbx = BitVec.ofNat 64 j ∧ reg st.data .r14 = BitVec.ofNat 64 (chunksOf X.E - j) ∧
    reg st.data .rbp = (Kraken.label! "malloc").toBitVec ∧ reg st.data .r12 = hc.ptr

/-- `.LBB507_553` (directive 47): `end`'s chunks, the header's length theirs; R12 the buffer, RBX the
chunks. -/
def KTest (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 47) ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ reg st.data .r12 = hc.ptr ∧ reg st.data .rbx = BitVec.ofNat 64 (chunksOf X.E)

/-- At the reserve's call (`.LBB507_622`): as `RRsv`, R15 the table's chunks, R14 the chunks to add. -/
def KRsv (X : RCtx) (st : MachineState) : Prop :=
  st.pc = Kraken.label! kecTab.lRsv ∧ X.c0 < chunksOf X.E ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ st.data.dmem = X.d0 ∧ reg st.data .rbx = X.sf ∧
    reg st.data .r15 = BitVec.ofNat 64 X.c0 ∧ reg st.data .r14 = BitVec.ofNat 64 (chunksOf X.E - X.c0) ∧
    reg st.data .rdi = X.hb

/-- The chunks allocated, at the copy (`.LBB507_553`'s `dst`, directive 51): as `ADone`, R12 the
buffer, RBX the chunks, R13 the TLS word. -/
def KADone (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + kecTab.iDst) ∧ 0 < chunksOf X.E ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ reg st.data .r12 = hc.ptr ∧
    reg st.data .rbx = BitVec.ofNat 64 (chunksOf X.E) ∧ reg st.data .r13 = X.tls

/-- No chunk, at the job (`.LBB507_577`): as `RZero`, RBX `0`, R13 the TLS word. -/
def KRZero (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + kecTab.iJob) ∧ chunksOf X.E = 0 ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp 0 0 st.data.dmem ∧ reg st.data .rsp = X.F ∧ st.data.df = false ∧
    reg st.data .rax = BitVec.ofNat 64 8 ∧ reg st.data .rbx = BitVec.ofNat 64 0 ∧ reg st.data .r13 = X.tls

/-- `raw_vec::handle_error`'s block (`.LBB507_694`) reaches the stop, RSP the frame's. -/
theorem kfail_stop {k : Nat} (hp : Placed kecTab.fail k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Kraken.label! kecTab.lFail) (hrsp : reg st.data .rsp = F)
    (hmap : Mapped st.data.dmem (F - 8#64) 176) (hnw : NoWrap (F - 8#64) 176) :
    Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 4)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label rfl)
  refine walk_then hp wKFail hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro st' ⟨-, -, hpc', -⟩
  exact .done _ ⟨_, by simp [stopEntries], hpc'⟩

/-! ## The allocation loop -/

/-- **A step of the allocation loop**: `malloc(cb)`, chunk `j`'s `Vec` written, to the next chunk
or, after the last, the length stored and on to `.LBB507_553`; or, the allocation failing, a stop. -/
theorem kmal_step {k k1 : Nat} (hp : Placed kecTab.seg k) (hp1 : Placed kecTab.fail k1) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X) {j : Nat} {st : MachineState}
    (h : KMLoop k rt S m0 K X j st) :
    Eventually (step1 Host.exe) (fun st' ↦ (if j + 1 = chunksOf X.E then KTest k rt S m0 K X st'
      else KMLoop k rt S m0 K X (j + 1) st') ∨ AtStop st') st := by
  obtain ⟨hpc, hj0, hjC, σ, hc, cp, hs, hrsp, hdf, hrbx, hr13, hr15, hr14, hrbp⟩ := h
  have hF := hy.frame
  set C := chunksOf X.E with hC
  have hcC := hs.capC
  have hcap := hs.cap63
  have hcne : hc.cap ≠ 0 := cap_ne (show j < hc.cap.toNat by omega)
  have hC64 : C < 2 ^ 64 := by have := hc.cap.isLt; omega
  -- The call of `malloc` through R14.
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 30)).toBitVec
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (hF.frame_low hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env kmalS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, hr14, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine walk_then hp wKMal hwf.toWFRo ⟨rfl, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1, hret1⟩
  have hpc1' : pc1 = Kraken.label! "malloc" := hpc1
  subst hpc1'
  have hrsp1 : rspOf d1 = X.F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  -- The push wrote the return slot only.
  have hd1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → d1.dmem.get? q = st.data.dmem.get? q :=
    push_only hF hm1 hwf rfl rfl rfl
  have hs1 := hs.of_low hy (hm1.kept hwf) hd1
  have hk1 : ∀ r ∈ [Reg64.r13, .r12, .r12, .rbx, .r14], reg d1 r = reg st.data r := fun r hr ↦
    hm1.regs r (.reg r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine Eventually.bind (hmal σ d1 ⟨hs1.rs.rtPre hy hrsp1,
    by rw [show reg d1 .rdi = BitVec.ofNat 64 2883584 from hm1.regs .rdi (.lit 2883584) rfl]; decide, hdf1⟩) fun st2 ⟨hpc2, hrsp2, ⟨σ', ha⟩, hdf2⟩ ↦ ?_
  have hsv : Saved d1 st2.data := ha.1.1
  obtain ⟨hs2, hnew⟩ := hs1.malloc hy hrsp1 ha
  have hrdi : (reg d1 .rdi).toNat = X.cb := by
    have e : reg d1 .rdi = BitVec.ofNat 64 2883584 := hm1.regs .rdi (.lit 2883584) rfl
    rw [e, hx.cbT]
    rfl
  rw [hrdi] at hnew
  have hrsp2' : reg st2.data .rsp = X.F := by
    show rspOf st2.data = X.F
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hk2 : ∀ r ∈ [Reg64.r13, .r12, .r12, .rbx, .r14], reg st2.data r = reg st.data r :=
    fun r hr ↦ (hsv.1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hk1 r hr)
  have hr14' : reg st2.data .rbp = (Kraken.label! "malloc").toBitVec :=
    (hsv.1 .rbp rfl).trans (hm1.regs .rbp (.label "malloc") rfl)
  have hpc2' : st2.pc = Host.addrOf (k + 30) := hpc2.trans hret1
  set p := reg st2.data .rax with hpdef
  -- After `malloc`: chunk `j`'s `Vec` and the chunks' length.
  obtain ⟨hbl, hbm, hbnw⟩ := buf_live hs2.live hcne
  have hEin : ∀ i < 24, InRegions (hc.block 24) (centry hc.ptr j + BitVec.ofNat 64 i) := fun i hi ↦
    centry_inBlock (by omega) hi hcap
  have hEl : ∀ i < 24, InLive σ' (centry hc.ptr j + BitVec.ofNat 64 i) := fun i hi ↦
    inLive_of_block hs2.live (hEin i hi)
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have hLh : ∀ i < 8, hdr X.hb (X.hb + 16#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [e80]; exact hHd (by omega)
  have hEnw : NoWrap (centry hc.ptr j) 24 := by
    have := centry_toNat (show j < hc.cap.toNat by omega) hbnw
    unfold NoWrap at hbnw ⊢
    omega
  have hLnw : NoWrap (X.hb + 16#64) 8 := by
    have h := hy.hdrNw
    unfold NoWrap at h ⊢
    rw [e80, toNat_add_ofNat _ _ (by omega)]
    omega
  let env2 : Env := Env.ofMachine st2.data
    [(X.F - 8#64, 176), (centry hc.ptr j, 24), (X.hb + 16#64, 8)]
  have hfm2 : Mapped st2.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs2.rs.lowOk _ (hF.frame_low hi)).1
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨hfm2, hF.noWrap⟩,
      ⟨fun i hi ↦ (hEl i hi).mapped hs2.rs.rt.2.1, hEnw⟩,
      ⟨fun i hi ↦ (hs2.rs.hdrOk _ (hLh i hi)).1, hLnw⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hF.apart (by simp) fun i hi hl ↦ (hs2.rs.lowOk _ hl).2.2 (hEl i hi)
      · exact hF.apart (by simp) fun i hi hl ↦ hy.hdrLow _ (hLh i hi) hl
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      refine apart_of_not_inRange (by simp) (by simp) fun i hi hin ↦ ?_
      refine (hs2.rs.hdrOk _ (hLh i hi)).2.2 ?_
      rw [addr_of_sub (centry hc.ptr j) (X.hb + 16#64 + BitVec.ofNat 64 i)]
      exact hEl _ hin
  have hb1 : env2.regions[1]? = some (centry hc.ptr j, 24) := rfl
  have hb2 : env2.regions[2]? = some (X.hb + 16#64, 8) := rfl
  have hm2 : Match env2 (kmalPostS kecTab.H) st2.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st2.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp2', fb_add8]
    · exact hr14'
    · show reg st2.data .r13 = centry hc.ptr j + BitVec.ofInt 64 16
      rw [hk2 .r13 (by simp), hrbx]
      rfl
    · show env2.load 0 88 8 = X.hb + 16#64 + BitVec.ofInt 64 (-((kecTab.H + 16 : Nat) : Int))
      rw [frame_load (o := 80) rfl rfl (hs2.word hF (by omega) hx.wsf), ofNat_toNat']
      exact (sf_of_hb hx.hbT 16).symm
  have hr13' : reg st2.data .rbx = BitVec.ofNat 64 j := (hk2 .rbx (by simp)).trans hr13
  have hr15' : reg st2.data .r14 = BitVec.ofNat 64 (C - j) := (hk2 .r14 (by simp)).trans hr15
  have hA : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 =
      decide (p = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = _
    rw [and_self_apply, eq_zero_apply]
  have hB : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0)).eval env2 =
      decide (j + 1 = C) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st2.data .r14) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hr15', sub_ofNat_apply (by omega) (by omega), eq_apply (by omega) (by decide)]
    simp only [decide_eq_decide]
    omega
  -- The state after the walk: chunk `j` written, the length `len'`.
  let cp' : Nat → BitVec 64 := fun c ↦ if c = j then p else cp c
  have post : ∀ {S' : SState} {d : MachineData} {len' : Nat}, Match env2 S' d →
      writesIn [1, 2] S' = true → (p ≠ 0) →
      (∀ i < 8, findWrite 1 (0 + i) S'.mem = some (.lit 16384, i)) →
      (∀ i < 8, findWrite 1 (8 + i) S'.mem = some (.reg .rax, i)) →
      (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (.lit 0, i)) →
      WordAt d.dmem (X.hb + 16#64) 8 len' →
      AState rt S m0 K X σ' hc cp' (j + 1) len' d.dmem := by
    intro S' d len' hm hwi hp0 hw0 hw8 hw16 hlen
    obtain ⟨hpl, hpn⟩ := hnew hp0
    have hag : ∀ q, ¬ InRange (centry hc.ptr j) 24 q → ¬ InRange (X.hb + 16#64) 8 q →
        d.dmem.get? q = st2.data.dmem.get? q := fun q h1 h2 ↦
      get?_of_unwritten hm hwf2.toWFRo hwi fun r hr b sz hb hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · cases hb; exact h1 hin
        · cases hb; exact h2 hin
    have hnE : ∀ q, ¬ InLive σ' q → ¬ InRange (centry hc.ptr j) 24 q := fun q hq hin ↦ by
      rw [addr_of_sub (centry hc.ptr j) q] at hq
      exact hq (hEl _ hin)
    have hnL : ∀ q, ¬ hdr X.hb q → ¬ InRange (X.hb + 16#64) 8 q := fun q hq hin ↦ by
      rw [addr_of_sub (X.hb + 16#64) q] at hq
      exact hq (hLh _ hin)
    have hagL : ∀ q, InLive σ' q → ¬ InRange (centry hc.ptr j) 24 q →
        d.dmem.get? q = st2.data.dmem.get? q := fun q h1 h2 ↦
      hag q h2 (hnL q fun hh ↦ (hs2.rs.hdrOk q hh).2.2 h1)
    have hwE : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 24 → (∀ i < 8, findWrite 1 (o + i) S'.mem = some (v, i)) →
        WordAt d.dmem (centry hc.ptr j + BitVec.ofNat 64 o) 8 (v.eval env2).toNat := fun ho hw ↦
      wordAt_of_bytesAt (hm.bytesAt_write hb1 ho hw)
    -- Another chunk's word, kept.
    have hcw : ∀ {c o v : Nat}, c < j → o + 8 ≤ 24 →
        WordAt st2.data.dmem (centry hc.ptr c + BitVec.ofNat 64 o) 8 v →
        WordAt d.dmem (centry hc.ptr c + BitVec.ofNat 64 o) 8 v := fun hcj ho hw ↦
      hw.of_agree fun i hi ↦ by
        rw [add_ofNat_add_ofNat]
        exact hagL _ (inLive_of_block hs2.live (centry_inBlock (by omega) (by omega) hcap))
          (centry_apart (N := hc.cap.toNat) (by omega) (by omega) (by omega) (by omega) hbnw)
    have hkept : Kept st2.data.dmem d.dmem := hm.kept hwf2
    have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
    refine ⟨hs2.rs.of_agree hy hkept fun q _ hh hl ↦ hag q (hnE q hl) (hnL q hh),
      fun q hq ↦ ?_, ⟨?_, ?_⟩, hlen, hs2.capC, by omega, hs2.cap63,
      fun b hb ↦ ⟨(hs2.live b hb).1, fun i hi ↦ hkept _ ((hs2.live b hb).2.1 i hi), (hs2.live b hb).2.2⟩,
      fun c hc0 ↦ ?_, fun c hcj ↦ ?_, fun c h0 hcj ↦ ?_, fun c hcj ↦ ?_, fun q h1 h2 ↦ ?_,
      fun c h0 hcj q hq hl ↦ ?_, hs2.blk, hs2.ownR, hs2.growR, hs2.thr,
      fun q hq ↦ (hag q (fun hin ↦ by
        rw [addr_of_sub (centry hc.ptr j) q] at hq
        exact hq (.inr (.inr (hs2.buf_w (hEin _ hin))))) (hnL q fun hh ↦ hq (.inr (.inl hh)))).trans
        (hs2.same q hq), fun c hc' q hq ↦ ?_, fun c hc0 hcE i hi ↦ ?_⟩
    · have hl := hF.low_of_frame (frame_of_inRange hF hq)
      have h3 := (hs2.rs.lowOk q hl).2.2
      rw [hag q (hnE q h3) (hnL q fun hh ↦ hy.hdrLow q hh hl)]
      exact hs2.frame q hq
    · refine hs2.vec.1.of_agree fun i hi ↦ ?_
      have hh : hdr X.hb (X.hb + BitVec.ofNat 64 i) := by
        simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)
      refine hag _ (hnE _ (hs2.rs.hdrOk _ hh).2.2) fun hin ↦ ?_
      have h := hy.hdrNw
      unfold NoWrap at h
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega),
        toNat_add_ofNat (X.hb) i (by omega)] at hin
      omega
    · refine hs2.vec.2.of_agree fun i hi ↦ ?_
      have hh : hdr X.hb (X.hb + 8#64 + BitVec.ofNat 64 i) := by rw [e8]; exact hHd (by omega)
      refine hag _ (hnE _ (hs2.rs.hdrOk _ hh).2.2) fun hin ↦ ?_
      have h := hy.hdrNw
      unfold NoWrap at h
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega), e8,
        add_ofNat_add_ofNat, toNat_add_ofNat (X.hb) (8 + i) (by omega)] at hin
      omega
    · have hne : c ≠ j := by omega
      simp only [cp', hne, ↓reduceIte]
      exact hs2.old c hc0
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte]
        have := hwE (o := 8) (by omega) hw8
        rwa [← e8] at this
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte]
        rw [e8]
        exact hcw (by omega) (by omega) (by rw [← e8]; exact hs2.ptrs c (by omega))
    · by_cases hcj' : c = j
      · subst hcj'
        refine ⟨?_, ?_⟩
        · have := hwE (o := 0) (by omega) hw0
          rwa [add_ofNat_zero] at this
        · have := hwE (o := 16) (by omega) hw16
          rwa [← e16] at this
      · obtain ⟨h1, h2⟩ := hs2.fresh c h0 (by omega)
        refine ⟨?_, ?_⟩
        · rw [← add_ofNat_zero (centry hc.ptr c)]
          exact hcw (by omega) (by omega) (by rw [add_ofNat_zero]; exact h1)
        · rw [e16]
          exact hcw (by omega) (by omega) (by rw [← e16]; exact h2)
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte]
        exact hpl
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte]
        exact hs2.chunks c (by omega)
    · obtain ⟨h3, h4, h5⟩ := hs2.fixed q h1 h2
      refine ⟨h3, h4, ?_⟩
      rw [← h5]
      refine hag q (fun hin ↦ h4 ?_) (hnL q fun hh ↦ (hs2.rs.hdrOk q hh).2.2 h3)
      rw [addr_of_sub (centry hc.ptr j) q]
      exact hEin _ hin
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte] at hq
        by_contra hb
        have := hpn (q - p).toNat hq
        rw [← addr_of_sub p q] at this
        exact this.2.2.2 (hs1.fixed q hl hb).1
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte] at hq
        exact hs2.new c h0 (by omega) q hq hl
    · exact AState.sep_step hs1 hs2 hpn hc' hq
    · exact (hagL _ (inLive_of_block hs2.live (centry_inBlock (by omega) hi hcap))
        (centry_apart (N := hc.cap.toNat) (by omega) (by omega) (by omega) hi hbnw)).trans
        (hs2.ents c hc0 hcE i hi)
  have hregs : ∀ {S' : SState} {d : MachineData}, Match env2 S' d → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .rbp = some (.label "malloc") → S'.reg .r12 = some (.reg .r12) →
      reg d .rsp = X.F ∧ reg d .rbp = (Kraken.label! "malloc").toBitVec ∧ reg d .r12 = hc.ptr :=
    fun hm h1 h2 h3 ↦
    ⟨(hm.regs .rsp _ h1).trans (fb_add8 X.F), (hm.regs .rbp _ h2),
      (hm.regs .r12 _ h3).trans ((hk2 .r12 (by simp)).trans hrbp)⟩
  refine walk_then hp wKMalPost hwf2.toWFRo ⟨trivial, trivial, trivial, trivial⟩ hpc2' hm2
    ⟨?_, ?_, ?_, trivial⟩
  · -- `malloc` failed.
    rintro st3 ⟨hm3, ⟨hc1, -⟩, hpc3⟩
    refine Eventually.mono (kfail_stop hp1 hpc3 ((hm3.regs .rsp _ rfl).trans (fb_add8 X.F))
      (fun i hi ↦ hm3.kept hwf2 _ (hfm2 i hi)) hF.noWrap) fun _ h ↦ .inr h
  · -- The next chunk.
    rintro ⟨d3, pc3⟩ ⟨hm3, ⟨hc1, hc2, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hB] at hc1
    rw [hA] at hc2
    have hne : ¬ j + 1 = C := by simpa using hc1
    have hp0 : p ≠ 0 := by simpa using hc2
    have hn : ∀ i < 8, findWrite 2 i wKMalPost.S1.mem = none := by decide
    have hlen : WordAt d3.dmem (X.hb + 16#64) 8 X.c0 :=
      hs2.len.of_agree fun i hi ↦ by
        have := hm3.mem 2 _ 8 hb2 i hi
        unfold memByte at this
        rw [hn i hi] at this
        exact this
    obtain ⟨g1, g2, g3⟩ := hregs hm3 rfl rfl rfl
    refine .done _ (.inl ?_)
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, by omega, by omega, σ', hc, cp', post hm3 (by decide) hp0 (by decide) (by decide)
      (by decide) hlen, g1, hm3.df.trans hdf2, ?_, ?_, ?_, g2, g3⟩
    · refine (hm3.regs .r13 _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st2.data .r13) = _
      rw [hk2 .r13 (by simp), hrbx, centry_succ]
    · refine (hm3.regs .rbx _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg st2.data .rbx) (BitVec.ofNat 64 1) = _
      rw [hr13', add_ofNat_apply]
    · refine (hm3.regs .r14 _ rfl).trans ?_
      show BinOp.apply .sub .W64 (reg st2.data .r14) (BitVec.ofNat 64 1) = _
      rw [hr15', sub_ofNat_apply (by omega) (by omega), Nat.sub_sub]
  · -- The last chunk: the length stored.
    rintro ⟨d3, pc3⟩ ⟨hm3, ⟨hc2, hc3, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hB] at hc2
    rw [hA] at hc3
    have hlast : j + 1 = C := by simpa using hc2
    have hp0 : p ≠ 0 := by simpa using hc3
    have hlen : WordAt d3.dmem (X.hb + 16#64) 8 C := by
      have := wordAt_of_bytesAt (hm3.bytesAt_write hb2 (o := 0)
        (v := .bin .add .W64 (.reg .rbx) (.lit 1)) (by omega) (by decide))
      rw [add_ofNat_zero] at this
      convert this using 1
      show C = (BinOp.apply .add .W64 (reg st2.data .rbx) (BitVec.ofNat 64 1)).toNat
      rw [hr13', add_ofNat_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨g1, -, g3⟩ := hregs hm3 rfl rfl rfl
    refine .done _ (.inl ?_)
    simp only [hlast, ↓reduceIte]
    have hst := post hm3 (by decide) hp0 (by decide) (by decide) (by decide) hlen
    rw [hlast] at hst
    refine ⟨rfl, σ', hc, cp', hst, g1, hm3.df.trans hdf2, g3, ?_⟩
    refine (hm3.regs .rbx _ rfl).trans ?_
    show BinOp.apply .add .W64 (reg st2.data .rbx) (BitVec.ofNat 64 1) = _
    rw [hr13', add_ofNat_apply, hlast]


/-- **The allocation loop**, from chunk `j`: the chunks allocated, at `.LBB507_553`, or a stop. -/
theorem kmal_loop {k k1 : Nat} (hp : Placed kecTab.seg k) (hp1 : Placed kecTab.fail k1) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X) :
    ∀ n j, chunksOf X.E - j = n → ∀ st, KMLoop k rt S m0 K X j st →
      Eventually (step1 Host.exe) (fun st' ↦ KTest k rt S m0 K X st' ∨ AtStop st') st := by
  intro n
  induction n with
  | zero => intro j hj st h; exact absurd h.2.2.1 (by omega)
  | succ n ih =>
    intro j hj st h
    refine Eventually.bind (kmal_step hp hp1 hmal hy hx h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · by_cases hl : j + 1 = chunksOf X.E
      · simp only [hl, ↓reduceIte] at h1
        exact .done _ (.inl h1)
      · simp only [hl, ↓reduceIte] at h1
        exact ih (j + 1) (by omega) st1 h1
    · exact .done _ (.inr h1)



omit [Host] in
/-- Chunk `c`'s capacity's address as the `KECCAK` setup computes it, `16 + (p + 24 c)`. -/
theorem centry_eval16 (p : BitVec 64) (c : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 p (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8))) = centry p c + 16#64 := by
  rw [mul_apply, add_ofNat_apply, mul_apply, add_apply, add_apply, BitVec.add_comm]
  unfold centry
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
  congr 2
  omega

/-- **To the allocation loop** (`.LBB507_548`): the buffer, past the table's chunks, `malloc` from
its GOT slot. -/
theorem kr72_spec {k : Nat} (hp : Placed kecTab.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X) {st : MachineState}
    (h : KR72 k rt S m0 K X st) :
    Eventually (step1 Host.exe) (KMLoop k rt S m0 K X X.c0) st := by
  obtain ⟨hpc, hlt, σ, hc, hs, hrsp, hdf, hrbx, hr12, hr15⟩ := h
  have hF := hy.frame
  have hgm := hs.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.hb, 24), (gotAddr "malloc", 8)]
    with roRegions := [2] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (hF.frame_low hi)).1
  have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi ↦ inRange_off0 hi (by decide)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨fun i hi ↦ (hs.rs.hdrOk _ (hHd i hi)).1, hy.hdrNw⟩,
      ⟨hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hgl : ∀ i < 8, ¬ low X.F S (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.got _ (by simp [runtimeSyms]) i hi
    have hgh : ∀ i < 8, ¬ hdr X.hb (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.gotHdr _ (by simp [runtimeSyms]) i hi
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl
      · exact hF.apart (by decide) hgl
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl)
      · exact apart_of_not_inRange (by decide) (by decide) hgh
  have hm0 : Match env (rsz72S kecTab.H) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .rbx = X.hb + BitVec.ofInt 64 (-(kecTab.H : Int))
      rw [hrbx]
      exact (sf_of_hb0 hx.hbT).symm
  have hptr : env.load 1 8 8 = hc.ptr := by
    rw [eval_load (by rw [show env.base 1 = X.hb from rfl]; exact hs.vec.2), ofNat_toNat']
  refine walk_then hp wKR72 hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
  refine .done _ ⟨rfl, Nat.le_refl _, hlt, σ, hc, X.cp0, hdm ▸ hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
    hm'.df.trans hdf, ?_, (hm'.regs .rbx _ rfl).trans hr12, hr15 ▸ hm'.regs .r14 _ rfl, ?_,
    (hm'.regs .r12 _ rfl).trans hptr⟩
  · refine (hm'.regs .r13 _ rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (env.load 1 8 8)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .r15)
      (BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) = _
    rw [hptr, hr12, centry_eval16]
  · refine (hm'.regs .rbp _ rfl).trans ?_
    show env.load 2 0 8 = _
    rw [eval_load (by rw [show env.base 2 = gotAddr "malloc" from rfl, add_ofNat_zero]; exact hgm.1),
      ofNat_toNat']

/-- **The resize's entry**: `end`'s chunk count against the table's; more and room, to the
allocation loop's setup; more and no room, to the reserve; as many, the length stored again, to
`.LBB507_553`. Fewer is ruled out (`RFacts.c0le`). -/
theorem krsz_head {k : Nat} (hp : Placed kecTab.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X)
    (hi : RInit rt S m0 K X X.d0) {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ KR72 k rt S m0 K X st' ∨ KRsv X st' ∨
      KTest k rt S m0 K X st') st := by
  obtain ⟨hpc, hrsp, hdf, hd0⟩ := h
  have hF := hy.frame
  have hgm := hi.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  set C := chunksOf X.E with hC
  have hE64 : X.E < 2 ^ 64 := lt_of_wordAt hx.wend
  have hC64 : C < 2 ^ 64 := chunksOf_lt hE64
  have hc064 : X.c0 < 2 ^ 64 := lt_of_wordAt hi.len
  have hcap64 := X.hc0.cap.isLt
  have hc0C := hx.c0le
  have hc0cap := hi.c0cap
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.hb, 24), (gotAddr "malloc", 8)]
    with roRegions := [2] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi' ↦ by
    rw [hd0]; exact (hi.rs.lowOk _ (hF.frame_low hi')).1
  have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi' ↦
    inRange_off0 hi' (by decide)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩,
      ⟨fun i hi' ↦ by
        show (st.data.dmem.get? _).isSome = true; rw [hd0]; exact (hi.rs.hdrOk _ (hHd i hi')).1, hy.hdrNw⟩,
      ⟨by show Mapped st.data.dmem _ 8; rw [hd0]; exact hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hgl : ∀ i < 8, ¬ low X.F S (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi' ↦
      hy.got _ (by simp [runtimeSyms]) i hi'
    have hgh : ∀ i < 8, ¬ hdr X.hb (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi' ↦
      hy.gotHdr _ (by simp [runtimeSyms]) i hi'
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl
      · exact hF.apart (by decide) hgl
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl)
      · exact apart_of_not_inRange (by decide) (by decide) hgh
  have hw : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt X.d0 (slot X.F o) 8 v → env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun _ hw' ↦ frame_load rfl rfl (by rw [show env.mem0 = X.d0 from hd0]; exact hw')
  have hEv : env.load 0 24 8 = BitVec.ofNat 64 X.E := hw (o := 16) (by omega) hx.wend
  have hsfv : env.load 0 88 8 = X.sf := by rw [hw (o := 80) (by omega) hx.wsf, ofNat_toNat']
  have hb1 : env.base 1 = X.hb := rfl
  have e80 : X.hb + BitVec.ofNat 64 16 = X.hb + 16#64 := rfl
  have hc0v : env.load 1 16 8 = BitVec.ofNat 64 X.c0 :=
    eval_load (by rw [hb1, e80, show env.mem0 = X.d0 from hd0]; exact hi.len)
  have hcapv : env.load 1 0 8 = BitVec.ofNat 64 X.hc0.cap.toNat :=
    eval_load (by rw [hb1, add_ofNat_zero, show env.mem0 = X.d0 from hd0]; exact hi.vec.1)
  have hptrv : env.load 1 8 8 = X.hc0.ptr := by
    rw [eval_load (by rw [hb1, show env.mem0 = X.d0 from hd0]; exact hi.vec.2), ofNat_toNat']
  have hCs : symC.eval env = BitVec.ofNat 64 C := symC_eval hE64 hEv
  have hR15 : (Sym.bin .sub .W64 symC (.load 1 16 8)).eval env = BitVec.ofNat 64 (C - X.c0) := by
    show BinOp.apply .sub .W64 (symC.eval env) (env.load 1 16 8) = _
    rw [hCs, hc0v, sub_ofNat_apply hc0C hC64]
  have c_eq : (SBool.cmp .eq .W64 (.load 1 16 8) symC).eval env = decide (X.c0 = C) := by
    show CmpOp.apply .eq .W64 (env.load 1 16 8) (symC.eval env) = _
    rw [hCs, hc0v, eq_apply hc064 hC64]
  have c_or : ((SBool.cmp .ult .W64 symC (.load 1 16 8)).or (SBool.cmp .eq .W64 symC (.load 1 16 8))).eval env =
      decide (C ≤ X.c0) := by
    show (CmpOp.apply .ult .W64 (symC.eval env) (env.load 1 16 8) ||
      CmpOp.apply .eq .W64 (symC.eval env) (env.load 1 16 8)) = _
    rw [hCs, hc0v, ult_apply hC64 hc064, eq_apply hC64 hc064]
    by_cases h1 : C < X.c0 <;> by_cases h2 : C = X.c0 <;> simp [h1, h2] <;> omega
  have c_ja : ((SBool.cmp .ult .W64 (.bin .sub .W64 symC (.load 1 16 8))
      (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))).not.and
      (SBool.cmp .eq .W64 (.bin .sub .W64 symC (.load 1 16 8))
        (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))).not).eval env =
      decide (X.hc0.cap.toNat - X.c0 < C - X.c0) := by
    show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 symC (.load 1 16 8)).eval env)
      (BinOp.apply .sub .W64 (env.load 1 0 8) (env.load 1 16 8)) &&
      !CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 symC (.load 1 16 8)).eval env)
      (BinOp.apply .sub .W64 (env.load 1 0 8) (env.load 1 16 8))) = _
    rw [hR15, hcapv, hc0v, sub_ofNat_apply hc0cap hcap64, ult_apply (by omega) (by omega),
      eq_apply (by omega) (by omega)]
    by_cases h1 : C - X.c0 < X.hc0.cap.toNat - X.c0 <;> by_cases h2 : C - X.c0 = X.hc0.cap.toNat - X.c0 <;>
      simp [h1, h2] <;> omega
  have hm0 : Match env (rszS kecTab.H) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 0 88 8 = X.hb + BitVec.ofInt 64 (-(kecTab.H : Int))
      rw [hsfv]
      exact (sf_of_hb0 hx.hbT).symm
  -- The equal case: the length stored again.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [1] S' = true →
      (∀ i < 16, findWrite 1 i S'.mem = none) → (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (symC, i)) →
      C ≤ X.hc0.cap.toNat → AState rt S m0 K X X.σ0 X.hc0 X.cp0 X.c0 C d.dmem := by
    intro S' d hm hwi hn hw16 hCcap
    have hs := hi.astate hx hCcap
    have hnw := hy.hdrNw
    unfold NoWrap at hnw
    refine hs.setLen hy (hd0 ▸ hm.kept_ro hwf) (fun q hq ↦ ?_) ?_
    · by_cases hin : InRange (X.hb) 24 q
      · have hi16 : (q - (X.hb)).toNat < 16 := by
          have h1 := hin
          rw [inRange_iff (by omega)] at h1
          unfold InRange at hin
          refine Classical.byContradiction fun hc ↦ hq ?_
          rw [inRange_iff (by rw [← e80, toNat_add_ofNat (X.hb) 16 (by omega)]; omega), ← e80,
            toNat_add_ofNat (X.hb) 16 (by omega)]
          rw [BitVec.toNat_sub] at hc hin
          omega
        have := hm.mem 1 _ 24 rfl _ (show (q - (X.hb)).toNat < 24 by omega)
        unfold memByte at this
        rw [hn _ hi16, ← addr_of_sub] at this
        rw [this]
        exact congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0
      · rw [get?_of_unwritten hm hwf (rs := [1]) hwi fun r hr b sz hb hin' ↦ by
          rw [List.mem_singleton] at hr; subst hr; cases hb; exact hin hin']
        exact congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0
    · have := wordAt_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 16) (by omega) hw16)
      rwa [e80, hCs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64] at this
  refine walk_then hp wKRsz hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- Fewer chunks: ruled out.
    rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [show (SBool.not _).eval env = !(SBool.eval env _) from rfl, c_eq] at hc1
    rw [c_or] at hc2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc2
    omega
  · -- As many chunks: to `.LBB507_553`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not _).eval env = !(SBool.eval env _) from rfl, c_eq] at hc1
    rw [c_or] at hc2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1 hc2
    have hs := post hm' (by decide) (by decide) (by decide) (by omega)
    rw [hc1] at hs
    exact .done _ (.inr (.inr ⟨rfl, X.σ0, X.hc0, X.cp0, hs,
      (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, (hm'.regs .r12 _ rfl).trans hptrv,
      (hm'.regs .rbx _ rfl).trans hCs⟩))
  · -- More chunks, no room: the reserve.
    rintro ⟨d, pc⟩ ⟨hm', ⟨-, hc2, -⟩, hpc'⟩
    rw [c_or] at hc2
    simp only [decide_eq_false_iff_not] at hc2
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ (.inr (.inl ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm'.df.trans hdf, hdm.trans hd0, (hm'.regs .rbx _ rfl).trans hsfv, (hm'.regs .r15 _ rfl).trans hc0v,
      (hm'.regs .r14 _ rfl).trans hR15, (hm'.regs .rdi _ rfl).trans ?_⟩))
    show BinOp.apply .add .W64 (env.load 0 88 8) (BitVec.ofNat 64 kecTab.H) = _
    rw [hsfv, add_apply, hx.hbT]
  · -- More chunks, room.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [c_ja] at hc1
    rw [c_or] at hc2
    simp only [decide_eq_false_iff_not] at hc1 hc2
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ (.inl ⟨rfl, by omega, X.σ0, X.hc0, ?_, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm'.df.trans hdf, (hm'.regs .rbx _ rfl).trans hsfv, (hm'.regs .r15 _ rfl).trans hc0v,
      (hm'.regs .r14 _ rfl).trans hR15⟩)
    rw [hdm, hd0]
    exact hi.astate hx (by omega)


/-- **The reserve** (`.LBB507_622`): `do_reserve_and_handle` on the chunks' `Vec` for `end`'s chunks,
then back to `.LBB507_548` with room, or a stop. -/
theorem krsv_spec {k k2 : Nat} (hp : Placed kecTab.seg k) (hp2 : Placed kecTab.rsv k2) {rt : Runtime} {S : Nat}
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : KRsv X st) :
    Eventually (step1 Host.exe) (fun st' ↦ KR72 k rt S m0 K X st' ∨ AtStop st') st := by
  obtain ⟨hpc, hlt, hrsp, hdf, hd0, hrbx, hr12, hr15, hrdi⟩ := h
  have hF := hy.frame
  set C := chunksOf X.E with hC
  have hE64 : X.E < 2 ^ 64 := lt_of_wordAt hx.wend
  have hC64 : C < 2 ^ 64 := chunksOf_lt hE64
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k2 + 7)).toBitVec
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi' ↦ by
    rw [hd0]; exact (hi.rs.lowOk _ (hF.frame_low hi')).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k2 + 0) := hpc.trans (hp2.label rfl)
  refine walk_then hp2 wKRsv hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1, hret1⟩
  have hpc1' : pc1 = Kraken.label! coreReserveSym := hpc1
  subst hpc1'
  have hrsp1 : rspOf d1 = X.F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  have hfr1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → d1.dmem.get? q = X.d0.get? q := fun q hq ↦
    (push_only hF hm1 hwf rfl rfl (by decide) q hq).trans (congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0)
  have hi1 : RInit rt S m0 K X d1.dmem :=
    hi.of_low hy (hd0 ▸ hm1.kept hwf) fun q hq ↦ hfr1 q (.inl hq)
  have hrdi1 : reg d1 .rdi = X.hb := (hm1.regs .rdi _ rfl).trans hrdi
  have hrsi1 : (reg d1 .rsi).toNat = X.c0 := by
    rw [show reg d1 .rsi = reg st.data .r15 from hm1.regs .rsi _ rfl, hr12, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_wordAt hi.len)]
  have hrdx1 : (reg d1 .rdx).toNat = C - X.c0 := by
    rw [show reg d1 .rdx = reg st.data .r14 from hm1.regs .rdx _ rfl, hr15, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  -- The reserve's precondition.
  have hcap := hi1.cap63
  have hnw := hy.hdrNw
  unfold NoWrap at hnw
  have hs := hF.stack_toNat
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hblk : ∀ b ∈ X.hc0.block 24, ∀ i < b.2, InLive X.σ0 (b.1 + BitVec.ofNat 64 i) := fun b hb i hi' ↦
    inLive_of_block hi1.live ⟨b, hb, inRange_off0 hi' (by rw [mem_block24 hb]; dsimp only; omega)⟩
  have hbpos : ∀ b ∈ X.hc0.block 24, 0 < b.2 := fun b hb ↦ by
    have e := mem_block24 hb
    unfold VecHdr.block at hb
    split at hb
    · cases hb
    · rw [e]; have := cap_pos ‹_›; show 0 < 24 * X.hc0.cap.toNat; omega
  have hsr : stackRegion d1 S = (X.F - 8#64 - BitVec.ofNat 64 S, S + 8) := by
    unfold stackRegion; rw [hrsp1]
  have hpre : ReservePreFor 24 8 true rt S X.σ0 X.hc0 d1 := by
    refine ⟨hdf1, hi1.rs.rtPre hy hrsp1, by rw [hrdi1]; exact hi1.vec, by rw [hrsi1]; exact hi1.c0cap,
      hi1.live, fun _ ↦ ⟨by
        have e : reg d1 .rcx = BitVec.ofNat 64 8 := hm1.regs .rcx (.lit 8) rfl
        rw [e]; rfl, by
        have e : reg d1 .r8 = BitVec.ofNat 64 24 := hm1.regs .r8 (.lit 24) rfl
        rw [e]; rfl⟩,
      ?_, fun q hq ↦ ?_, fun l hl i hi' hin ↦ ?_⟩
    · rw [hsr, hrdi1]
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · unfold NoWrap; dsimp only; omega
        · unfold NoWrap; dsimp only; rw [hs]; omega
        · exact (hi1.live r hr).2.2
      · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_)
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact apart_of_not_inRange (by omega) (by omega) fun i hi' hin ↦
              hy.hdrLow _ (hdr_of_vec hin) (hF.stack_low (inRange_off0 hi' (by omega)))
          · exact apart_of_not_inRange (by omega) (hbpos b hb) fun i hi' hin ↦
              (hi1.rs.hdrOk _ (hdr_of_vec hin)).2.2 (hblk b hb i hi')
        · intro b hb
          exact apart_of_not_inRange (show 0 < S + 8 by omega) (hbpos b hb) fun i hi' hin ↦
            (hi1.rs.lowOk _ (hF.stack_low hin)).2.2 (hblk b hb i hi')
        · unfold VecHdr.block
          split
          · exact List.Pairwise.nil
          · exact List.pairwise_singleton _ _
    · obtain ⟨r, hr, hin⟩ := hq
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi1] at hin
      exact (hi1.rs.hdrOk q (hdr_of_vec hin)).2.1
    · rw [hrdi1] at hin
      exact hy.gotHdr l hl i hi' (by unfold InRange at *; omega)
  refine Eventually.bind (hres X.σ0 X.hc0 d1 hpre) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
  · obtain ⟨σ', hc', hs2, hdf2, hsv⟩ :=
      AState.of_reserve hi1 hy hfr1 hrsp1 hrdi1 hrsi1 hrdx1 hx hpost
    have hrsp2' : reg st2.data .rsp = X.F := by
      show rspOf st2.data = X.F
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    have hk : ∀ r ∈ [Reg64.rbx, .r14], reg st2.data r = reg st.data r := fun r hr ↦
      (hsv.1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl)).trans (hm1.regs r (.reg r) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl))
    have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi' ↦
      inRange_off0 hi' (by decide)
    let env2 : Env := Env.ofMachine st2.data [(X.F - 8#64, 176), (X.hb, 24)]
    have hwf2 : env2.WF := by
      refine Env.wf_of ⟨⟨fun i hi' ↦ (hs2.rs.lowOk _ (hF.frame_low hi')).1, hF.noWrap⟩,
        ⟨fun i hi' ↦ (hs2.rs.hdrOk _ (hHd i hi')).1, hy.hdrNw⟩, trivial⟩ ?_
      refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact hF.apart (by simp) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl
    have hm2 : Match env2 (rsvPostS kecTab.H) st2.data := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show reg st2.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp2', fb_add8]
      · show reg st2.data .rbx = X.hb + BitVec.ofInt 64 (-(kecTab.H : Int))
        rw [hk .rbx (by simp), hrbx]
        exact (sf_of_hb0 hx.hbT).symm
    have e80 : X.hb + BitVec.ofNat 64 16 = X.hb + 16#64 := rfl
    refine walk_then hp2 wKRsvPost hwf2.toWFRo ⟨trivial, trivial⟩ (hpc2.trans hret1) hm2 ⟨?_, trivial⟩
    rintro ⟨d3, pc3⟩ ⟨hm3, -, hpc3⟩
    have hpc3' : pc3 = Host.addrOf (k + 18) := hpc3.trans (hp.label rfl)
    subst hpc3'
    have hdm : d3.dmem = st2.data.dmem := hm3.dmem_eq hwf2 rfl
    refine .done _ (.inl ⟨rfl, hlt, σ', hc', hdm ▸ hs2, (hm3.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm3.df.trans hdf2, (hm3.regs .rbx _ rfl).trans ((hk .rbx (by simp)).trans hrbx), ?_,
      (hm3.regs .r14 _ rfl).trans ((hk .r14 (by simp)).trans hr15)⟩)
    refine (hm3.regs .r15 _ rfl).trans ?_
    exact eval_load (by rw [show env2.base 1 = X.hb from rfl, e80]; exact hs2.len)
  · exact .done _ (.inr hstop)



/-- **`.LBB507_553`**: R13 `2^63`; no chunk, to the job (`KRZero`); else to the copy (`KADone`), `2^63`
as the context's TLS word. -/
theorem ktest_spec {k : Nat} (hp : Placed kecTab.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {st : MachineState}
    (h : KTest k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ KADone k rt S m0 K (X.withTls kTls) st' ∨
      KRZero k rt S m0 K (X.withTls kTls) st') st := by
  obtain ⟨hpc, σ, hc, cp, hs, hrsp, hdf, hr12, hrbx⟩ := h
  have hF := hy.frame
  have hC64 : chunksOf X.E < 2 ^ 64 := by have := hs.capC; have := hc.cap.isLt; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ (hs.rs.lowOk _ (hF.frame_low hi)).1, hF.noWrap⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval env =
      decide (chunksOf X.E = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rbx) (reg st.data .rbx))
      (BitVec.ofNat 64 0) = _
    rw [hrbx, and_self_apply, eq_apply hC64 (by decide)]
  refine walk_then hp wKTest hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- No chunk: the job.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hz] at hc1
    have hC0 : chunksOf X.E = 0 := by simpa using hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
    rw [hC0] at hs hrbx
    exact .done _ (.inr ⟨rfl, hC0, σ, hc, cp, hdm ▸ hs.withTls _,
      (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, hm'.regs .rax _ rfl,
      (hm'.regs .rbx _ rfl).trans hrbx, hm'.regs .r13 _ rfl⟩)
  · -- To the copy.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hz] at hc1
    have hC0 : chunksOf X.E ≠ 0 := by simpa using hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
    exact .done _ (.inl ⟨rfl, Nat.pos_of_ne_zero hC0, σ, hc, cp, hdm ▸ hs.withTls _,
      (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, (hm'.regs .r12 _ rfl).trans hr12,
      (hm'.regs .rbx _ rfl).trans hrbx, hm'.regs .r13 _ rfl⟩)

/-- From `.LBB507_548`: the allocation loop to `.LBB507_553`, or a stop. -/
theorem kr72_done {k k1 : Nat} (hp : Placed kecTab.seg k) (hp1 : Placed kecTab.fail k1) {rt : Runtime}
    {S : Nat} (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X) {st : MachineState} (h : KR72 k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ KTest k rt S m0 K X st' ∨ AtStop st') st :=
  Eventually.bind (kr72_spec hp hy hx h) fun st1 h1 ↦ kmal_loop hp hp1 hmal hy hx _ X.c0 rfl st1 h1

/-- **The `KECCAK` table's chunks resized** (from `.LBB507_546`): `end`'s chunks, the new ones
`Vec::with_capacity(2^14)` in live blocks, at the copy of their pointers (`KADone`), or none at the
job (`KRZero`), `2^63` as the context's TLS word; or a stop (an allocation failing). -/
theorem kresize_spec {k k1 k2 : Nat} (hp : Placed kecTab.seg k) (hp1 : Placed kecTab.fail k1)
    (hp2 : Placed kecTab.rsv k2) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ KADone k rt S m0 K (X.withTls kTls) st' ∨
      KRZero k rt S m0 K (X.withTls kTls) st' ∨ AtStop st') st := by
  have test : ∀ st', (KTest k rt S m0 K X st' ∨ AtStop st') → Eventually (step1 Host.exe)
      (fun st' ↦ KADone k rt S m0 K (X.withTls kTls) st' ∨ KRZero k rt S m0 K (X.withTls kTls) st' ∨
        AtStop st') st' := fun st' h' ↦
    h'.elim (fun h ↦ Eventually.mono (ktest_spec hp hy h) fun _ h ↦ h.elim .inl (.inr ∘ .inl))
      fun h ↦ .done _ (.inr (.inr h))
  refine Eventually.bind (krsz_head hp hy hx hi h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact Eventually.bind (kr72_done hp hp1 hmal hy hx h1) test
  · refine Eventually.bind (krsv_spec hp hp2 hres hy hx hi h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact Eventually.bind (kr72_done hp hp1 hmal hy hx h2) test
    · exact .done _ (.inr (.inr h2))
  · exact test _ (.inl h1)

end

end

end ProverX64V3Clmul.Trace.Append
