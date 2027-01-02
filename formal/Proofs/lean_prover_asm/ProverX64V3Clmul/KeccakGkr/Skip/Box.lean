module

public import ProverX64V3Clmul.KeccakGkr.Skip.BoxExec
public import ProverX64V3Clmul.KeccakGkr.Skip.InitRun
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# An empty slot's box (x86-64)

After the weight vectors (`init_run`), Closure1 builds `SkipBlock::new`'s block in its frame and
copies it to a block of the heap: `b35` stores the third vector's header and the three headers at
`33760` past RSP and zeroes the `30016` bytes from `3744` past RSP (`memset`); `b36` calls
`posix_memalign(536(%rsp), 32, 30112)`, whose failure stops (`b37`, `b160`, `SkipStop`);
`b39` copies the frame's block into it (`memcpy`).

- `BoxAt`: the box's bytes, its zeros and its three headers.
- `FrameKept`: the frame's bytes outside what the run writes.
- `box_copy`: from `b35` to `b40`, the box.
- `totals_run`: from `b40` to `b42`: the totals (`calloc`, `b40`, its null result to `handle_error`, `b41`, `b170`).
- `slot_store`: `b42`: the slot's four words and the claim's test, in any run that may write the slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (exec_at_ro load_eq_wordOf pc_cond_false pc_cond_true)

@[expose] public section

/-- **The box at `q`** (`SkipBlock`, `30112` bytes): `30016` zero bytes, then the headers of its
three weight vectors `b0`, `b1`, `b2` (capacity `1600`, the buffer, length `1600`). -/
def BoxAt (d : DataMem) (q b0 b1 b2 : BitVec 64) : Prop :=
  (∀ i < 30016, d.get? (q + BitVec.ofNat 64 i) = some 0) ∧
    WordsAt d (q + 30016#64) 9
      (fun t ↦ [1600#64, b0, 1600#64, 1600#64, b1, 1600#64, 1600#64, b2, 1600#64].getD t 0)

/-- **The frame's bytes from `F - 8` that `b35` to `b39` keep**: all but the return address,
`[544, 608)` (the headers' copies and `posix_memalign`'s out word) and `[3752, 33840)` (the block
built in the frame). -/
def FrameKept (F : BitVec 64) (d d' : DataMem) : Prop :=
  ∀ p, InRange (F - 8#64) 33896 p → (F - 8#64).toNat + 8 ≤ p.toNat →
    ¬ ((F - 8#64).toNat + 544 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 608) →
    ¬ ((F - 8#64).toNat + 3752 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33840) →
    d'.get? p = d.get? p

end

public section

/-- A word copied: the `n` bytes at `b` in `d'` are those at `a` in `d`. -/
theorem WordAt.of_copy {d d' : DataMem} {a b : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' b n v :=
  ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, by
    rw [← h.2]
    unfold wordOf
    congr 1
    exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]⟩

/-- Offset `33768` of a frame `8` below a `32`-aligned RSP is `32`-aligned. -/
theorem align_off {g F : Nat} (h : g + 8 = F) (hal : F % 32 = 0) : (g + 33768) % 32 = 0 := by
  omega

/-- `b35`'s alignment bound: region 0 the frame from `F - 8`, `F` `32`-aligned. -/
theorem frame_align [Host] {env : Env} {F : BitVec 64} (hb : env.base 0 = F - 8#64)
    (hF8 : (F - 8#64).toNat + 8 = F.toNat) (hal : F.toNat % 32 = 0)
    (hN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) : ((alignFactAt 0 33768 32).1.eval env).toNat < 1 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb]
  rw [BitVec.ofInt_natCast, BitVec.toNat_and,
    show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_add_ofNat _ _ (by omega), align_off hF8 hal]
  decide

/-- `testl %eax, %eax` with a zero test. -/
theorem test32_eq (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = (x.setWidth 32 == 0) := by
  simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits]

/-- `testq` of a register with itself and a zero test. -/
theorem test64_eq (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = (x == 0) := by
  simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits]

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

theorem label_37_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_37" = Host.addrOf (k + b160Offset) :=
  hp.label (j := b160Offset) (by decide +kernel)

/-- **A call of a stop entry from the frame** (`b160`, `b170`): from a block run from the frame
alone that calls `l`, the frame at RSP: `l`'s entry, the registers the block's. -/
theorem fS_stop {blk : List Directive} {kb : Nat} {S' : SState} {l : Label}
    (hk : blk.IsInfixAt Host.prog kb) (hx : exec blk fS = some (S', .call l))
    {F : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf kb) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Kraken.label! l ∧ ∃ env, Match env S' st'.data) st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 33896)] (fun _ ↦ 0)
    (Host.addrOf (kb + blk.length)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hfrM, show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩,
    trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm : Match env fS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from BitVec.ofInt_natCast 64 8, BitVec.sub_add_cancel]
    exact hrsp
  exact exec_atAF hk hx hwf (fun _ _ ↦ rfl)
    (envIn_regs ⟨⟨wr_all (fun p h ↦ (hFr p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hFr p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) hpc hm fun st2 hm2 hpc2 ↦ .done _ ⟨hpc2.1, env, hm2⟩

/-- **`handle_alloc_error`** (`b160`). -/
theorem alloc_error_call (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b160Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) (href : Host.refuses) :
    Eventually (step1Acc Rd Wr Host.exe) BoxExit st :=
  (fS_stop (b160_in_code.trans hp.1 (by decide)) (p160_out.1 ▸ p160.run) hpc hrsp hfrM hfrN hFr).monoR fun _ h ↦ ⟨h.1, href⟩

/-- **`handle_error`** of the totals (`b170`). -/
theorem totals_error_call (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b170Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) (href : Host.refuses) :
    Eventually (step1Acc Rd Wr Host.exe) VecExit st :=
  (fS_stop (b170_in_code.trans hp.1 (by decide)) (p170_out.1 ▸ p170.run) hpc hrsp hfrM hfrN hFr).monoR fun _ ⟨h, _, hm⟩ ↦
    ⟨h, by rw [NativeRustcX64.reg, hm.regs .rdi _ p170_rdi]; exact (by decide : (8#64 : BitVec 64) ≠ 0), href⟩

theorem label_40_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_40" = Host.addrOf (k + b170Offset) :=
  hp.label (j := b170Offset) (by decide +kernel)

/-- **`posix_memalign` failed** (`b37`): from its return with an error code in RAX to `handle_alloc_error`. -/
theorem box_fail (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b37Offset)) (hrsp : rspOf st.data = F) (h0 : (reg st.data .rax).setWidth 32 ≠ 0)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) (href : Host.refuses) :
    Eventually (step1Acc Rd Wr Host.exe) BoxExit st := by
  obtain ⟨hx, hm, hk⟩ := i37_out
  refine exec_atAF (b37_in_code.trans hp.1 (by decide)) i37.run (noS_wf st.data)
    (fun _ h ↦ by rw [hx] at h; cases h) noRegs_in hpc (noS_match st.data) fun s5 hm5 hpc5 ↦ ?_
  rw [hx] at hpc5
  have hc37 : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))).eval
      (Env.ofMachine st.data []) = !((reg st.data .rax).setWidth 32 == 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [test32_eq]
    rfl
  have hpc5' : s5.pc = Host.addrOf (k + b160Offset) := by
    rw [← label_37_eq hp]
    refine pc_cond_true hpc5 ?_
    rw [hc37]
    simpa using h0
  exact alloc_error_call hp hpc5' ((noS_reg hm5 hk (r := .rsp) (by rfl)).trans hrsp) (by rw [hm5.dmem_eq (noS_wf _) hm]; exact hfrM) hfrN hFr href

/-- **`calloc` failed** (`b41`): from its return with a null answer to `handle_error`. -/
theorem totals_fail (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b41Offset)) (hrsp : rspOf st.data = F) (h0 : reg st.data .rax = 0)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) (href : Host.refuses) :
    Eventually (step1Acc Rd Wr Host.exe) VecExit st := by
  obtain ⟨hx, hm, hk⟩ := i41_out
  refine exec_atAF (b41_in_code.trans hp.1 (by decide)) i41.run (noS_wf st.data)
    (fun _ h ↦ by rw [hx] at h; cases h) noRegs_in hpc (noS_match st.data) fun s3 hm3 hpc3 ↦ ?_
  rw [hx] at hpc3
  have hc41 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (Env.ofMachine st.data []) = (reg st.data .rax == 0) := by
    simp only [SBool.eval, Sym.eval]
    exact test64_eq _
  have hpc3' : s3.pc = Host.addrOf (k + b170Offset) := by
    rw [← label_40_eq hp]
    exact pc_cond_true hpc3 (by rw [hc41, h0]; rfl)
  exact totals_error_call hp hpc3' ((noS_reg hm3 hk (r := .rsp) (by rfl)).trans hrsp) (by rw [hm3.dmem_eq (noS_wf _) hm]; exact hfrM) hfrN hFr href

/-- **The box** (`b35` to `b39`), from Closure1's entry `m0`: at `b35`, RSP `F` (`32`-aligned),
RAX the third weight vector `b2`, the first two vectors' headers at `F - 8 + 544` and
`F - 8 + 568`, after a run from `m0` with no gifts, the frame's `33896` bytes from `F - 8` on `m0`'s
stack, `j` bytes below `m0`'s RSP. A failed `posix_memalign`, or at `b40` a live block `q` of `30112` bytes,
`32`-aligned, the runtime's or unmapped at `b35`, holding the box (`BoxAt`); R15 `q`; the run's
effect a `Frame` that writes `m0`'s stack and `q` and gives the runtime nothing; the frame's other
bytes kept (`FrameKept`). -/
theorem box_copy (hp : Placed code k) {E : RunCfg} {rt : Runtime} {S S' j : Nat} {In : BitVec 64 → Prop} {σ0 σ : RtState} {m0 : MachineData}
    {V : BitVec 64 → Prop} (hE : AllocRun E rt S' m0 S In) (h0 : RtPre rt S σ0 m0) {F b0 b1 b2 : BitVec 64} {st : MachineState}
    (hf : Frame rt σ0 σ V (fun _ ↦ False) m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b35Offset)) (hrsp : rspOf st.data = F)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S)
    (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    (hrax : reg st.data .rax = b2)
    (hh0 : WordsAt st.data.dmem (F - 8#64 + 544#64) 3 (fun t ↦ [1600#64, b0, 1600#64].getD t 0))
    (hh1 : WordsAt st.data.dmem (F - 8#64 + 568#64) 3 (fun t ↦ [1600#64, b1, 1600#64].getD t 0))
    (hdf : st.data.df = false) :
    Eventually E.tr (fun st' ↦ SkipFail E k st' ∨ ∃ (σ1 : RtState) (q : BitVec 64),
      st'.pc = Host.addrOf (k + b40Offset) ∧ rspOf st'.data = F ∧ reg st'.data .r15 = q ∧
      (∀ r, calleeSaved r = true → r ≠ .r15 → reg st'.data r = reg st.data r) ∧
      st'.data.df = false ∧
      Frame rt σ σ1 (fun p ↦ scratchRet m0 S p ∨ InRange q 30112 p) (fun _ ↦ False) st.data st'.data ∧
      σ1.live = (q, 30112) :: σ.live ∧ q ≠ 0 ∧ q.toNat % 32 = 0 ∧ NoWrap q 30112 ∧
      Mapped st'.data.dmem q 30112 ∧
      (∀ i < 30112, (σ.own (q + BitVec.ofNat 64 i) ∨
          (st.data.dmem.get? (q + BitVec.ofNat 64 i)).isNone) ∧
        ¬ σ1.own (q + BitVec.ofNat 64 i)) ∧
      BoxAt st'.data.dmem q b0 b1 b2 ∧ FrameKept F st.data.dmem st'.data.dmem) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n :=
    fun n ↦ BitVec.ofInt_natCast 64 n
  have hF8 : (F - 8#64).toNat + 8 = F.toNat := by bv_omega
  have hFE : ∀ d p, InRange (F - 8#64) 33896 p → E.Rd d p ∧ E.Wr d p := fun d p h ↦ hE.stk_in d p (hfr p h)
  have hGE : ∀ {f : Label}, f ∈ runtimeSyms → f ≠ "__tls_get_addr" → ∀ d p, InRange (gotAddr f) 8 p → E.Rd d p := fun h1 h2 d ↦ hE.acc.got d _ h1 h2
  have hOn : ∀ {m : MachineData}, rspOf m = F - 8#64 → E.OnStk S' m := fun hr ↦ hE.onStk h0.1.1 h0.1.2.1 (by rw [hr]; exact hj) hS
  -- The frame's bytes, as numbers.
  have hFr : ∀ {p : BitVec 64}, InRange (F - 8#64) 33896 p ↔
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33896 :=
    ProverX64V3Clmul.Runtime.inRange_iff hfrN
  have hwin : ∀ o i, o + i < 33896 →
      (F - 8#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (F - 8#64).toNat + o + i :=
    fun o i h ↦ by rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  have hfa : ∀ o, o < 33896 → (F - 8#64 + BitVec.ofNat 64 o).toNat = (F - 8#64).toNat + o :=
    fun o h ↦ toNat_add_ofNat _ _ (by omega)
  have hsub : ∀ {o n : Nat} {p : BitVec 64}, o + n ≤ 33896 → 0 < n →
      InRange (F - 8#64 + BitVec.ofNat 64 o) n p → InRange (F - 8#64) 33896 p := fun ho hn h ↦ by
    rw [inRange_win (by omega) hn] at h
    exact hFr.2 (by omega)
  have hwinM : ∀ {m : MachineData}, (∀ p, scratchRet m0 S p → (m.dmem.get? p).isSome = true) → ∀ o n, o + n ≤ 33896 →
      Mapped m.dmem (F - 8#64 + BitVec.ofNat 64 o) n := fun hk o n h i hi ↦ by
    have := hk _ (hfr _ (inRange_add (n := 33896) (i := o + i) (by decide) (by omega)))
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hfM : ∀ {m : MachineData}, (∀ p, scratchRet m0 S p → (m.dmem.get? p).isSome = true) → Mapped m.dmem (F - 8#64) 33896 :=
    fun hk i hi ↦ hk _ (hfr _ (inRange_add (by decide) hi))
  -- A byte of the frame is not the runtime's after a run from `m0` but what it is given.
  have hnown : ∀ {σ' : RtState} {W' G' : BitVec 64 → Prop} {m : MachineData},
      Frame rt σ0 σ' W' G' m0 m → ∀ p, scratchRet m0 S p → ¬ G' p → ¬ σ'.own p :=
    fun hF p hp hg ho ↦ by
      rcases hF.2.2.2.2.1 p ho with h | h | h
      · exact h0.2.2.2.1 p hp h
      · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 hp) h
      · exact hg h
  have hapG : ∀ {f : Label}, f ∈ runtimeSyms → Apart (F - 8#64) 33896 (gotAddr f) 8 :=
    fun hl ↦ apart_of_not_inRange hfrN (by decide) (by decide) fun i hi h ↦
      h0.2.2.2.2.2 _ hl i hi (hfr _ h)
  have hgotW : ∀ {o n : Nat}, o + n ≤ 33896 → 0 < n → GotApart (F - 8#64 + BitVec.ofNat 64 o) n :=
    fun ho hn l hl i hi h ↦ h0.2.2.2.2.2 l hl i hi (hfr _ (hsub ho hn h))
  -- `b35`: the headers, the call of `memset`.
  have hms_ : "memset" ∈ runtimeSyms := by simp [runtimeSyms]
  let env1 := callEnv st.data F "memset" (Host.addrOf (k + b35Offset + b35.length))
  have hwf1 : env1.WFRo := callEnv_wf (hfM (hf.stk h0)) hfrN (hf.2.2.2.2.2.1.1 _ hms_).1.1
    (hf.2.2.2.2.2.1.1 _ hms_).2.1 (hapG hms_)
  have hm1 : Match env1 i35S st.data :=
    (callS_match hrsp (hf.2.2.2.2.2.1.1 _ hms_).1).withBound (frame_align rfl hF8 hal hfrN)
  obtain ⟨hx35, hw35, hh35, -, hrdi35, hrdx35, hrsi35, hrsp35, hk35⟩ := i35_out
  refine hE.exec_at (b35_in_code.trans hp.1 (by decide)) (hx35 ▸ i35.run) hwf1 (fun _ _ ↦ rfl)
    (callEnv_in (hFE _) (hGE hms_ (by decide) _))
    hpc hm1 fun s1 hm1' hpc1 ↦ ?_
  have hrsp1 : rspOf s1.data = F - 8#64 := by
    show reg s1.data .rsp = _
    rw [NativeRustcX64.reg, hm1'.regs .rsp _ hrsp35]
    show F - 8#64 + BitVec.ofInt 64 0 = F - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hrdi1 : reg s1.data .rdi = F - 8#64 + BitVec.ofNat 64 3752 := by
    rw [NativeRustcX64.reg, hm1'.regs .rdi _ hrdi35]
    show F - 8#64 + BitVec.ofInt 64 3752 = _
    rw [show BitVec.ofInt 64 3752 = BitVec.ofNat 64 3752 from hz 3752]
  have hrdx1 : reg s1.data .rdx = 30016#64 := by
    rw [NativeRustcX64.reg, hm1'.regs .rdx _ hrdx35]
    rfl
  have hrsi1 : reg s1.data .rsi = 0#64 := by
    rw [NativeRustcX64.reg, hm1'.regs .rsi _ hrsi35]
    rfl
  have hreg1 : ∀ r, r ≠ .rdi → r ≠ .rdx → r ≠ .rsi → r ≠ .rsp → reg s1.data r = reg st.data r :=
    fun r h1 h2 h3 h4 ↦ by
      rw [NativeRustcX64.reg, hm1'.regs r _ (hk35 r (mem_allRegs r) (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨bne_of_ne h1, bne_of_ne h2, bne_of_ne h3, bne_of_ne h4⟩))]
      rfl
  have hs1 : SameOutside st.data.dmem s1.data.dmem (fun p ↦
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 8 ∨
      (F - 8#64).toNat + 592 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 608 ∨
      (F - 8#64).toNat + 33768 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33840) :=
    fun p hp ↦ sameOutside_of_match hwf1 hm1' rfl rfl (fun w hw ↦ (hw35 w hw).1) p
      fun ⟨w, hw, h1, h2⟩ ↦ hp (by rcases (hw35 w hw).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega)
  have hF1 := Frame.stack_writes h0 hf (hm1'.kept_ro hwf1) hs1
    (fun p h ↦ hfr p (hFr.2 (by omega))) fun _ h ↦ h.elim
  -- The headers in the frame.
  have hload : ∀ o t' (f : ℕ → BitVec 64), o + 24 < 33896 →
      WordsAt st.data.dmem (F - 8#64 + BitVec.ofNat 64 o) 3 f → t' < 3 →
      env1.load 0 (o + 8 * t') 8 = f t' := fun o t' f ho h ht ↦ by
    rw [load_eq_wordOf, show env1.base 0 = F - 8#64 from rfl, show env1.mem0 = st.data.dmem from rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc,
      (h t' ht).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hhd1 : ∀ t < 9, WordAt s1.data.dmem (F - 8#64 + BitVec.ofNat 64 (33768 + 8 * t)) 8
      ([1600#64, b0, 1600#64, 1600#64, b1, 1600#64, 1600#64, b2, 1600#64].getD t 0).toNat :=
    fun t ht ↦ by
      have hw := ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt
        (hm1'.bytesAt_write (r := 0) (o := 33768 + 8 * t) (n := 8) rfl (by omega) (hh35 t ht))
      have hv : (hdrV t).eval env1 =
          [1600#64, b0, 1600#64, 1600#64, b1, 1600#64, 1600#64, b2, 1600#64].getD t 0 := by
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hload 544 0 _ (by decide) hh0 (by decide)
        · exact hload 544 1 _ (by decide) hh0 (by decide)
        · exact hload 544 2 _ (by decide) hh0 (by decide)
        · exact hload 568 0 _ (by decide) hh1 (by decide)
        · exact hload 568 1 _ (by decide) hh1 (by decide)
        · exact hload 568 2 _ (by decide) hh1 (by decide)
        · rfl
        · exact hrax
        · rfl
      rwa [hv] at hw
  -- `memset` of the block's `30016` bytes from `F - 8 + 3752`.
  have hF01 := hf.trans hF1
  have hS'g : S' ≤ (F - 8#64).toNat := by have := h0.1.1; omega
  have hpre1 : RtPre rt S' σ s1.data :=
    RtPre.of_frame_below h0 hF01 (by rw [hrsp1]; exact hj) hS fun _ h ↦ (h.elim id id).elim
  have hscr1 : ∀ p, scratchRet s1.data S' p → p.toNat < F.toNat := fun p h ↦ by
    rw [scratchRet_iff (by rw [hrsp1]; omega) (by rw [hrsp1]; omega), hrsp1] at h
    omega
  have hdf1 : s1.data.df = false := hm1'.df.trans hdf
  have hk01 : ∀ p, scratchRet m0 S p → (s1.data.dmem.get? p).isSome = true := hF01.stk h0
  have hmsM : Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat := by
    rw [hrdi1, hrdx1]
    exact hwinM hk01 3752 30016 (by decide)
  have hmsN : NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat := by
    rw [hrdi1, hrdx1]
    unfold NoWrap
    rw [hfa 3752 (by decide)]
    show _ + 30016 ≤ _
    omega
  have hmsn : 0 < (reg s1.data .rdx).toNat := by
    rw [hrdx1]
    decide
  have hmsA : ∀ i < (reg s1.data .rdx).toNat,
      ¬ scratchRet s1.data S' (reg s1.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi1, hrdx1]
    intro i hi h
    have hi' : i < 30016 := hi
    have := hscr1 _ h
    rw [hwin 3752 i (by omega)] at this
    omega
  have hmsO : ∀ i < (reg s1.data .rdx).toNat, ¬ σ.own (reg s1.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi1, hrdx1]
    intro i hi
    exact hnown hF01 _ (hfr _ (hsub (o := 3752) (n := 30016) (by decide) (by decide)
      (inRange_add (by decide) hi))) fun h ↦ h.elim id id
  have hmsG : GotApart (reg s1.data .rdi) (reg s1.data .rdx).toNat := by
    rw [hrdi1, hrdx1]
    exact hgotW (by decide) (by decide)
  refine memset_callR hE.memset hpc1.1 ⟨hOn hrsp1, by
      rw [hrdi1, hrdx1]
      exact fun p h ↦ (hFE _ p (hsub (o := 3752) (n := 30016) (by decide) (by decide) h)).2⟩ hpre1 (.of_push (by omega) hrsp1 hdf1) hmsM hmsN hmsn hmsA hmsO hmsG
    fun s2 hpc2 hrsp2 hcs2 hdf2 hF2 hzero2 ↦ ?_
  rw [hrdi1, hrdx1, show (30016#64 : BitVec 64).toNat = 30016 from rfl] at hF2
  rw [hrdi1, hrdx1, hrsi1, show (30016#64 : BitVec 64).toNat = 30016 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl] at hzero2
  rw [hpc1.2, Nat.add_assoc, b35_next] at hpc2
  rw [hrsp1, BitVec.sub_add_cancel] at hrsp2
  -- `b36`: `posix_memalign(F - 8 + 544, 32, 30112)`.
  have hF02 := hF01.trans hF2
  have hpm_ : "posix_memalign" ∈ runtimeSyms := by simp [runtimeSyms]
  let env3 := callEnv s2.data F "posix_memalign" (Host.addrOf (k + b36Offset + b36.length))
  have hwf3 : env3.WFRo := callEnv_wf (hfM (hF02.stk h0)) hfrN (hF02.2.2.2.2.2.1.1 _ hpm_).1.1
    (hF02.2.2.2.2.2.1.1 _ hpm_).2.1 (hapG hpm_)
  obtain ⟨hx36, hm36, hrdi36, hrsi36, hrdx36, hrsp36, hk36⟩ := i36_out
  refine hE.exec_at (b36_in_code.trans hp.1 (by decide)) (hx36 ▸ i36.run) hwf3 (fun _ _ ↦ rfl)
    (callEnv_in (hFE _) (hGE hpm_ (by decide) _))
    hpc2 (callS_match hrsp2 (hF02.2.2.2.2.2.1.1 _ hpm_).1) fun s3 hm3 hpc3 ↦ ?_
  have hrsp3 : rspOf s3.data = F - 8#64 := by
    show reg s3.data .rsp = _
    rw [NativeRustcX64.reg, hm3.regs .rsp _ hrsp36]
    show F - 8#64 + BitVec.ofInt 64 0 = F - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hrdi3 : reg s3.data .rdi = F - 8#64 + 544#64 := by
    rw [NativeRustcX64.reg, hm3.regs .rdi _ hrdi36]
    show F - 8#64 + BitVec.ofInt 64 544 = _
    rw [show BitVec.ofInt 64 544 = BitVec.ofNat 64 544 from hz 544]
  have hrsi3 : reg s3.data .rsi = 32#64 := by
    rw [NativeRustcX64.reg, hm3.regs .rsi _ hrsi36]
    rfl
  have hrdx3 : reg s3.data .rdx = 30112#64 := by
    rw [NativeRustcX64.reg, hm3.regs .rdx _ hrdx36]
    rfl
  have hreg3 : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rsp → reg s3.data r = reg s2.data r :=
    fun r h1 h2 h3 h4 ↦ by
      rw [NativeRustcX64.reg, hm3.regs r _ (hk36 r (mem_allRegs r) (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨bne_of_ne h1, bne_of_ne h2, bne_of_ne h3, bne_of_ne h4⟩))]
      rfl
  have hs3 : SameOutside s2.data.dmem s3.data.dmem (fun p ↦
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 8 ∨
      (F - 8#64).toNat + 544 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 552) :=
    fun p hp ↦ sameOutside_of_match hwf3 hm3 rfl rfl
      (fun w hw ↦ by
        rw [hm36] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> rfl) p
      fun ⟨w, hw, h1, h2⟩ ↦ hp (by
        rw [hm36] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> simp only at h1 h2 <;> omega)
  have hF3 := Frame.stack_writes h0 hF02 (hm3.kept_ro hwf3) hs3
    (fun p h ↦ hfr p (hFr.2 (by omega))) fun _ h ↦ by rcases h with (h | h) | h <;> exact h.elim
  have hF03 := hF02.trans hF3
  have hpre3 : RtPre rt S' σ s3.data :=
    RtPre.of_frame_below h0 hF03 (by rw [hrsp3]; exact hj) hS
      fun _ h ↦ by rcases h with ((h | h) | h) | h <;> exact h.elim
  have hscr3 : ∀ p, scratchRet s3.data S' p → p.toNat < F.toNat := fun p h ↦ by
    rw [scratchRet_iff (by rw [hrsp3]; omega) (by rw [hrsp3]; omega), hrsp3] at h
    omega
  have hk03 : ∀ p, scratchRet m0 S p → (s3.data.dmem.get? p).isSome = true := hF03.stk h0
  have hpmM : Mapped s3.data.dmem (reg s3.data .rdi) 8 := by
    rw [hrdi3]
    exact hwinM hk03 544 8 (by decide)
  have hpmN : NoWrap (reg s3.data .rdi) 8 := by
    rw [hrdi3]
    unfold NoWrap
    rw [hfa 544 (by decide)]
    omega
  have hpmO : ∀ i < 8, ¬ σ.own (reg s3.data .rdi + BitVec.ofNat 64 i) ∧
      ¬ scratchRet s3.data S' (reg s3.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi3]
    intro i hi
    refine ⟨hnown hF03 _ (hfr _ (hsub (o := 544) (n := 8) (by decide) (by decide)
      (inRange_add (by decide) hi))) fun h ↦ by rcases h with ((h | h) | h) | h <;> exact h, fun h ↦ ?_⟩
    have := hscr3 _ h
    rw [hwin 544 i (by omega)] at this
    omega
  have hpmG : GotApart (reg s3.data .rdi) 8 := by
    rw [hrdi3]
    exact hgotW (by decide) (by decide)
  refine posix_memalign_callR (hE.memalign σ) hpc3.1 ⟨hOn hrsp3, by
      rw [hrdi3]
      exact fun p h ↦ hE.stk p (hfr p (hsub (o := 544) (n := 8) (by decide) (by decide) h))⟩ hpre3 (.of_push (by omega) hrsp3 (hm3.df.trans hdf2))
    ⟨5, by decide, by rw [hrsi3]; rfl⟩ hpmM hpmN hpmO hpmG (by rw [hrdx3]; decide)
    fun s4 σ1 hpc4 hrsp4 hsv4 hdf4 hF4 hres ↦ ?_
  rw [hpc3.2, Nat.add_assoc, b36_next] at hpc4
  rw [hrsp3, BitVec.sub_add_cancel] at hrsp4
  rw [hrdi3] at hF4 hres
  rw [hrdx3, hrsi3] at hres
  have hk04 : ∀ p, scratchRet m0 S p → (s4.data.dmem.get? p).isSome = true := fun p h ↦
    hF4.kept_at (hk03 p h) (hnown hF03 p h fun h ↦ by rcases h with ((h | h) | h) | h <;> exact h) id
  rcases hres with ⟨he, q, hwq, hh, hq32, hl1⟩ | ⟨he, hl1⟩
  swap
  · -- A failure: `handle_alloc_error`.
    exact (skipStop_of (s := ⟨"posix_memalign", Host.addrOf (k + b37Offset), fun v ↦ v.setWidth 32 ≠ 0, BoxExit, fun _ _ ↦ True⟩)
      (by simp [skipCalls]) hpc4 he hl1.2 (box_fail hp hpc4 hrsp4 he (hfM hk04) hfrN hl1.2)).mono fun _ h ↦ .inl h
  -- `b37`: the result's test.
  obtain ⟨hx37, hm37, hk37⟩ := i37_out
  refine hE.exec_at (b37_in_code.trans hp.1 (by decide)) i37.run (noS_wf s4.data).toWFRo
    (fun _ h ↦ by rw [hx37] at h; cases h) noRegs_in hpc4 (noS_match s4.data) fun s5 hm5 hpc5 ↦ ?_
  rw [hx37] at hpc5
  have hd5 : s5.data.dmem = s4.data.dmem := hm5.dmem_eq (noS_wf _) hm37
  have hreg5 : ∀ r, reg s5.data r = reg s4.data r := fun r ↦ noS_reg hm5 hk37 (by rfl)
  have hc37 : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))).eval
      (Env.ofMachine s4.data []) = !((reg s4.data .rax).setWidth 32 == 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [test32_eq]
    rfl
  have hrsp5 : rspOf s5.data = F := (hreg5 .rsp).trans hrsp4
  have hk05 : ∀ p, scratchRet m0 S p → (s5.data.dmem.get? p).isSome = true := by rw [hd5]; exact hk04
  have hfrM5 : Mapped s5.data.dmem (F - 8#64) 33896 := hfM hk05
  -- `b38`: the block, not null.
  have hpc5' : s5.pc = Host.addrOf (k + b38Offset) := by
    rw [pc_cond_false hpc5 (by rw [hc37]; simp [he]), Nat.add_assoc, b37_next]
  let env6 : Env := { Env.ofMachine s5.data [(F - 8#64, 33896)] with roRegions := [0] }
  have hwf6 : env6.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfrM5, show NoWrap (F - 8#64) 33896 from hfrN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm6 : Match env6 i38S s5.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg s5.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
    exact hrsp5
  have hl6 : env6.load 0 544 8 = q := by
    rw [load_of_word (b := F - 8#64) (l := 33896) rfl (by
      show WordAt s5.data.dmem _ 8 _
      rw [hd5]
      exact hwq), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hx38, hm38, hr1538, hrsp38, hk38⟩ := i38_out
  refine hE.exec_at (b38_in_code.trans hp.1 (by decide)) (hx38 ▸ i38.run) hwf6
    (fun _ h ↦ by cases h) (envIn_regs ⟨⟨wr_all (fun p h ↦ (hFE _ p h).1) (Nat.le_refl _) (by decide), .inl (by simp [env6])⟩, trivial⟩) hpc5' hm6 fun s6 hm6' hpc6 ↦ ?_
  have hc38 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 544 8) (.load 0 544 8)) (.lit 0)).eval
      env6 = (q == 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hl6]
    exact test64_eq q
  have hd6 : s6.data.dmem = s4.data.dmem := (hm6'.dmem_eq_ro hwf6 hm38).trans hd5
  have hrsp6 : rspOf s6.data = F := by
    show reg s6.data .rsp = _
    rw [NativeRustcX64.reg, hm6'.regs .rsp _ hrsp38]
    show F - 8#64 + BitVec.ofInt 64 8 = F
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
  have hr156 : reg s6.data .r15 = q := by
    rw [NativeRustcX64.reg, hm6'.regs .r15 _ hr1538]
    exact hl6
  have hreg6 : ∀ r, r ≠ .r15 → r ≠ .rsp → reg s6.data r = reg s4.data r := fun r h1 h2 ↦ by
    rw [NativeRustcX64.reg, hm6'.regs r _ (hk38 r (mem_allRegs r) (all_ne2 h1 h2))]
    exact hreg5 r
  have hfrM6 : Mapped s6.data.dmem (F - 8#64) 33896 := by rw [hd6]; exact hfM hk04
  -- The block is live, so it is not null.
  have hq0 : q ≠ 0 := (hF4.2.2.1.2.2 (q, 30112) (by rw [hl1]; exact List.mem_cons_self)).2.2.1
  have hpc6' : s6.pc = Host.addrOf (k + b39Offset) := by
    rw [pc_cond_false hpc6 (by rw [hc38]; simpa using hq0), Nat.add_assoc, b38_next]
  -- `b39`: `memcpy(q, F - 8 + 3752, 30112)`.
  have hF06 : Frame rt σ0 σ1 _ _ m0 s6.data := (hF03.trans hF4).congr hd6
  have hmc_ : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  let env7 := callEnv s6.data F "memcpy" (Host.addrOf (k + b39Offset + b39.length))
  have hwf7 : env7.WFRo := callEnv_wf hfrM6 hfrN (hF06.2.2.2.2.2.1.1 _ hmc_).1.1
    (hF06.2.2.2.2.2.1.1 _ hmc_).2.1 (hapG hmc_)
  obtain ⟨hx39, hm39, hrdi39, hrsi39, hrdx39, hrsp39, hk39⟩ := i39_out
  refine hE.exec_at (b39_in_code.trans hp.1 (by decide)) (hx39 ▸ i39.run) hwf7 (fun _ _ ↦ rfl)
    (callEnv_in (hFE _) (hGE hmc_ (by decide) _))
    hpc6' (callS_match hrsp6 (hF06.2.2.2.2.2.1.1 _ hmc_).1) fun s7 hm7 hpc7 ↦ ?_
  have hrsp7 : rspOf s7.data = F - 8#64 := by
    show reg s7.data .rsp = _
    rw [NativeRustcX64.reg, hm7.regs .rsp _ hrsp39]
    show F - 8#64 + BitVec.ofInt 64 0 = F - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hrdi7 : reg s7.data .rdi = q := by
    rw [NativeRustcX64.reg, hm7.regs .rdi _ hrdi39]
    exact hr156
  have hrsi7 : reg s7.data .rsi = F - 8#64 + BitVec.ofNat 64 3752 := by
    rw [NativeRustcX64.reg, hm7.regs .rsi _ hrsi39]
    show F - 8#64 + BitVec.ofInt 64 3752 = _
    rw [show BitVec.ofInt 64 3752 = BitVec.ofNat 64 3752 from hz 3752]
  have hrdx7 : reg s7.data .rdx = 30112#64 := by
    rw [NativeRustcX64.reg, hm7.regs .rdx _ hrdx39]
    rfl
  have hreg7 : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rsp → reg s7.data r = reg s6.data r :=
    fun r h1 h2 h3 h4 ↦ by
      rw [NativeRustcX64.reg, hm7.regs r _ (hk39 r (mem_allRegs r) (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨bne_of_ne h1, bne_of_ne h2, bne_of_ne h3, bne_of_ne h4⟩))]
      rfl
  have hs7 : SameOutside s6.data.dmem s7.data.dmem (fun p ↦
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 8) :=
    fun p hp ↦ sameOutside_of_match hwf7 hm7 rfl rfl
      (fun w hw ↦ by rw [hm39] at hw; simp only [List.mem_singleton] at hw; subst hw; rfl) p
      fun ⟨w, hw, h1, h2⟩ ↦ hp (by
        rw [hm39] at hw
        simp only [List.mem_singleton] at hw
        subst hw
        simp only at h1 h2
        omega)
  -- The out word is apart from the frame's writes.
  have hout : ∀ p, InRange (F - 8#64 + 544#64) 8 p →
      (F - 8#64).toNat + 544 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 552 := fun p h ↦ by
    rw [inRange_win (by omega) (by decide)] at h
    exact h
  have hF7 := Frame.stack_writes h0 hF06 (hm7.kept_ro hwf7) hs7
    (fun p h ↦ hfr p (hFr.2 (by omega))) fun p h hv ↦ by
      rcases h with (((h | h) | h) | h) | h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h.elim
  have hF07 := hF06.trans hF7
  have hscr7 : ∀ p, scratchRet s7.data S' p ↔ scratchRet s3.data S' p := fun p ↦ by
    unfold scratchRet
    rw [hrsp7, hrsp3]
  have hpre7 : RtPre rt S' σ1 s7.data :=
    RtPre.of_frame_below h0 hF07 (by rw [hrsp7]; exact hj) hS fun p h hs ↦ by
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
  -- The block's bytes were the runtime's or unmapped at `posix_memalign`'s call.
  have hqf : ∀ i < 30112, σ.own (q + BitVec.ofNat 64 i) ∨
      (s3.data.dmem.get? (q + BitVec.ofNat 64 i)).isNone := fun i hi ↦
    ((hh.2.2 i hi).1).imp_right fun h ↦ h.elim id False.elim
  have hqfr : ∀ i < 30112, ¬ InRange (F - 8#64) 33896 (q + BitVec.ofNat 64 i) := fun i hi h ↦ by
    have hs := hfr _ h
    rcases hqf i hi with h' | h'
    · exact hnown hF03 _ hs (fun h ↦ by rcases h with ((h | h) | h) | h <;> exact h) h'
    · exact not_isNone_of_isSome (hk03 _ hs) h'
  have hk47 : Kept s4.data.dmem s7.data.dmem := fun p h ↦ hm7.kept_ro hwf7 p (by
    show (s6.data.dmem.get? p).isSome = true
    rw [hd6]
    exact h)
  have hcpM : Mapped s7.data.dmem (reg s7.data .rdi) (reg s7.data .rdx).toNat := by
    rw [hrdi7, hrdx7]
    exact fun i hi ↦ hk47 _ (hh.1 i hi)
  have hcpN : NoWrap (reg s7.data .rdi) (reg s7.data .rdx).toNat := by
    rw [hrdi7, hrdx7]
    exact hh.2.1
  have hcpn : 0 < (reg s7.data .rdx).toNat := by
    rw [hrdx7]
    decide
  have hk07 : ∀ p, scratchRet m0 S p → (s7.data.dmem.get? p).isSome = true := hF07.stk h0
  have hcpsM : Mapped s7.data.dmem (reg s7.data .rsi) (reg s7.data .rdx).toNat := by
    rw [hrsi7, hrdx7]
    exact hwinM hk07 3752 30112 (by decide)
  have hcpsN : NoWrap (reg s7.data .rsi) (reg s7.data .rdx).toNat := by
    rw [hrsi7, hrdx7]
    unfold NoWrap
    rw [hfa 3752 (by decide)]
    show _ + 30112 ≤ _
    omega
  have hcpA : Apart (reg s7.data .rdi) (reg s7.data .rdx).toNat (reg s7.data .rsi)
      (reg s7.data .rdx).toNat := by
    rw [hrdi7, hrsi7, hrdx7]
    have h := apart_of_not_inRange (a := F - 8#64 + BitVec.ofNat 64 3752) (N := 30112)
      (by rw [hfa 3752 (by decide)]; omega) (by decide) (by decide)
      fun i hi hin ↦ hqfr i hi (hsub (by decide) (by decide) hin)
    unfold Apart at h ⊢
    exact h.symm
  have hcpS : ∀ i < (reg s7.data .rdx).toNat,
      ¬ scratchRet s7.data S' (reg s7.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi7, hrdx7]
    intro i hi h
    exact (hh.2.2 i hi).2.2 ((hscr7 _).1 h)
  have hcpO : ∀ i < (reg s7.data .rdx).toNat, ¬ σ1.own (reg s7.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi7, hrdx7]
    exact fun i hi ↦ (hh.2.2 i hi).2.1
  have hcpG : GotApart (reg s7.data .rdi) (reg s7.data .rdx).toNat := by
    rw [hrdi7, hrdx7]
    intro l hl i hi hin
    obtain ⟨i', hi', he'⟩ := eq_add_of_inRange hin
    have hgs := hpre3.2.2.2.2.1.1 l hl
    rcases hqf i' hi' with h' | h'
    · exact hgs.2.2 i hi (he' ▸ h')
    · exact not_isNone_of_isSome (hgs.1.1 i hi) (he' ▸ h')
  refine memcpy_callR hE.memcpy hpc7.1 ⟨hOn hrsp7, by
      rw [hrsi7, hrdx7]
      exact fun p h ↦ (hFE _ p (hsub (o := 3752) (n := 30112) (by decide) (by decide) h)).1, by
      rw [hrdi7, hrdx7]
      exact fun p h ↦ (hE.live_in hpre7.2.1 hpre7.2.2.1 (by rw [hl1]; exact List.mem_cons_self) p h).2⟩ hpre7 (.of_push (by omega) hrsp7 (hm7.df.trans (hm6'.df.trans (hm5.df.trans hdf4))))
    hcpM hcpN hcpn hcpsM hcpsN hcpA hcpS hcpO hcpG fun s8 hpc8 hrsp8 hcs8 hdf8 hF8 hcopy ↦ ?_
  rw [hrdi7, hrdx7, show (30112#64 : BitVec 64).toNat = 30112 from rfl] at hF8
  rw [hrdi7, hrsi7, hrdx7, show (30112#64 : BitVec 64).toNat = 30112 from rfl] at hcopy
  rw [hpc7.2, Nat.add_assoc, b39_next] at hpc8
  rw [hrsp7, BitVec.sub_add_cancel] at hrsp8
  -- The bytes of the frame through the run.
  have hscF : ∀ {m : MachineData} {p : BitVec 64}, rspOf m = F - 8#64 → scratch m S' p →
      p.toNat < F.toNat := fun hr h ↦ by
    rw [scratch_iff (by rw [hr]; omega), hr] at h
    omega
  have hkst3 := (hF1.trans hF2).trans hF3
  have hmap3 : ∀ p, InRange (F - 8#64) 33896 p → (s3.data.dmem.get? p).isSome = true :=
    fun p h ↦ hk03 _ (hfr p h)
  have hown3 : ∀ p, InRange (F - 8#64) 33896 p → ¬ σ.own p := fun p h ↦
    hnown hF03 _ (hfr p h) fun h ↦ by rcases h with ((h | h) | h) | h <;> exact h
  -- From `memset`'s return to `memcpy`'s call: all but the return address and the out word.
  have hkeep27 : ∀ p, InRange (F - 8#64) 33896 p → (F - 8#64).toNat + 8 ≤ p.toNat →
      ¬ ((F - 8#64).toNat + 544 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 552) →
      s7.data.dmem.get? p = s2.data.dmem.get? p := fun p hp h8 hno ↦ by
    rw [hs7 p (by omega), hd6, hF4.get_eq (hown3 p hp)
      (fun h ↦ h.elim (fun h ↦ by have := hscF hrsp3 h; omega) fun h ↦ hno (hout p h)) id
      (hmap3 p hp), hs3 p (by omega)]
  -- From `b35`'s writes to `memcpy`'s call: also `memset`'s bytes.
  have hkeep17 : ∀ p, InRange (F - 8#64) 33896 p → (F - 8#64).toNat + 8 ≤ p.toNat →
      ¬ ((F - 8#64).toNat + 544 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 552) →
      ¬ ((F - 8#64).toNat + 3752 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33768) →
      s7.data.dmem.get? p = s1.data.dmem.get? p := fun p hp h8 hno hnb ↦ by
    rw [hkeep27 p hp h8 hno]
    refine hF2.get_eq (hnown hF01 _ (hfr p hp) fun h ↦ h.elim id id) (fun h ↦ ?_) id
      (hk01 _ (hfr p hp))
    rcases h with h | h
    · have := hscF hrsp1 h
      omega
    · rw [inRange_win (by omega) (by decide)] at h
      exact hnb ⟨h.1, h.2.trans_eq (Nat.add_assoc _ _ _)⟩
  -- The copy's bytes.
  have hcp : ∀ i < 30112, s8.data.dmem.get? (q + BitVec.ofNat 64 i) =
      some ((s7.data.dmem.get? (F - 8#64 + BitVec.ofNat 64 3752 + BitVec.ofNat 64 i)).getD 0) :=
    fun i hi ↦ by
      rw [hcopy i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hi)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  have hsrc : ∀ x, F - 8#64 + BitVec.ofNat 64 3752 + BitVec.ofNat 64 x =
      F - 8#64 + BitVec.ofNat 64 (3752 + x) := fun x ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfrIn : ∀ x, x < 33896 → InRange (F - 8#64) 33896 (F - 8#64 + BitVec.ofNat 64 x) :=
    fun x hx ↦ inRange_add (by decide) hx
  have hcs : ∀ r, calleeSaved r = true → r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .rsp := fun r hr ↦
    ⟨by rintro rfl; exact absurd hr (by decide), by rintro rfl; exact absurd hr (by decide),
      by rintro rfl; exact absurd hr (by decide), by rintro rfl; exact absurd hr (by decide)⟩
  have hsb : ∀ {m : MachineData}, rspOf m = F - 8#64 → ∀ p, scratch m S' p → scratchRet m0 S p :=
    fun hr p h ↦ scratch_below (T := S) h0.1.1 h0.1.2.1 (by rw [hr]; exact hj) hS h
  refine .done _ (.inr ⟨σ1, q, hpc8, hrsp8, ?_, fun r hr hr15 ↦ ?_, hdf8, ?_, hl1, hq0, hq32, hh.2.1,
    fun i hi ↦ hF8.kept_at (hk47 _ (hh.1 i hi)) (hh.2.2 i hi).2.1 id,
    fun i hi ↦ ⟨(hqf i hi).elim .inl fun h ↦ hkst3.fresh_at h, (hh.2.2 i hi).2.1⟩, ⟨?_, ?_⟩, ?_⟩)
  · exact (hcs8 .r15 rfl).trans ((hreg7 .r15 (by decide) (by decide) (by decide) (by decide)).trans
      hr156)
  · obtain ⟨h1, h2, h3, h4⟩ := hcs r hr
    exact (hcs8 r hr).trans ((hreg7 r h1 h2 h3 h4).trans ((hreg6 r hr15 h4).trans ((hsv4.1 r hr).trans
      ((hreg3 r h1 h2 h3 h4).trans ((hcs2 r hr).trans (hreg1 r h1 h3 h2 h4))))))
  · refine (((((hF1.trans hF2).trans hF3).trans hF4).congr hd6).trans hF7).trans hF8 |>.mono
      (fun p h ↦ ?_) fun p h ↦ ?_
    · rcases h with ((((h | h | h) | h) | h | h) | h) | h | h
      · exact .inl (hfr p (hFr.2 (by omega)))
      · exact .inl (hsb hrsp1 p h)
      · exact .inl (hfr p (hsub (by decide) (by decide) h))
      · exact .inl (hfr p (hFr.2 (by omega)))
      · exact .inl (hsb hrsp3 p h)
      · exact .inl (hfr p (hFr.2 (by have := hout p h; omega)))
      · exact .inl (hfr p (hFr.2 (by omega)))
      · exact .inl (hsb hrsp7 p h)
      · exact .inr h
    · rcases h with ((((h | h) | h) | h) | h) | h <;> exact h.elim
  · intro i hi
    rw [hcp i (by omega), hkeep27 _ (by rw [hsrc]; exact hfrIn _ (by omega))
      (by rw [hsrc, hfa _ (by omega)]; omega) (by rw [hsrc, hfa _ (by omega)]; omega),
      hzero2 i (by rw [List.length_replicate]; exact hi), Option.getD_some, List.getElem_replicate]
    rfl
  · intro t ht
    refine WordAt.of_copy (hhd1 t ht) fun i hi ↦ ?_
    have hx : 30016 + (8 * t + i) < 30112 := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, hcp _ hx, hsrc,
      show 3752 + (30016 + (8 * t + i)) = 33768 + 8 * t + i by omega,
      BitVec.ofNat_add (33768 + 8 * t) i, ← BitVec.add_assoc]
    have hw := hwin (33768 + 8 * t) i (by omega)
    rw [hkeep17 _ (hFr.2 (by rw [hw]; omega)) (by rw [hw]; omega) (by rw [hw]; omega)
      (by rw [hw]; omega)]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hhd1 t ht).1 i hi)
    rw [hb]
    rfl
  · intro p hp h8 hno hnb
    have hnq : ¬ InRange q 30112 p := fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hqfr i hi hp
    have hpM7 : (s7.data.dmem.get? p).isSome = true := hk07 _ (hfr p hp)
    rw [hF8.get_eq (hnown hF07 p (hfr p hp) fun h ↦ by
        rcases h with ((((h | h) | h) | h) | h) | h <;> exact h) (fun h ↦ h.elim (fun h ↦ by
          have := hscF hrsp7 h
          omega) hnq) id hpM7,
      hkeep17 p hp h8 (by omega) (by omega), hs1 p (by omega)]

/-- **The totals** (`b40`, `b41`), from Closure1's entry `m0`: at `b40`, RSP `F`, after a run from `m0`. A failed `calloc`, or at `b42` a live block
of `3640` zero bytes at RAX; the run's effect a `Frame` that writes `m0`'s stack; the callee-saved registers, and the frame's bytes from `F` but the
out word, kept. -/
theorem totals_run (hp : Placed code k) {E : RunCfg} {rt : Runtime} {S S' j : Nat} {In : BitVec 64 → Prop} {σ0 σ : RtState} {m0 : MachineData}
    {W : BitVec 64 → Prop} (hE : AllocRun E rt S' m0 S In) (h0 : RtPre rt S σ0 m0) {F : BitVec 64} {st : MachineState}
    (hf : Frame rt σ0 σ W (fun _ ↦ False) m0 st.data) (hpc : st.pc = Host.addrOf (k + b40Offset)) (hrsp : rspOf st.data = F)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S) (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0) (hdf : st.data.df = false) :
    Eventually E.tr (fun st' ↦ SkipFail E k st' ∨ ∃ (σ' : RtState) (tot : BitVec 64), st'.pc = Host.addrOf (k + b42Offset) ∧
      rspOf st'.data = F ∧ reg st'.data .rax = tot ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ st'.data.df = false ∧
      Frame rt σ σ' (fun p ↦ scratchRet m0 S p ∨ InRange tot 3640 p) (fun _ ↦ False) st.data st'.data ∧
      σ'.live = (tot, 3640) :: σ.live ∧ tot ≠ 0 ∧ NoWrap tot 3640 ∧ Mapped st'.data.dmem tot 3640 ∧
      (∀ i < 3640, (σ.own (tot + BitVec.ofNat 64 i) ∨ (st.data.dmem.get? (tot + BitVec.ofNat 64 i)).isNone) ∧ ¬ σ'.own (tot + BitVec.ofNat 64 i)) ∧
      (∀ i < 3640, st'.data.dmem.get? (tot + BitVec.ofNat 64 i) = some 0) ∧
      ∀ p, InRange (F - 8#64) 33896 p → (F - 8#64).toNat + 8 ≤ p.toNat →
        ¬ InRange (F - 8#64 + 544#64) 8 p → st'.data.dmem.get? p = st.data.dmem.get? p) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n :=
    fun n ↦ BitVec.ofInt_natCast 64 n
  have hF8 : (F - 8#64).toNat + 8 = F.toNat := by bv_omega
  have hFE : ∀ d p, InRange (F - 8#64) 33896 p → E.Rd d p ∧ E.Wr d p := fun d p h ↦ hE.stk_in d p (hfr p h)
  have hG : ∀ p : BitVec 64, False → InRange (F - 8#64 + 544#64) 8 p := fun _ h ↦ h.elim
  have hFr : ∀ {p : BitVec 64}, InRange (F - 8#64) 33896 p ↔
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33896 :=
    ProverX64V3Clmul.Runtime.inRange_iff hfrN
  have hfM : ∀ {m : MachineData}, (∀ p, scratchRet m0 S p → (m.dmem.get? p).isSome = true) → Mapped m.dmem (F - 8#64) 33896 :=
    fun hk i hi ↦ hk _ (hfr _ (inRange_add (by decide) hi))
  have hapG : ∀ {f : Label}, f ∈ runtimeSyms → Apart (F - 8#64) 33896 (gotAddr f) 8 :=
    fun hl ↦ apart_of_not_inRange hfrN (by decide) (by decide) fun i hi h ↦
      h0.2.2.2.2.2 _ hl i hi (hfr _ h)
  have hout : ∀ p, InRange (F - 8#64 + 544#64) 8 p →
      (F - 8#64).toNat + 544 ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 552 := fun p h ↦ by
    rw [inRange_win (by omega) (by decide)] at h
    exact h
  -- `b40`: `calloc(3640, 1)`.
  have hca_ : "calloc" ∈ runtimeSyms := by simp [runtimeSyms]
  let env1 := callEnv st.data F "calloc" (Host.addrOf (k + b40Offset + b40.length))
  have hwf1 : env1.WFRo := callEnv_wf (hfM (hf.stk h0)) hfrN (hf.2.2.2.2.2.1.1 _ hca_).1.1
    (hf.2.2.2.2.2.1.1 _ hca_).2.1 (hapG hca_)
  obtain ⟨hx40, hm40, hrdi40, hrsi40, hrsp40, hk40⟩ := i40_out
  refine hE.exec_at (b40_in_code.trans hp.1 (by decide)) (hx40 ▸ i40.run) hwf1 (fun _ _ ↦ rfl)
    (callEnv_in (hFE _) (hE.acc.got _ _ hca_ (by decide)))
    hpc (callS_match hrsp (hf.2.2.2.2.2.1.1 _ hca_).1) fun s1 hm1 hpc1 ↦ ?_
  have hrsp1 : rspOf s1.data = F - 8#64 := by
    show reg s1.data .rsp = _
    rw [NativeRustcX64.reg, hm1.regs .rsp _ hrsp40]
    show F - 8#64 + BitVec.ofInt 64 0 = F - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hrdi1 : reg s1.data .rdi = 3640#64 := by
    rw [NativeRustcX64.reg, hm1.regs .rdi _ hrdi40]
    rfl
  have hrsi1 : reg s1.data .rsi = 1#64 := by
    rw [NativeRustcX64.reg, hm1.regs .rsi _ hrsi40]
    rfl
  have hreg1 : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → reg s1.data r = reg st.data r :=
    fun r h1 h2 h3 ↦ by
      rw [NativeRustcX64.reg, hm1.regs r _ (hk40 r (mem_allRegs r) (all_ne3 h1 h2 h3))]
      rfl
  have hs1 : SameOutside st.data.dmem s1.data.dmem (fun p ↦
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 8) :=
    fun p hp ↦ sameOutside_of_match hwf1 hm1 rfl rfl
      (fun w hw ↦ by rw [hm40] at hw; simp only [List.mem_singleton] at hw; subst hw; rfl) p
      fun ⟨w, hw, h1, h2⟩ ↦ hp (by
        rw [hm40] at hw
        simp only [List.mem_singleton] at hw
        subst hw
        simp only at h1 h2
        omega)
  have hF1 := Frame.stack_writes h0 hf (hm1.kept_ro hwf1) hs1
    (fun p h ↦ hfr p (hFr.2 (by omega))) fun p h hv ↦ by
      have := hout p (hG p h)
      omega
  have hF01 := hf.trans hF1
  have hpre1 : RtPre rt S' σ s1.data :=
    RtPre.of_frame_below h0 hF01 (by rw [hrsp1]; exact hj) hS fun p h hs ↦ by
      rcases h with h | h
      · have := hout p (hG p h)
        rw [scratchRet_iff (by rw [hrsp1]; have := h0.1.1; omega) (by rw [hrsp1]; omega),
          hrsp1] at hs
        omega
      · exact h
  refine calloc_callR (hE.calloc σ) hpc1.1 (hE.onStk h0.1.1 h0.1.2.1 (by rw [hrsp1]; exact hj) hS) hpre1 (by rw [hrdi1, hrsi1]; decide) (.of_push (by omega) hrsp1 (hm1.df.trans hdf)) fun s2 σ2 hpc2 hrsp2 hsv2 hdf2 hF2 hres ↦ ?_
  rw [hpc1.2, Nat.add_assoc, b40_next] at hpc2
  rw [hrsp1, BitVec.sub_add_cancel] at hrsp2
  rw [hrdi1, hrsi1, show (3640#64 : BitVec 64).toNat * (1#64 : BitVec 64).toNat = 3640 from rfl]
    at hres
  rcases hres with ⟨he, hl2⟩ | ⟨hne, hh, hzero, hl2⟩
  · -- A null block: `handle_error`.
    exact (skipStop_of (s := .c "calloc" (Host.addrOf (k + b41Offset)) VecExit) (by simp [skipCalls]) hpc2 he hl2.2
      (totals_fail hp hpc2 hrsp2 he (hfM ((hF01.trans hF2).stk h0)) hfrN hl2.2)).mono fun _ h ↦ .inl h
  -- `b41`: the totals' null test.
  obtain ⟨hx41, hm41, hk41⟩ := i41_out
  refine hE.exec_at (b41_in_code.trans hp.1 (by decide)) i41.run (noS_wf s2.data).toWFRo
    (fun _ h ↦ by rw [hx41] at h; cases h) noRegs_in hpc2 (noS_match s2.data) fun s3 hm3 hpc3 ↦ ?_
  rw [hx41] at hpc3
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (noS_wf _) hm41
  have hreg3 : ∀ r, reg s3.data r = reg s2.data r := fun r ↦ noS_reg hm3 hk41 (by rfl)
  have hrsp3 : rspOf s3.data = F := (hreg3 .rsp).trans hrsp2
  have hk03 : ∀ p, scratchRet m0 S p → (s3.data.dmem.get? p).isSome = true := by
    rw [hd3]
    exact (hF01.trans hF2).stk h0
  have hc41 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (Env.ofMachine s2.data []) = (reg s2.data .rax == 0) := by
    simp only [SBool.eval, Sym.eval]
    exact test64_eq _
  have hpc3' : s3.pc = Host.addrOf (k + b42Offset) := by
    rw [pc_cond_false hpc3 (by rw [hc41]; simpa using hne), Nat.add_assoc, b41_next]
  -- The frame's bytes from `F` but the out word, kept to `b42`.
  have hnownσ : ∀ p, InRange (F - 8#64) 33896 p → ¬ False → ¬ σ.own p := fun p hp hg ho ↦ by
    rcases hf.2.2.2.2.1 p ho with h | h | h
    · exact h0.2.2.2.1 p (hfr p hp) h
    · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 (hfr p hp)) h
    · exact hg h
  have hkeepF : ∀ p, InRange (F - 8#64) 33896 p → (F - 8#64).toNat + 8 ≤ p.toNat →
      ¬ InRange (F - 8#64 + 544#64) 8 p → s3.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp h8 hno ↦ by
      rw [hd3, hF2.get_eq (hnownσ p hp fun h ↦ hno (hG p h)) (fun h ↦ by
          rw [scratch_iff (by rw [hrsp1]; have := h0.1.1; omega), hrsp1] at h
          omega) id (hF01.stk' h0 (hfr p hp)),
        hs1 p (by omega)]
  have htotf : ∀ i < 3640, σ.own (reg s2.data .rax + BitVec.ofNat 64 i) ∨
      (s1.data.dmem.get? (reg s2.data .rax + BitVec.ofNat 64 i)).isNone := fun i hi ↦
    ((hh.2.2 i hi).1).imp_right fun h ↦ h.elim id False.elim
  have hsb : ∀ p, scratch s1.data S' p → scratchRet m0 S p :=
    fun p h ↦ scratch_below (T := S) h0.1.1 h0.1.2.1 (by rw [hrsp1]; exact hj) hS h
  refine .done _ (.inr ⟨σ2, reg s2.data .rax, hpc3', hrsp3, hreg3 .rax, fun r hr ↦ ?_, hm3.df.trans hdf2, ?_, hl2, hne, hh.2.1,
    fun i hi ↦ by rw [hd3]; exact hh.1 i hi, fun i hi ↦ ⟨(htotf i hi).elim .inl fun h ↦ hF1.fresh_at h, (hh.2.2 i hi).2.1⟩,
    fun i hi ↦ ?_, hkeepF⟩)
  · rw [hreg3, NativeRustcX64.reg, hsv2.1 r hr, ← NativeRustcX64.reg, hreg1 r (by rintro rfl; exact absurd hr (by decide))
      (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))]
  · refine ((hF1.trans hF2).congr hd3).mono (fun p h ↦ ?_) fun _ h ↦ h.elim id id
    rcases h with h | h
    · exact .inl (hfr p (hFr.2 (by omega)))
    · exact .inl (hsb p h)
  · rw [hd3, hzero i (by rw [List.length_replicate]; exact hi), List.getElem_replicate]

/-- **The slot's words and the claim's test** (`b42`): at `b42`, RSP `F`, R12 the worker's slot (`32` bytes of data memory off the frame), the claim's end
`stop` at `F + 248`. The slot holds the box (R15), `65`, the totals (RAX) and `65`; RDI the claim's start (R14); to `b43` when it is below `stop` and to
`b135` when not. The run writes the slot only. -/
theorem slot_store (hp : Placed code k) {C : Conf} {F slot : BitVec 64} {stop : Nat} {s3 : MachineState} (hpc3' : s3.pc = Host.addrOf (k + b42Offset))
    (hrsp3 : rspOf s3.data = F) (hfM : Mapped s3.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hr12s : reg s3.data .r12 = slot) (hslM : Mapped s3.data.dmem slot 32) (hslN : NoWrap slot 32) (hslF : ∀ p, InRange slot 32 p → ¬ InRange (F - 8#64) 33896 p)
    (hstop : WordAt s3.data.dmem (F + 248#64) 8 stop) (hCF : ∀ p, InRange (F - 8#64) 33896 p → C.Rd p) (hCs : ∀ p, InRange slot 32 p → C.Rd p ∧ C.Wr p) :
    Eventually C.tr (fun st' ↦ st'.pc = (if (reg s3.data .r14).toNat < stop then Host.addrOf (k + b43Offset) else Host.addrOf (k + b135Offset)) ∧
      rspOf st'.data = F ∧ reg st'.data .rdi = reg s3.data .r14 ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg s3.data r) ∧
      st'.data.df = s3.data.df ∧ Kept s3.data.dmem st'.data.dmem ∧ SameOutside s3.data.dmem st'.data.dmem (InRange slot 32) ∧
      WordsAt st'.data.dmem slot 4 (fun t ↦ [reg s3.data .r15, 65#64, reg s3.data .rax, 65#64].getD t 0)) s3 := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n :=
    fun n ↦ BitVec.ofInt_natCast 64 n
  let env4 : Env := { Env.ofMachine s3.data [(F - 8#64, 33896), (slot, 32)] with roRegions := [0] }
  have hwf4 : env4.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfM, show NoWrap (F - 8#64) 33896 from hfrN⟩, ⟨hslM, hslN⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 1 := by simp only [env4, List.mem_singleton] at hro; omega
    subst hr1
    have hr0 : r' = 0 := by omega
    subst hr0
    simp only [env4, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    have h := apart_of_not_inRange hfrN (by decide) (by decide) fun i hi h ↦
      hslF _ (inRange_add (n := 32) (by decide) hi) h
    unfold Apart at h ⊢
    exact h.symm
  have hm4 : Match env4 i42S s3.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg s3.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
      exact hrsp3
    · show reg s3.data .r12 = slot + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
      exact hr12s
  have hstop64 : stop < 2 ^ 64 := by
    have h := ProverX64V3Clmul.Pool.GPowers.wordOf_lt s3.data.dmem (F + 248#64) 8
    rw [hstop.2] at h
    exact h
  have h256 : F - 8#64 + BitVec.ofNat 64 256 = F + 248#64 := by bv_omega
  have hl4 : env4.load 0 256 8 = BitVec.ofNat 64 stop := by
    refine load_of_word (b := F - 8#64) (l := 33896) rfl ?_
    show WordAt s3.data.dmem _ 8 stop
    rw [h256]
    exact hstop
  obtain ⟨hx42, hm42, hrdi42, hrsp42, hr1242, hk42⟩ := i42_out
  refine exec_atC (b42_in_code.trans hp.1 (by decide)) (hx42 ▸ i42.run) hwf4
    (fun _ h ↦ by cases h) (envIn_regs ⟨⟨wr_all hCF (Nat.le_refl _) (by decide), .inl (by simp [env4])⟩,
      ⟨wr_all (fun p h ↦ (hCs p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCs p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) hpc3' hm4 fun s4 hm4' hpc4 ↦ ?_
  have hreg4 : ∀ r, r ≠ .rdi → r ≠ .rsp → r ≠ .r12 → reg s4.data r = reg s3.data r :=
    fun r h1 h2 h3 ↦ by
      rw [NativeRustcX64.reg, hm4'.regs r _ (hk42 r (mem_allRegs r) (all_ne3 h1 h2 h3))]
      rfl
  have hrsp4 : rspOf s4.data = F := by
    show reg s4.data .rsp = _
    rw [NativeRustcX64.reg, hm4'.regs .rsp _ hrsp42]
    show F - 8#64 + BitVec.ofInt 64 8 = F
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
  have hr144 : reg s4.data .r12 = slot := by
    rw [NativeRustcX64.reg, hm4'.regs .r12 _ hr1242]
    show slot + BitVec.ofInt 64 0 = slot
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hcsne : ∀ r, calleeSaved r = true → r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rsp := fun r hr ↦
    ⟨by rintro rfl; exact absurd hr (by decide), by rintro rfl; exact absurd hr (by decide),
      by rintro rfl; exact absurd hr (by decide)⟩
  have hrdi4 : reg s4.data .rdi = reg s3.data .r14 := by
    rw [NativeRustcX64.reg, hm4'.regs .rdi _ hrdi42]
    rfl
  -- The slot's writes.
  have hs4 : SameOutside s3.data.dmem s4.data.dmem (InRange slot 32) := fun p hp ↦
    hm4'.get?_mem0_ro hwf4 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hm42] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [ProverX64V3Clmul.Runtime.inRange_iff hslN]
      rcases hw with rfl | rfl | rfl | rfl <;>
        simp only [env4, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
        simp only at h1 h2 <;> omega)
  have hslw : WordsAt s4.data.dmem slot 4
      (fun t ↦ [reg s3.data .r15, 65#64, reg s3.data .rax, 65#64].getD t 0) := fun t ht ↦ by
    have hw := ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt
      (hm4'.bytesAt_write (r := 1) (o := 8 * t) (n := 8) rfl (by omega) (i42_slot t ht))
    have hv : ([Sym.reg .r15, .lit 65, .reg .rax, .lit 65].getD t (.lit 0)).eval env4 =
        [reg s3.data .r15, 65#64, reg s3.data .rax, 65#64].getD t 0 := by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
      all_goals rfl
    rwa [hv] at hw
  -- The claim's test.
  have hc42 : (SBool.not (.cmp .ult .W64 (.reg .r14) (.load 0 256 8))).eval env4 =
      !decide ((reg s3.data .r14).toNat < stop) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl4, BitVec.ult]
    rw [show env4.regs .r14 = reg s3.data .r14 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop64]
  have hpc4' : s4.pc = if (reg s3.data .r14).toNat < stop then Host.addrOf (k + b43Offset)
      else Host.addrOf (k + b135Offset) := by
    by_cases hlt : (reg s3.data .r14).toNat < stop
    · simp only [hlt, ↓reduceIte]
      rw [pc_cond_false hpc4 (by rw [hc42]; simp [hlt]), Nat.add_assoc, b42_next]
    · simp only [hlt, ↓reduceIte]
      rw [← label_157_eq hp]
      exact pc_cond_true hpc4 (by rw [hc42]; simp [hlt])
  refine .done _ ⟨hpc4', hrsp4, hrdi4, fun r hr ↦ ?_, hm4'.df, hm4'.kept_ro hwf4, hs4, hslw⟩
  by_cases h12 : r = .r12
  · subst h12
    rw [hr144, hr12s]
  · exact hreg4 r (hcsne r hr).1 (hcsne r hr).2.2 h12

end

end ProverX64V3Clmul.KeccakGkr.Skip
