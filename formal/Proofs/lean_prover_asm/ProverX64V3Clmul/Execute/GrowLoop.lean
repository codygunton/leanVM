module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.GrowOneAlloc
public import ProverX64V3Clmul.Execute.GrowStep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Mem::grow`'s loop and contract (x86-64)

The loop's walks from `Grow.lean`, run on what the run keeps (`Carry`, `GrowRun.lean`; its steps
in `GrowStep.lean`):

- `head_step`: from the loop's head (`Head`), the call of `calloc`, to the state after it
  (`Called`): RAX a new page, which the run keeps as its last, or null;
- `post_step`: from there, `handle_alloc_error` (a stop) when RAX is null; otherwise the store
  (`Store`), the table grown by `grow_one` first when it is full (or a stop, from `grow_one`);
- `store_step`: the page stored, then the return when the table covers `idx`, or the head again.

`loop` chains them by induction on the pages left, and `grow_spec` adds the entry (`entry_step`):
`Mem::grow` meets `GrowSpec` given `calloc`'s and `grow_one`'s contracts.
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.MemGrow ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.KeccakGkr (Frame Frame.congr toNat_add_of_lt scratchRet_iff not_isNone_of_isSome)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)

/-! ## Generic facts -/

public section

/-- A table's block list holds at most one block, so it is pairwise anything. -/
theorem block_pairwise {hv : VecHdr} {R : Region → Region → Prop} : (hv.block 8).Pairwise R := by
  unfold VecHdr.block
  split <;> simp

/-- Three groups of regions, each not wrapping, pairwise apart. -/
theorem disjoint_cons2 {x y : Region} {bs : List Region} (hx : NoWrap x.1 x.2) (hy : NoWrap y.1 y.2)
    (hbs : ∀ b ∈ bs, NoWrap b.1 b.2) (hxy : Apart x.1 x.2 y.1 y.2)
    (hxb : ∀ b ∈ bs, Apart x.1 x.2 b.1 b.2) (hyb : ∀ b ∈ bs, Apart y.1 y.2 b.1 b.2)
    (hbb : bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : Disjoint (x :: y :: bs) := by
  refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun r hr ↦ ?_) (List.Pairwise.cons hyb hbb)⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hx
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hy
    · exact hbs r hr
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hxy
    · exact hxb r hr

/-- `8` as the walks write it. -/
theorem ofInt_eight : BitVec.ofInt 64 8 = 8#64 := by decide

/-- **The return address pushed by a call**: the only write of a walk that ends in a call, below
the frame. -/
theorem written_ret {env : Env} {Sy : SState} (hmem : Sy.mem = [⟨0, 0, 8, .retAddr⟩]) {b : BitVec 64}
    {n : Nat} (hb : env.regions[0]? = some (b, n)) (hnw : b.toNat + 8 ≤ 2 ^ 64) {p : BitVec 64}
    (hw : Written env Sy p) : InRange b 8 p := by
  obtain ⟨w, hwm, b', sz, hb', h1, h2⟩ := hw
  rw [hmem, List.mem_singleton] at hwm
  subst hwm
  rw [hb] at hb'
  cases hb'
  rw [inRange_iff hnw]
  exact ⟨by simpa using h1, by simpa using h2⟩

end

/-! ## The environments of the walks -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData}

/-- At the loop's head: the frame, `calloc`'s return past its call (37). -/
abbrev headEnv (k : Nat) (m0 d : MachineData) : Env :=
  Env.ofMachine d [(stackBelow m0 growFrame, growFrame + 8)] (fun _ ↦ 0) (Host.addrOf (k + 37)).toBitVec

/-- After `calloc`: the frame and the `Mem`'s page table, `grow_one`'s return past its call (44). -/
abbrev postEnv (k : Nat) (m0 d : MachineData) : Env :=
  Env.ofMachine d [(stackBelow m0 growFrame, growFrame + 8), (reg m0 .rdi, 24)] (fun _ ↦ 0)
    (Host.addrOf (k + 44)).toBitVec

/-- At `calloc`'s failure: the frame, `handle_alloc_error`'s return past its call (49). -/
abbrev failEnv (k : Nat) (m0 d : MachineData) : Env :=
  Env.ofMachine d [(stackBelow m0 growFrame, growFrame + 8)] (fun _ ↦ 0) (Host.addrOf (k + 49)).toBitVec

/-- The table's slot at `len0 + n`. -/
abbrev slotOf (hv : VecHdr) (len0 n : Nat) : BitVec 64 := hv.ptr + BitVec.ofNat 64 (8 * (len0 + n))

/-- At the store: the frame, the page table, the slot. -/
abbrev storeEnv (m0 d : MachineData) (hv : VecHdr) (len0 n : Nat) : Env :=
  frameEnv m0 d growFrame [(reg m0 .rdi, 24), (slotOf hv len0 n, 8)]

/-- The frame is data memory wherever the entry's memory is kept, and does not wrap around. -/
theorem GrowPre.frame_ok (h : GrowPre rt S σ0 h0 len0 m0) {d : DataMem} (hk : Locals S m0 d) :
    Mapped d (stackBelow m0 growFrame) (growFrame + 8) ∧ NoWrap (stackBelow m0 growFrame) (growFrame + 8) :=
  have hs := ProverX64V3Clmul.Runtime.StackOk.mono (S' := growFrame) h.rt.1 (by omega)
  ⟨fun i hi ↦ hk _ (.inr (by
    have hT := h.T'
    have htop := h.top
    have hfr := h.frame
    unfold growFrame at hi
    rw [scratchRet_iff h.T htop, toNat_add_of_lt (by rw [hfr]; omega), hfr]
    unfold growFrame
    omega)), frame_noWrap hs⟩

/-- The page table is data memory wherever the entry's memory is kept, and does not wrap around. -/
theorem GrowPre.table_ok (h : GrowPre rt S σ0 h0 len0 m0) {d : DataMem} (hk : Locals S m0 d) :
    Mapped d (reg m0 .rdi) 24 ∧ NoWrap (reg m0 .rdi) 24 :=
  ⟨fun i hi ↦ hk _ (.inl (ProverX64V3Clmul.Runtime.inRange_add (by unfold memBytes; omega)
    (by unfold memBytes; omega))), by
    have := h.memNoWrap; unfold NoWrap memBytes at *; omega⟩

/-- The frame and the page table are apart. -/
theorem GrowPre.frame_table (h : GrowPre rt S σ0 h0 len0 m0) :
    Apart (stackBelow m0 growFrame) (growFrame + 8) (reg m0 .rdi) 24 := by
  have hms := h.memStack
  have hfr := h.frame
  unfold Apart at hms ⊢
  rw [KeccakGkr.toNat_sub_of_le h.T] at hms
  rw [hfr]
  unfold growFrame memBytes at *
  omega

theorem headEnv_wf (h : GrowPre rt S σ0 h0 len0 m0) {d : MachineData} (hk : Locals S m0 d.dmem) :
    (headEnv k m0 d).WFRo :=
  (Env.wf_of (env := headEnv k m0 d) ⟨h.frame_ok hk, trivial⟩ (List.pairwise_singleton _ _)).toWFRo

theorem failEnv_wf (h : GrowPre rt S σ0 h0 len0 m0) {d : MachineData} (hk : Locals S m0 d.dmem) :
    (failEnv k m0 d).WFRo :=
  (Env.wf_of (env := failEnv k m0 d) ⟨h.frame_ok hk, trivial⟩ (List.pairwise_singleton _ _)).toWFRo

theorem postEnv_wf (h : GrowPre rt S σ0 h0 len0 m0) {d : MachineData} (hk : Locals S m0 d.dmem) :
    (postEnv k m0 d).WFRo :=
  (Env.wf_of (env := postEnv k m0 d) ⟨h.frame_ok hk, h.table_ok hk, trivial⟩
    (List.Pairwise.cons (fun _ hr ↦ by rw [List.mem_singleton.1 hr]; exact h.frame_table)
      (List.pairwise_singleton _ _))).toWFRo

/-- RSP 8 above the frame's base, as the walks have it. -/
theorem ptr8_eval (d : MachineData) (b : BitVec 64) (n : Nat) (rest : List (BitVec 64 × Nat))
    (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (Sym.ptr 0 8).eval (Env.ofMachine d ((b, n) :: rest) vars ret) = b + 8#64 := by
  show b + BitVec.ofInt 64 8 = _
  rw [ofInt_eight]

/-- The frame's lowest 8 bytes do not wrap around. -/
theorem GrowPre.base_noWrap (h : GrowPre rt S σ0 h0 len0 m0) :
    (stackBelow m0 growFrame).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := (h.frame_ok (d := m0.dmem) fun _ hq ↦ hq.elim (isSome_of_mapped h.mem) h.stack_mapped).2
  unfold NoWrap at h1
  exact le_trans (Nat.add_le_add_left (by decide : 8 ≤ growFrame + 8) _) h1

end

/-! ## `calloc` -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData}

/-- **After `calloc`**, at 37, `n` pages stored: RAX null, or a new page that the run keeps as the
last of `ps ++ [RAX]`. -/
structure Called (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (h0 : VecHdr) (len0 : Nat)
    (m0 : MachineData) (n : Nat) (hv : VecHdr) (ps : List (BitVec 64)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  rsp : rspOf st.data = stackBelow m0 growFrame + 8#64
  r14 : reg st.data .r14 = reg m0 .rdi
  r12 : reg st.data .r12 = BitVec.ofNat 64 (len0 + n)
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((reg m0 .rsi).toNat / 65536 + 1)
  r13 : reg st.data .r13 = (Kraken.label! "calloc").toBitVec
  rbp : reg st.data .rbp = reg m0 .rbp
  df : st.data.df = false
  len : ps.length = n
  more : len0 + n ≤ (reg m0 .rsi).toNat / 65536
  kept : Locals S m0 st.data.dmem
  res : reg st.data .rax = 0 ∧ Host.refuses ∨
    ∃ σ, reg st.data .rax ≠ 0 ∧ Carry rt S σ0 h0 len0 m0 n σ hv (ps ++ [reg st.data .rax]) st.data

/-- **The call of `calloc`**, from the loop's head. -/
theorem head_step (hp : Placed code k) (h : GrowPre rt S σ0 h0 len0 m0) (hcalloc : CallocSpec rt S)
    {n : Nat} {σ : RtState} {hv : VecHdr} {ps : List (BitVec 64)} {st : MachineState}
    (H : Head k rt S σ0 h0 len0 m0 n σ hv ps st) :
    Eventually (step1 Host.exe) (Called k rt S σ0 h0 len0 m0 n hv ps) st := by
  have hwf := headEnv_wf (k := k) h (d := st.data) (H.c.locals h)
  have hm0 : Match (headEnv k m0 st.data) headS st.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨H.rsp.trans (ptr8_eval _ _ _ _ _ _).symm, H.r13, trivial⟩ trivial trivial trivial
  refine walk_then hp wHead hwf ⟨rfl, trivial⟩ H.pc hm0 ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hrsp, hrdi, hrsi, -⟩ := head_regs
  have hr1 : rspOf st1.data = stackBelow m0 growFrame :=
    (hm.regs .rsp _ hrsp).trans (add_ofInt_zero' _)
  have hsv1 := saved_ro hm0 hm hwf rfl head_keeps
  have hso1 : SameOutside st.data.dmem st1.data.dmem (InRange (stackBelow m0 growFrame) 8) :=
    fun p hp ↦ hm.get?_mem0_ro hwf fun hw ↦ hp (written_ret head_mem rfl h.base_noWrap hw)
  have c1 := H.c.push h hr1 hsv1.2 hso1
  have hdf1 : st1.data.df = false := hm.df.trans H.df
  have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = pageBytes := by
    have e1 : reg st1.data .rdi = _ := hm.regs .rdi _ hrdi
    have e2 : reg st1.data .rsi = _ := hm.regs .rsi _ hrsi
    rw [e1, e2]
    simp only [Sym.eval, BitVec.toNat_ofNat]
    unfold pageBytes
    norm_num
  refine call_leaf (env := headEnv k m0 st.data) hpc (hcalloc σ)
    ⟨h.rtPre c1.fr hr1, by rw [hn]; decide, (by call_rule hdf1)⟩
    fun st2 hpc2 hrsp2 ⟨⟨σ', hal, hz⟩, hdf2⟩ ↦ .done _ ?_
  have hreg : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr ↦
    (hal.1.1.1 r hr).trans (hsv1.1 r hr)
  refine ⟨hpc2, by rw [hrsp2, hr1], (hreg .r14 rfl).trans H.r14, (hreg .r12 rfl).trans H.r12,
    (hreg .rbx rfl).trans H.rbx, (hreg .r13 rfl).trans H.r13, (hreg .rbp rfl).trans H.rbp, hdf2,
    H.len, H.more, fun p hp ↦ hal.1.1.2 _ (fun ho ↦ hp.elim
      (fun hp ↦ c1.mem_not_own hp (ho.resolve_right id)) fun hp ↦ (c1.stack_ok h hp).1 (ho.resolve_right id))
      (c1.locals h p hp), ?_⟩
  by_cases hp0 : reg st2.data .rax = 0
  · exact .inl ⟨hp0, hal.2.1.elim (·.2.2) fun e ↦ absurd hp0 e.1⟩
  · rcases hal.2.1 with ⟨h0', -⟩ | ⟨-, hh, -, hl⟩
    · exact absurd h0' hp0
    · rw [hn] at hh hl
      have hz' := (hz hp0).2
      rw [hn] at hz'
      exact .inr ⟨σ', hp0, c1.calloc h hr1 hal.1 hh hl hz'⟩

end

/-! ## After `calloc` -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData} {n : Nat} {σ : RtState} {hv : VecHdr} {ps : List (BitVec 64)}

/-- **What the run keeps, at memory equal.** -/
theorem Carry.congr (h : GrowPre rt S σ0 h0 len0 m0) {d d' : MachineData}
    (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) (hd : d'.dmem = d.dmem) :
    Carry rt S σ0 h0 len0 m0 n σ hv ps d' :=
  c.extend h (c.fr.congr hd) (fun q _ ↦ by rw [hd])
    (fun i hi ↦ ⟨hi, rfl⟩) le_rfl (fun i hi hle ↦ absurd hi (by omega)) (fun b hb ↦ hb) c.liveIff
    c.fresh (fun i hi hle ↦ absurd hi (by omega)) (fun i hi hle ↦ absurd hi (by omega)) c.memOwn
    c.memLive c.nodup

/-- **`grow_one`'s precondition** at its call, RSP at the frame's base and RDI the `Mem`. -/
theorem Carry.growOnePre (h : GrowPre rt S σ0 h0 len0 m0) {d : MachineData}
    (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) (hr : rspOf d = stackBelow m0 growFrame)
    (hrdi : reg d .rdi = reg m0 .rdi) (hdf : d.df = false) : GrowOnePreFor 8 rt S σ hv d := by
  have hT := h.T'
  have htop := h.top
  have hfr := h.frame
  have hmnw := h.memNoWrap
  have hms := h.memStack
  unfold NoWrap memBytes at hmnw
  unfold Apart at hms
  rw [KeccakGkr.toNat_sub_of_le h.T] at hms
  have hsr : (rspOf d - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 48 - S := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [hr, hfr]; omega), hr, hfr]
  unfold growFrame memBytes at *
  unfold GrowOnePreFor
  rw [hrdi]
  refine ⟨(by call_rule hdf), h.rtPre c.fr hr, c.hdr, c.cap, c.live, disjoint_cons2
    (show NoWrap (reg m0 .rdi) 16 by unfold NoWrap; omega)
    (by unfold stackRegion NoWrap; dsimp only; rw [hsr]; omega) (fun b hb ↦ (c.live b hb).2.2)
    (show Apart (reg m0 .rdi) 16 (rspOf d - BitVec.ofNat 64 S) (S + 8) by unfold Apart; rw [hsr]; omega)
    (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    block_pairwise, fun q ⟨r, hr', hq⟩ ↦ c.memOwn q ⟨_, List.mem_singleton_self _, ?_⟩,
    fun l hl i hi hq ↦ h.memGot l hl i hi ?_⟩
  · have := c.memLive b (c.live b hb).1 (block_pos hb)
    unfold Apart at this ⊢
    unfold memBytes at this
    dsimp only
    omega
  · have := c.blockStack b hb
    unfold Apart at this
    unfold stackRegion Apart
    rw [KeccakGkr.toNat_sub_of_le h.T] at this
    dsimp only
    rw [hsr]
    unfold growFrame at this
    omega
  · rw [List.mem_singleton.1 hr'] at hq
    show InRange (reg m0 .rdi) 744 q
    unfold InRange at hq ⊢
    dsimp only at hq
    omega
  · unfold InRange at hq ⊢
    unfold memBytes
    omega

/-- The test of `calloc`'s result. -/
theorem zero_eval {env : Env} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
      (env.regs .rax == 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

/-- **After `calloc`**: `handle_alloc_error` (a stop) when RAX is null; otherwise the store, after
`grow_one` (which may stop) when the table is full. -/
theorem post_step (hp : Placed code k) (h : GrowPre rt S σ0 h0 len0 m0)
    (hgrow : GrowOneAbortFor cellGrowOneSym 8 8 rt S) {st : MachineState}
    (C : Called k rt S σ0 h0 len0 m0 n hv ps st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ σ hv' ps', Store k rt S σ0 h0 len0 m0 n σ hv' ps' st') st := by
  have hwf := postEnv_wf (k := k) h (d := st.data) C.kept
  have hm0 : Match (postEnv k m0 st.data) postS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨C.rsp.trans (ptr8_eval _ _ _ _ _ _).symm, C.r14.trans (add_ofInt_zero' _).symm, C.r13, trivial⟩
      trivial trivial trivial
  -- The run's state when RAX is a page.
  have hcarry : (postEnv k m0 st.data).regs .rax ≠ 0 →
      ∃ σ, Carry rt S σ0 h0 len0 m0 n σ hv (ps ++ [reg st.data .rax]) st.data := fun hne ↦
    C.res.elim (fun h0' ↦ absurd h0'.1 hne) fun ⟨σ, _, c⟩ ↦ ⟨σ, c⟩
  have hne : ∀ {b}, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (postEnv k m0 st.data) = b → b = false → (postEnv k m0 st.data).regs .rax ≠ 0 :=
    fun hc hb hz ↦ by rw [zero_eval, hz, hb] at hc; exact absurd hc (by decide)
  have hlast : (ps ++ [reg st.data .rax])[n]? = some (reg st.data .rax) := by
    rw [List.getElem?_append_right (by rw [C.len]), C.len, Nat.sub_self]
    rfl
  refine walk_then hp wPost hwf ⟨trivial, trivial, rfl, trivial⟩ C.pc hm0
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, ⟨hc1, hc2, _⟩, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, ⟨hc1, hc2, _⟩, hpc⟩ ↦ ?_, trivial⟩
  · -- RAX null: `handle_alloc_error`.
    have href : Host.refuses := by
      have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (postEnv k m0 st.data) = true := hc.1
      rw [zero_eval] at h0
      exact C.res.elim (·.2) fun ⟨_, h, _⟩ ↦ absurd (beq_iff_eq.mp h0) h
    have hk1 : Locals S m0 st1.data.dmem := fun p hp ↦ hm.kept_ro hwf p (C.kept p hp)
    have hwf1 := failEnv_wf (k := k) h (d := st1.data) hk1
    have hm1 : Match (failEnv k m0 st1.data) failS st1.data :=
      match_ofMachine ⟨rfl, trivial⟩
        ⟨(hm.regs .rsp _ fail_rsp).trans rfl, trivial⟩ trivial trivial trivial
    exact walk_then hp wFail hwf1 ⟨rfl, trivial⟩ hpc hm1
      ⟨fun st2 ⟨_, _, hpc2⟩ ↦ .done _ (.inl (.of_alloc hpc2.1 href)), trivial⟩
  · -- A page, room in the table: the store.
    obtain ⟨σ, c⟩ := hcarry (hne hc2 rfl)
    obtain ⟨hrsp, hr15, -⟩ := post_regs
    obtain ⟨hrbp, hr12, hrbx, hr14, hr13, -⟩ := post_regs'
    have hroom : len0 + n < hv.cap.toNat := by
      have hcap := lt_of_wordAt8 c.hdr.1
      have hle := c.le
      have hl : (postEnv k m0 st.data).load 1 0 8 = BitVec.ofNat 64 hv.cap.toNat :=
        load_word (by rw [add_ofNat_zero']; exact c.hdr.1)
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hc1
      have hr : (postEnv k m0 st.data).regs .r12 = BitVec.ofNat 64 (len0 + n) := C.r12
      rw [hr] at hc1
      have : len0 + n ≠ hv.cap.toNat := fun he ↦ hc1 (by rw [he])
      omega
    refine .done _ (.inr ⟨σ, hv, ps ++ [reg st.data .rax], hpc,
      (hm.regs .rsp _ hrsp).trans (ptr8_eval _ _ _ _ _ _),
      (hm.regs .r14 _ hr14).trans (add_ofInt_zero' _), (hm.regs .r12 _ hr12).trans C.r12,
      (hm.regs .rbx _ hrbx).trans C.rbx, hm.regs .r13 _ hr13,
      by rw [hlast]; exact congrArg some (hm.regs .r15 _ hr15).symm,
      (hm.regs .rbp _ hrbp).trans C.rbp, hm.df.trans C.df, by simp [C.len], C.more, hroom,
      c.congr h (hm.dmem_eq_ro hwf post_mem.1)⟩)
  · -- A page, the table full: `grow_one`, then the store.
    obtain ⟨σ, c⟩ := hcarry (hne hc2 rfl)
    obtain ⟨-, -, hrsp, hrdi, hr15, hgrsp⟩ := post_regs
    obtain ⟨-, -, -, -, -, hrbp, hr12, hrbx, hr14, hr13, hgrbp, hgr12, hgrbx, hgr14, hgr13, hgr15⟩ :=
      post_regs'
    have hfull : len0 + n = hv.cap.toNat := by
      have hcap := lt_of_wordAt8 c.hdr.1
      have hl : (postEnv k m0 st.data).load 1 0 8 = BitVec.ofNat 64 hv.cap.toNat :=
        load_word (by rw [add_ofNat_zero']; exact c.hdr.1)
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl, Bool.not_eq_false',
        beq_iff_eq] at hc1
      have hr : (postEnv k m0 st.data).regs .r12 = BitVec.ofNat 64 (len0 + n) := C.r12
      rw [hr] at hc1
      exact (ofNat_inj (by have := c.le; omega) hcap).1 hc1
    have hr3 : rspOf st1.data = stackBelow m0 growFrame :=
      (hm.regs .rsp _ hrsp).trans (add_ofInt_zero' _)
    have hrdi3 : reg st1.data .rdi = reg m0 .rdi := (hm.regs .rdi _ hrdi).trans (add_ofInt_zero' _)
    have hso3 : SameOutside st.data.dmem st1.data.dmem (InRange (stackBelow m0 growFrame) 8) :=
      fun p hp ↦ hm.get?_mem0_ro hwf fun hw ↦ hp (written_ret post_mem.2.1 rfl h.base_noWrap hw)
    have c3 := c.push h hr3 (hm.kept_ro hwf) hso3
    have hdf3 : st1.data.df = false := hm.df.trans C.df
    refine call_leafS (env := postEnv k m0 st.data) (Stp := AllocAbort) hpc (hgrow σ hv)
      ⟨c3.growOnePre h hr3 hrdi3 hdf3, by
        have h1 := C.more
        have h2 := h.idx
        unfold GrowFits
        omega⟩ (fun st4 hpc4 hrsp4 hpost ↦ ?_) fun st' hs ↦ .done _ (.inl hs)
    obtain ⟨σ', h', hrt, hhdr, hcapEq, hcap, hal, hlive, hcopy, hl, hmv, hown, -, -, hdf4⟩ := hpost
    rw [hrdi3] at hrt hhdr hown
    have c4 := c3.regrow h hr3 hrt hhdr (by rw [hcapEq]; omega) hcap hlive hcopy hl hmv hown hal
    have hreg : ∀ r, calleeSaved r = true → reg st4.data r = reg st1.data r := fun r hr ↦
      hrt.1.1 r hr
    have hk4 : Locals S m0 st4.data.dmem := c4.locals h
    have hwf4 := postEnv_wf (k := k) h (d := st4.data) hk4
    have hm4 : Match (postEnv k m0 st4.data) postS st4.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩
        ⟨hrsp4.trans (by rw [hr3]; exact (ptr8_eval _ _ _ _ _ _).symm),
          ((hreg .r14 rfl).trans ((hm.regs .r14 _ hr14).trans (add_ofInt_zero' _))).trans
            (add_ofInt_zero' _).symm,
          (hreg .r13 rfl).trans (hm.regs .r13 _ hr13), trivial⟩
        trivial trivial trivial
    refine walk_then hp wGrown hwf4 ⟨trivial, trivial⟩ hpc4 hm4
      ⟨fun st5 ⟨hm5, _, hpc5⟩ ↦ .done _ (.inr ⟨σ', h', ps ++ [reg st.data .rax], hpc5,
        (hm5.regs .rsp _ hgrsp).trans (ptr8_eval _ _ _ _ _ _),
        (hm5.regs .r14 _ hgr14).trans (add_ofInt_zero' _),
        (hm5.regs .r12 _ hgr12).trans ((hreg .r12 rfl).trans ((hm.regs .r12 _ hr12).trans C.r12)),
        (hm5.regs .rbx _ hgrbx).trans ((hreg .rbx rfl).trans ((hm.regs .rbx _ hrbx).trans C.rbx)),
        hm5.regs .r13 _ hgr13,
        by rw [hlast]; exact congrArg some ((hm5.regs .r15 _ hgr15).trans
          ((hreg .r15 rfl).trans (hm.regs .r15 _ hr15))).symm,
        (hm5.regs .rbp _ hgrbp).trans ((hreg .rbp rfl).trans ((hm.regs .rbp _ hrbp).trans C.rbp)),
        hm5.df.trans hdf4, by simp [C.len], C.more, by rw [hcapEq]; omega,
        c4.congr h (hm5.dmem_eq_ro hwf4 post_mem.2.2)⟩), trivial⟩


/-! ## The store -/

/-- **The store** of the page, then the return when the table covers `idx`, or the loop's head
again. -/
theorem store_step (hp : Placed code k) (h : GrowPre rt S σ0 h0 len0 m0) {st : MachineState}
    (St : Store k rt S σ0 h0 len0 m0 n σ hv ps st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S σ0 h0 len0 m0 st' ∨
      ∃ σ hv ps, Head k rt S σ0 h0 len0 m0 (n + 1) σ hv ps st') st := by
  have c := St.c
  have hT := h.T'
  have htop := h.top
  have hfr := h.frame
  have hmnw := h.memNoWrap
  have hms := h.memStack
  unfold NoWrap memBytes at hmnw
  unfold Apart at hms
  rw [KeccakGkr.toNat_sub_of_le h.T] at hms
  have hroom := St.room
  have hcap := c.cap
  have hn : n < ps.length := by rw [St.len]; omega
  have hc : hv.cap ≠ 0 := fun hc ↦ by rw [hc] at hroom; simp at hroom
  have hbm : (hv.ptr, 8 * hv.cap.toNat) ∈ hv.block 8 := by
    simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
  have hbnw := (c.live _ hbm).2.2
  have hbs := c.blockStack _ hbm
  have hbmem := c.memLive _ (c.live _ hbm).1 (block_pos hbm)
  unfold NoWrap at hbnw
  unfold Apart at hbs hbmem
  rw [KeccakGkr.toNat_sub_of_le h.T] at hbs
  dsimp only at hbnw hbs hbmem
  have hsl : (slotOf hv len0 n).toNat = hv.ptr.toNat + 8 * (len0 + n) := toNat_add_of_lt (by omega)
  have h16 : (reg m0 .rdi + 16#64).toNat = (reg m0 .rdi).toNat + 16 := toNat_add_of_lt (i := 16) (by omega)
  have hk0 := c.locals h
  have hwf : (storeEnv m0 st.data hv len0 n).WFRo := by
    refine (Env.wf_of (env := storeEnv m0 st.data hv len0 n) ⟨h.frame_ok hk0, h.table_ok hk0,
      ⟨fun i hi ↦ ?_, show NoWrap (slotOf hv len0 n) 8 by unfold NoWrap; rw [hsl]; omega⟩, trivial⟩ ?_).toWFRo
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (c.live _ hbm).2.1 _ (by dsimp only; omega)
    · simp only [Env.ofMachine, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
        implies_true]
      refine ⟨⟨h.frame_table, ?_⟩, ?_⟩ <;> unfold Apart <;> rw [hsl]
      · rw [hfr]
        unfold growFrame at *
        omega
      · unfold memBytes at hbmem
        omega
  have hm0 : Match (storeEnv m0 st.data hv len0 n) storeS st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨St.rsp.trans (ptr8_eval _ _ _ _ _ _).symm, St.r14.trans (add_ofInt_zero' _).symm, St.r13, trivial⟩
      trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 ((storeEnv m0 st.data hv len0 n).load 1 8 8)
      (BinOp.apply .mul .W64 (reg st.data .r12) (BitVec.ofNat 64 8)) = slotOf hv len0 n + BitVec.ofInt 64 0
    rw [load_word (v := hv.ptr.toNat) c.hdr.2, St.r12, mul8_eval, add64_eval, add_ofInt_zero',
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hps : ps[n] = reg st.data .r15 := by
    have := St.r15
    rw [List.getElem?_eq_getElem hn] at this
    exact Option.some.inj this
  have hr12 : (Sym.bin .add .W64 (.reg .r12) (.lit 1)).eval (storeEnv m0 st.data hv len0 n) =
      BitVec.ofNat 64 (len0 + (n + 1)) := by
    show BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = _
    rw [St.r12, add64_eval, ← BitVec.ofNat_add, Nat.add_assoc]
  have hlt : len0 + (n + 1) < 2 ^ 64 := by omega
  -- What both leaves keep: the page stored, the length one more.
  have common : ∀ {Sy : SState} {st' : MachineState}, Match (storeEnv m0 st.data hv len0 n) Sy st'.data →
      Sy.mem = wStore.S0.mem → Carry rt S σ0 h0 len0 m0 (n + 1) σ hv ps st'.data := by
    intro Sy st' hm hmem
    have hso : SameOutside st.data.dmem st'.data.dmem (fun q ↦ InRange (reg m0 .rdi + 16#64) 8 q ∨
        InRange (slotOf hv len0 n) 8 q) := fun q hq ↦ hm.get?_mem0_ro hwf fun hw ↦ hq (by
      obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
      rw [hmem, store_mem.1] at hwm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      rcases hwm with rfl | rfl <;>
        simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb <;>
        obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
      · exact .inl ((inRange_iff (by rw [h16]; omega)).2 (by rw [h16]; omega))
      · exact .inr ((inRange_iff (by rw [hsl]; omega)).2 (by rw [hsl]; omega)))
    have hlenW := wordAt_of_byteOf (hm.bytesAt_write (r := 1) (o := 16) (n := 8)
      (v := .bin .add .W64 (.reg .r12) (.lit 1)) rfl (by decide) fun i hi ↦ by
        rw [hmem, store_mem.1]; interval_cases i <;> rfl)
    rw [hr12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hlenW
    have hslot := wordAt_of_byteOf (hm.bytesAt_write (r := 2) (o := 0) (n := 8) (v := .reg .r15) rfl
      (by decide) fun i hi ↦ by rw [hmem, store_mem.1]; interval_cases i <;> rfl)
    rw [add_ofNat_zero'] at hslot
    exact c.store h hn hroom (hm.kept_ro hwf) hso hlenW (by rw [hps]; exact hslot)
  have hcond : ∀ b, (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r12) (.lit 1))).eval
      (storeEnv m0 st.data hv len0 n) = b →
      (b = true ↔ (reg m0 .rsi).toNat / 65536 + 1 = len0 + (n + 1)) := fun b hb ↦ by
    rw [← hb]
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [show (Sym.reg .rbx).eval (storeEnv m0 st.data hv len0 n) = _ from St.rbx, hr12, beq_iff_eq,
      ofNat_inj (by have := h.idx; omega) hlt]
  refine walk_then hp wStore hwf ⟨trivial, trivial, trivial⟩ St.pc hm0
    ⟨fun st' ⟨hm, ⟨hc1, _⟩, hpc⟩ ↦ ?_, fun st' ⟨hm, ⟨hc1, _⟩, hpc⟩ ↦ ?_, trivial⟩
  · -- The table covers `idx`: the return.
    have he := (hcond _ hc1).1 rfl
    obtain ⟨-, -, hrsp, hrbx, hr12', hr13, hr14, hr15⟩ := store_regs
    have hrbp := store_regs'.2.2.2.2
    have hld : ∀ x ∈ saved, (storeEnv m0 st.data hv len0 n).load 0 x.1 8 = reg m0 x.2 :=
      fun x hx ↦ by rw [load_word (c.saves x hx), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine .done _ (.inl ⟨hpc.trans (load_ret (ProverX64V3Clmul.Runtime.StackOk.mono (S' := growFrame)
      h.rt.1 (by omega)) c.ret), (hm.regs .rsp _ hrsp).trans (frame_rsp growFrame 8),
      post_of_carry h (common hm rfl) St.len (by have := St.more; unfold pagesTo; split <;> omega)
      (fun r hr ↦ ?_) (hm.df.trans St.df)⟩)
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm.regs .rbx _ hrbx).trans (hld (8, .rbx) (by simp [saved]))
    · exact (hm.regs .rbp _ hrbp).trans St.rbp
    · exact (hm.regs .r12 _ hr12').trans (hld (16, .r12) (by simp [saved]))
    · exact (hm.regs .r13 _ hr13).trans (hld (24, .r13) (by simp [saved]))
    · exact (hm.regs .r14 _ hr14).trans (hld (32, .r14) (by simp [saved]))
    · exact (hm.regs .r15 _ hr15).trans (hld (40, .r15) (by simp [saved]))
  · -- Another page to come: the loop's head.
    have hne : (reg m0 .rsi).toNat / 65536 + 1 ≠ len0 + (n + 1) := fun he ↦ by
      have := (hcond _ hc1).2 he
      exact absurd this (by decide)
    obtain ⟨hrsp, hr12', -⟩ := store_regs
    obtain ⟨hrbp, hrbx, hr14, hr13, -⟩ := store_regs'
    exact .done _ (.inr ⟨σ, hv, ps, hpc, (hm.regs .rsp _ hrsp).trans (ptr8_eval _ _ _ _ _ _),
      (hm.regs .r14 _ hr14).trans (add_ofInt_zero' _), (hm.regs .r12 _ hr12').trans hr12,
      (hm.regs .rbx _ hrbx).trans St.rbx, hm.regs .r13 _ hr13, (hm.regs .rbp _ hrbp).trans St.rbp,
      hm.df.trans St.df, St.len, by have := St.more; omega, common hm store_mem.2⟩)

end

/-! ## The loop and the contract -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData}

/-- **The loop**, from its head, by induction on the pages left: the return, or a stop. -/
theorem loop (hp : Placed code k) (h : GrowPre rt S σ0 h0 len0 m0) (hcalloc : CallocSpec rt S)
    (hgrow : GrowOneAbortFor cellGrowOneSym 8 8 rt S) :
    ∀ fuel n σ hv ps st, Head k rt S σ0 h0 len0 m0 n σ hv ps st →
      (reg m0 .rsi).toNat / 65536 + 1 ≤ len0 + n + fuel →
      Eventually (step1 Host.exe) (fun st ↦ Done rt S σ0 h0 len0 m0 st ∨ AllocAbort st) st := by
  intro fuel
  induction fuel with
  | zero =>
    intro n σ hv ps st H hf
    have := H.more
    omega
  | succ fuel ih =>
    intro n σ hv ps st H hf
    refine Eventually.bind (head_step hp h hcalloc H) fun st1 C ↦
      Eventually.bind (post_step hp h hgrow C) fun st2 hs ↦ ?_
    rcases hs with hs | ⟨σ', hv', ps', St⟩
    · exact .done _ (.inr hs)
    · refine Eventually.bind (store_step hp h St) fun st3 hd ↦ ?_
      rcases hd with hd | ⟨σ'', hv'', ps'', H'⟩
      · exact .done _ (.inl hd)
      · exact ih _ _ _ _ _ H' (by omega)

end

/-- **`Mem::grow` meets its contract**, given `calloc`'s and `grow_one`'s. -/
public theorem grow_spec [Host] {k : Nat} {rt : Runtime} {S : Nat} (hp : Placed code k)
    (hcalloc : CallocSpec rt S) (hgrow : GrowOneAbortFor cellGrowOneSym 8 8 rt S) : GrowSpec rt S := by
  intro σ h0 len0 m hpre
  rw [hp.label entry_at, entry_zero]
  refine Eventually.bind (entry_step hp hpre) fun st hst ↦ ?_
  rcases hst with hd | H
  · exact .done _ (.inl hd)
  · exact loop hp hpre hcalloc hgrow ((reg m .rsi).toNat / 65536 + 1) 0 σ h0 [] st H (by omega)

/-- info: 'ProverX64V3Clmul.Execute.Grow.grow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms grow_spec

end ProverX64V3Clmul.Execute.Grow
