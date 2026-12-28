module

public import ProverAsm.Witness.X64.Tramp.Fc.ChiWalks
public import ProverAsm.Witness.X64.Tramp.Round.Chi
public meta import ProverAsm.Witness.X64.Tramp.Fc.ChiWalks

/-!
# χ in `from_committed`'s trampoline on the machine

`run`'s χ (`ProverAsm.Witness.X64.Tramp.Round.Chi`) compiled again: from χ's prologue (directive
`774`) the lane loop (`784`) computes the lanes along the row with `mulx`, `imul` and `cmov`, and
reads `u + 32` from the frame's word `128` into RBX; the word loop (`812`) is `run`'s (the template
`iT`, the same writes `chiSym`). The round stays in R14, the frame in RSP.

- `FcFrame m st u f`: RSP the frame `f`, its word `128` `u + 32`, the frame apart from the state and
  `u`;
- `FcHeadOk`, `FcInnerOk`: the lane loop's head, the word loop's head;
- `fc_head_step`, `fc_inner_step`, `fc_chi_loop`: as `run`'s, to ι's entry (`829`) with every word
  of the state χ's (`ChiMem`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Model.KeccakGkr.Witness (Buf)
open LeanVM.Protocol.Verifier (keccakAlong)

@[expose] public section

/-- The constant `mulx` divides by 5 with. -/
def fcMagic : Nat := 14757395258967641293

/-- The registers χ's loops change. -/
def fcChiRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8]

/-- **The frame during χ**: RSP `f`, the frame's word `128` `u + 32`; the frame's 1408 bytes data
memory, not wrapping, apart from the state and `u`. -/
structure FcFrame (m : MachineData) (st u f : BitVec 64) : Prop where
  rsp : rspOf m = f
  w128 : WordBytes m.dmem (f + 128#64) (u + 32#64)
  map : Mapped m.dmem f fcFrameBytes
  nw : NoWrap f fcFrameBytes
  apSt : Apart st 102400 f fcFrameBytes
  apU : Apart u 102400 f fcFrameBytes

/-- **At the lane loop's head**, lane `L`: RAX and RCX the lane's words of the state and of `u`
plus 32, RDX the lane, R9 zero, R10 `fcMagic`, the frame, the lanes before it done. -/
structure FcHeadOk (m : MachineData) (st u f : BitVec 64) (U : Buf) (L : Nat) : Prop where
  hL : L < 25
  rax : reg m .rax = st + BitVec.ofNat 64 (32 + 4096 * L)
  rcx : reg m .rcx = u + BitVec.ofNat 64 (32 + 4096 * L)
  rdx : reg m .rdx = BitVec.ofNat 64 L
  r9 : reg m .r9 = 0
  r10 : reg m .r10 = BitVec.ofNat 64 fcMagic
  frame : FcFrame m st u f
  mem : ChiMem m.dmem st u U (512 * L)

/-- **At the word loop's head**, lane `L`, offset `c`: as at the lane loop's head, RSI and RDI the
words of lanes `L + 1` and `L + 2` along the row plus 32, R8 the offset, the words before it done. -/
structure FcInnerOk (m : MachineData) (st u f : BitVec 64) (U : Buf) (L c : Nat) : Prop where
  hL : L < 25
  hc : c < 4096
  hc64 : c % 64 = 0
  rax : reg m .rax = st + BitVec.ofNat 64 (32 + 4096 * L)
  rcx : reg m .rcx = u + BitVec.ofNat 64 (32 + 4096 * L)
  rsi : reg m .rsi = u + BitVec.ofNat 64 (32 + 4096 * alongLane L 1)
  rdi : reg m .rdi = u + BitVec.ofNat 64 (32 + 4096 * alongLane L 2)
  r8 : reg m .r8 = BitVec.ofNat 64 c
  rdx : reg m .rdx = BitVec.ofNat 64 L
  r9 : reg m .r9 = 0
  r10 : reg m .r10 = BitVec.ofNat 64 fcMagic
  frame : FcFrame m st u f
  mem : ChiMem m.dmem st u U (512 * L + c / 8)

/-- What a piece of χ keeps of the state `m` it starts from: memory but the state's bytes, the
registers but `fcChiRegs` and RBX, the mapped bytes, the direction flag. -/
def FcChiFrame (st : BitVec 64) (m d : MachineData) : Prop :=
  SameOutside m.dmem d.dmem (InRange st 102400) ∧
    (∀ r, r ∉ fcChiRegs → r ≠ .rbx → reg d r = reg m r) ∧ Kept m.dmem d.dmem ∧ d.df = m.df

section
variable [Kraken.Labels]

/-- The lane loop's head's environment: region 0 the frame, region 1 `u`. -/
def fhEnv (m : MachineData) (u f : BitVec 64) (L : Nat) : Env :=
  (chT L).env m [(f, fcFrameBytes), (u, 102400)] fun _ ↦ 0

/-- The word loop's environment (`run`'s regions, `iRegions`, and ghosts). -/
def fiEnv (m : MachineData) (st u : BitVec 64) (L c : Nat) : Env :=
  iT.env m (iRegions st u L c) (fiVars m L c)
where
  /-- The ghosts: RAX, RCX, RSI, RDI, the offset and the lane. -/
  fiVars (m : MachineData) (L c : Nat) (j : Nat) : BitVec 64 :=
    if j = 30 then reg m .rax else if j = 31 then reg m .rcx else if j = 32 then reg m .rsi
    else if j = 33 then reg m .rdi else if j = 34 then BitVec.ofNat 64 c else BitVec.ofNat 64 L

end

end

public section

theorem FcChiFrame.trans {st : BitVec 64} {m₁ m₂ m₃ : MachineData} (h₁ : FcChiFrame st m₁ m₂)
    (h₂ : FcChiFrame st m₂ m₃) : FcChiFrame st m₁ m₃ :=
  ⟨(h₁.1.trans h₂.1).mono fun _ h ↦ h.elim id id,
    fun r hr hb ↦ (h₂.2.1 r hr hb).trans (h₁.2.1 r hr hb), fun p hp ↦ h₂.2.2.1 p (h₁.2.2.1 p hp),
    h₂.2.2.2.trans h₁.2.2.2⟩

/-- The frame after writes only in the state. -/
theorem FcFrame.of_same {m d : MachineData} {st u f : BitVec 64} (h : FcFrame m st u f)
    (hs : SameOutside m.dmem d.dmem (InRange st 102400)) (hk : Kept m.dmem d.dmem)
    (hrsp : rspOf d = rspOf m) (hnw : NoWrap st 102400) : FcFrame d st u f where
  rsp := hrsp.trans h.rsp
  w128 := h.w128.congr fun t ht ↦ hs _ fun hin ↦ by
    have hap := h.apSt
    have hfn := h.nw
    simp only [Apart, NoWrap, fcFrameBytes] at hap hfn
    rw [show f + 128#64 + BitVec.ofNat 64 t = f + BitVec.ofNat 64 (128 + t) from addr_add _ _ _,
      inRange_iff hnw, toNat_add_ofNat _ _ (by omega)] at hin
    omega
  map i hi := hk _ (h.map i hi)
  nw := h.nw
  apSt := h.apSt
  apU := h.apU

theorem mem_fcChiKept {r : Reg64} (h : r ∉ fcChiRegs) : r ∈ fcChiKept ∨ r = .rbx := by
  cases r <;> simp_all [fcChiRegs, fcChiKept]

/-! ## The lane loop's head -/

theorem chOk_spec {L : Nat} (h : chOk L = true) :
    ∃ S, run fcCode (jumpTable fcCode) [812] 784 (chT L).S = some [⟨[], S, .at 812⟩] ∧ S.mem = [] ∧
      S.reg .rsi = some (.ptr 1 ((32 + 4096 * alongLane L 1 : Nat) : Int)) ∧
      S.reg .rdi = some (.ptr 1 ((32 + 4096 * alongLane L 2 : Nat) : Int)) ∧
      S.reg .r8 = some (.lit 0) ∧ S.reg .rbx = some (.ptr 1 32) ∧
      ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → r ≠ .rbx → S.reg r = (chT L).S.reg r := by
  unfold chOk at h
  split at h
  · rename_i S hw
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hm, hsi⟩, hdi⟩, h8⟩, hbx⟩, hr⟩ := h
    refine ⟨S, hw, hm, hsi, hdi, h8, hbx, fun r h1 h2 h3 h4 ↦ ?_⟩
    have := hr r (mem_allRegs r)
    simp only [decide_eq_true_eq, h1, h2, h3, h4, or_self, false_or] at this
    exact this
  all_goals cases h

theorem chT_reg (L : Nat) (r : Reg64) : (chT L).S.reg r = some (if r = .rsp then .ptr 0 0
    else if r = .rdx then .lit L else if r = .r9 then .lit 0 else if r = .r10 then .lit fcMagic
    else .reg r) := by
  cases r <;> rfl

section
variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
theorem fc_head_wf {m : MachineData} {st u f : BitVec 64} {U : Buf} {L : Nat}
    (h : FcHeadOk m st u f U L) : (fhEnv m u f L).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨h.frame.map, h.frame.nw⟩
    · exact ⟨h.mem.uMap, h.mem.uNw⟩
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [chT]) hro
      · simp at hb
    subst hr
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have := h.frame.apU
      unfold Apart at this ⊢
      omega
    · simp at hb'

theorem fc_head_match {m : MachineData} {st u f : BitVec 64} {U : Buf} {L : Nat}
    (h : FcHeadOk m st u f U L) : Match (fhEnv m u f L) (chT L).S m := by
  refine Tpl.match_of (by simp [RegionsOk, chT, fcFrameBytes]) (fun p hp ↦ ?_) (by simp [chT])
    (by simp [chT]) (by simp [chT]) (fun w hw i hi ↦ ?_) (by simp [chT])
  · simp only [chT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf m = f + BitVec.ofInt 64 0
      rw [h.frame.rsp]; simp
    · exact h.rdx
    · exact h.r9
    · exact h.r10
  · simp only [chT, List.mem_singleton] at hw
    subst hw
    show m.dmem.get? (f + BitVec.ofNat 64 (128 + i)) = some (byteOf (u + BitVec.ofInt 64 32) i)
    rw [← addr_add]
    exact h.frame.w128 i hi

/-- **The lane loop's head**: to the word loop's head, offset `0`, nothing written. -/
theorem fc_head_step (hp : Placed fcCode k) {m : MachineData} {st u f : BitVec 64} {U : Buf}
    {L : Nat} (h : FcHeadOk m st u f U L) (hu : ∀ q, InRange u 102400 q → Rd q) (hfi : ∀ i < fcFrameBytes, Rd (f + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 812) ∧
      FcInnerOk s.data st u f U L 0 ∧ FcChiFrame st m s.data) ⟨m, Host.addrOf (k + 784)⟩ := by
  obtain ⟨S, hw, hmem, hsi, hdi, h8, hbx, hr⟩ := chOk_spec (ch_ok L h.hL)
  have hwf := fc_head_wf h
  have hm0 := fc_head_match h
  refine ProverAsm.Runtime.walk_thenIn hp hw hwf (.of ⟨ProverAsm.Runtime.roIn (show 0 ∈ [0, 1] by decide) hfi,
    ProverAsm.Runtime.roIn (show 1 ∈ [0, 1] by decide) fun i hi ↦ hu _ (ProverAsm.Runtime.inRange_ofNat hi (by decide)), trivial⟩)
    ⟨trivial, trivial⟩ rfl hm0 ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_⟩,
    trivial⟩
  have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
    hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem]) p (by simp)
  have hkeep : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → r ≠ .rbx → reg s.data r = reg m r :=
    fun r h1 h2 h3 h4 ↦ Match.reg_eq hm0 hm (chT_reg L r) ((hr r h1 h2 h3 h4).trans (chT_reg L r))
  have hptr : ∀ N : Nat, (Sym.ptr 1 (N : Int)).eval (fhEnv m u f L) = u + BitVec.ofNat 64 N :=
    fun N ↦ by
      show u + BitVec.ofInt 64 (N : Int) = _
      rw [BitVec.ofInt_natCast]
  have hk : Kept m.dmem s.data.dmem := hm.kept_ro hwf
  refine ⟨⟨h.hL, by decide, rfl,
    (hkeep .rax (by decide) (by decide) (by decide) (by decide)).trans h.rax,
    (hkeep .rcx (by decide) (by decide) (by decide) (by decide)).trans h.rcx,
    (hm.regs .rsi _ hsi).trans (hptr _), (hm.regs .rdi _ hdi).trans (hptr _), hm.regs .r8 _ h8,
    (hkeep .rdx (by decide) (by decide) (by decide) (by decide)).trans h.rdx,
    (hkeep .r9 (by decide) (by decide) (by decide) (by decide)).trans h.r9,
    (hkeep .r10 (by decide) (by decide) (by decide) (by decide)).trans h.r10,
    h.frame.of_same (fun p _ ↦ hsame p) hk
      (hkeep .rsp (by decide) (by decide) (by decide) (by decide)) h.mem.stNw, ?_⟩,
    fun p _ ↦ hsame p, fun r hr' hb ↦ hkeep r (fun e ↦ hr' (by simp [e, fcChiRegs]))
      (fun e ↦ hr' (by simp [e, fcChiRegs])) (fun e ↦ hr' (by simp [e, fcChiRegs])) hb, hk, hm.df⟩
  exact h.mem.of_same (fun p _ ↦ hsame p) (fun p hp ↦ by rw [hsame]; exact hp)
    fun k hk ↦ (h.mem.done k (by omega)).congr fun t _ ↦ hsame _

/-! ## The word loop -/

omit [Host] in
theorem fc_inner_wf {m : MachineData} {st u f : BitVec 64} {U : Buf} {L c : Nat}
    (h : FcInnerOk m st u f U L c) : (fiEnv m st u L c).WFRo := by
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hm := h.mem
  have hA1 : alongLane L 1 < 25 := by simp only [alongLane]; omega
  have hA2 : alongLane L 2 < 25 := by simp only [alongLane]; omega
  have hst := hm.stNw
  have hu := hm.uNw
  have hap := hm.apart
  unfold NoWrap Apart at *
  have hsub : ∀ {a : BitVec 64} {o : Nat}, a.toNat + 102400 ≤ 2 ^ 64 → o + 64 ≤ 102400 →
      Mapped m.dmem a 102400 → Mapped m.dmem (a + BitVec.ofNat 64 o) 64 ∧
        NoWrap (a + BitVec.ofNat 64 o) 64 := fun ha ho hmap ↦
    ⟨fun i hi ↦ by rw [addr_add]; exact hmap _ (by omega),
      by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [iRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hsub hst (by omega) hm.stMap
    · exact hsub hu (by omega) hm.uMap
    · exact hsub hu (by omega) hm.uMap
    · exact hsub hu (by omega) hm.uMap
  · have hlt := (List.getElem?_eq_some_iff.mp hb).1
    simp only [iRegions, List.length_cons, List.length_nil] at hlt
    have hr : r = 0 := by
      rcases r with _ | _ | _ | _ | r
      · rfl
      all_goals first
        | omega
        | exact absurd (by simp [iT]) hro
    subst hr
    simp only [iRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    rcases r' with _ | _ | _ | _ | r'
    · exact absurd rfl hne
    all_goals simp only [iRegions, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb'
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hb'; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      | exact hb'.elim

theorem fc_inner_match {m : MachineData} {st u f : BitVec 64} {U : Buf} {L c : Nat}
    (h : FcInnerOk m st u f U L c) : Match (fiEnv m st u L c) iT.S m := by
  have hal : ∀ (x : BitVec 64) (B : Nat), x + BitVec.ofNat 64 (32 + B) + BitVec.ofNat 64 c =
      (x + BitVec.ofNat 64 (B + c)) + BitVec.ofInt 64 32 := fun x B ↦ by
    rw [addr_add, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, addr_add,
      show 32 + B + c = B + c + 32 by omega]
  refine Tpl.match_of (by simp [RegionsOk, iRegions, iT]) (fun p hp ↦ ?_) (by simp [iT])
    (by simp [iT]) (fun p hp ↦ ?_) (by simp [iT]) (by simp [iT])
  · simp only [iT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h.r8
    · exact h.rdx
  · simp only [iT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show reg m .rax + BitVec.ofNat 64 c = _
      rw [h.rax]; exact hal st _
    · show reg m .rcx + BitVec.ofNat 64 c = _
      rw [h.rcx]; exact hal u _
    · show reg m .rsi + BitVec.ofNat 64 c = _
      rw [h.rsi]; exact hal u _
    · show reg m .rdi + BitVec.ofNat 64 c = _
      rw [h.rdi]; exact hal u _

omit [Host] in
theorem fc_inner_load {m : MachineData} {st u f : BitVec 64} {U : Buf} {L c : Nat}
    (h : FcInnerOk m st u f U L c) {r B k' : Nat}
    (hb : (fiEnv m st u L c).base r = u + BitVec.ofNat 64 B) (q : Nat) (hk' : k' < 12800)
    (hB : B + 8 * q = 8 * k') : (fiEnv m st u L c).load r (8 * q) 8 = (U k').toBitVec :=
  load_of_wordBytes fun t ht ↦ by
    rw [hb, addr_add]
    exact (h.mem.uw k' hk').get (by omega) ht

theorem fc_inner_byte {m d : MachineData} {st u f : BitVec 64} {U : Buf} {L c : Nat}
    (h : FcInnerOk m st u f U L c) {S : SState} (hm : Match (fiEnv m st u L c) S d)
    (hS : S.mem = fwI.S0.mem) {i : Nat} (hi : i < 64) :
    d.dmem.get? (st + BitVec.ofNat 64 (4096 * L + c) + BitVec.ofNat 64 i) =
      some (Sym.byteOf (chiWord U (512 * L + c / 8 + i / 8)).toBitVec (i % 8)) := by
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hA1 : alongLane L 1 < 25 := by simp only [alongLane]; omega
  have hA2 : alongLane L 2 < 25 := by simp only [alongLane]; omega
  rw [hm.mem 0 _ 64 rfl i hi]
  unfold memByte
  rw [hS, fwI_bytes i hi]
  simp only
  have hj : (512 * L + c / 8 + i / 8) / 8 = 64 * L + c / 64 := by omega
  have hq : (512 * L + c / 8 + i / 8) % 8 = i / 8 := by omega
  rw [chiSym_eval, fc_inner_load h (r := 1) rfl (i / 8) (by omega) (show 4096 * L + c + 8 * (i / 8) =
      8 * (512 * L + c / 8 + i / 8) by omega),
    fc_inner_load h (r := 2) rfl (i / 8) (k' := 8 * keccakAlong (64 * L + c / 64) 1 + i / 8)
      (by rw [keccakAlong_lane (by omega)]; omega) (by rw [keccakAlong_lane (by omega)]; omega),
    fc_inner_load h (r := 3) rfl (i / 8) (k' := 8 * keccakAlong (64 * L + c / 64) 2 + i / 8)
      (by rw [keccakAlong_lane (by omega)]; omega) (by rw [keccakAlong_lane (by omega)]; omega),
    chiWord, hj, hq]
  congr 2
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not]
  exact BitVec.xor_comm _ _

theorem fc_inner_mem {m d : MachineData} {st u f : BitVec 64} {U : Buf} {L c : Nat}
    (h : FcInnerOk m st u f U L c) {S : SState} (hm : Match (fiEnv m st u L c) S d)
    (hS : S.mem = fwI.S0.mem) :
    ChiMem d.dmem st u U (512 * L + c / 8 + 8) ∧ SameOutside m.dmem d.dmem (InRange st 102400) ∧
      Kept m.dmem d.dmem ∧ d.df = m.df := by
  have hwf := fc_inner_wf h
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hnw := h.mem.stNw
  unfold NoWrap at hnw
  have e0 : (st + BitVec.ofNat 64 (4096 * L + c)).toNat = st.toNat + (4096 * L + c) :=
    toNat_add_ofNat _ _ (by omega)
  have hsame0 : SameOutside m.dmem d.dmem (InRange (st + BitVec.ofNat 64 (4096 * L + c)) 64) := by
    have hw : writesWithin S [(0, 0, 64)] = true := by
      have := fwI_within
      unfold writesWithin at this ⊢
      rwa [hS]
    refine (hm.sameOutside_within hwf hw).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [fiEnv, Tpl.env, Env.ofMachine, iRegions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [inRange_iff (by omega)]
    omega
  have hsame : SameOutside m.dmem d.dmem (InRange st 102400) := hsame0.mono fun a ha ↦ by
    rw [inRange_iff (by omega)] at ha
    rw [inRange_iff hnw]
    omega
  have hkept : Kept m.dmem d.dmem := hm.kept_ro hwf
  refine ⟨h.mem.of_same hsame hkept fun k' hk' ↦ ?_, hsame, hkept, hm.df⟩
  by_cases hlt : k' < 512 * L + c / 8
  · refine (h.mem.done k' hlt).congr fun t ht ↦ hsame0 _ fun hin ↦ ?_
    rw [inRange_iff (by omega), addr_add, e0, toNat_add_ofNat st (8 * k' + t) (by omega)] at hin
    omega
  · intro t ht
    have hq := fc_inner_byte h hm hS (i := 8 * (k' - (512 * L + c / 8)) + t) (by omega)
    rw [addr_add] at hq
    rw [addr_add, show 8 * k' + t = 4096 * L + c + (8 * (k' - (512 * L + c / 8)) + t) by omega, hq,
      show 512 * L + c / 8 + (8 * (k' - (512 * L + c / 8)) + t) / 8 = k' by omega,
      show (8 * (k' - (512 * L + c / 8)) + t) % 8 = t by omega]

/-- **An iteration of the word loop**: back to its head at the next offset; or, after the lane's
last, to the lane loop's head at the next lane; or, after the last lane's, to ι's entry. -/
theorem fc_inner_step (hp : Placed fcCode k) {m : MachineData} {st u f : BitVec 64} {U : Buf}
    {L c : Nat} (h : FcInnerOk m st u f U L c) (hst : ∀ q, InRange st 102400 q → Rd q ∧ Wr q) (hu : ∀ q, InRange u 102400 q → Rd q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s ↦ FcChiFrame st m s.data ∧
      ((s.pc = Host.addrOf (k + 812) ∧ FcInnerOk s.data st u f U L (c + 64)) ∨
        (s.pc = Host.addrOf (k + 784) ∧ c + 64 = 4096 ∧ FcHeadOk s.data st u f U (L + 1)) ∨
        (s.pc = Host.addrOf (k + 829) ∧ L = 24 ∧ c + 64 = 4096 ∧
          ChiMem s.data.dmem st u U 12800 ∧ FcFrame s.data st u f)))
      ⟨m, Host.addrOf (k + 812)⟩ := by
  have hwf := fc_inner_wf h
  have hm0 := fc_inner_match h
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hv34 : (Sym.var 34).eval (fiEnv m st u L c) = BitVec.ofNat 64 c := rfl
  have hv35 : (Sym.var 35).eval (fiEnv m st u L c) = BitVec.ofNat 64 L := rfl
  have hc0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.var 34)) (.lit 4096)).eval
      (fiEnv m st u L c) = decide (64 + c = 4096) :=
    eval_cmp_eq (eval_lit_add hv34 64) (by omega) (by omega)
  have hc1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 35) (.lit 1)) (.lit 25)).eval
      (fiEnv m st u L c) = decide (L + 1 = 25) :=
    eval_cmp_eq (eval_add_lit hv35 1) (by omega) (by omega)
  have leaf : ∀ (S : SState) (d : MachineData), Match (fiEnv m st u L c) S d → S.mem = fwI.S0.mem →
      (∀ r ∈ fcChiKept, S.reg r = some (.reg r)) →
      S.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) →
      ChiMem d.dmem st u U (512 * L + c / 8 + 8) ∧ FcChiFrame st m d ∧ FcFrame d st u f ∧
        reg d .r9 = 0 ∧ reg d .r10 = BitVec.ofNat 64 fcMagic ∧
        reg d .r8 = BitVec.ofNat 64 (c + 64) :=
    fun S d hm hS hk h8 ↦ by
      obtain ⟨hmem, hsame, hkept, hdf⟩ := fc_inner_mem h hm hS
      have hkeep : ∀ r ∈ fcChiKept, reg d r = reg m r := fun r hr ↦ hm.regs r _ (hk r hr)
      have hkeep' : ∀ r, r ∉ fcChiRegs → reg d r = reg m r := fun r hr ↦
        (mem_fcChiKept hr).elim (hkeep r) fun e ↦ by subst e; exact hkeep .rbx (by simp [fcChiKept])
      refine ⟨hmem, ⟨hsame, fun r hr _ ↦ hkeep' r hr, hkept, hdf⟩,
        h.frame.of_same hsame hkept (hkeep' .rsp (by simp [fcChiRegs])) h.mem.stNw,
        (hkeep' .r9 (by simp [fcChiRegs])).trans h.r9,
        (hkeep' .r10 (by simp [fcChiRegs])).trans h.r10, ?_⟩
      refine (hm.regs .r8 _ h8).trans ?_
      rw [eval_lit_add hv34 64, Nat.add_comm]
  have hS1 : ∀ r ∈ fcChiKept, fwI.S1.reg r = some (.reg r) := fwI_regs1.2.2.2.2
  have h81 : fwI.S1.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) := fwI_regs1.2.2.1
  have hadd : ∀ (x : BitVec 64) {d : MachineData} {S : SState} {r : Reg64} {j : Nat},
      Match (fiEnv m st u L c) S d → S.reg r = some (.bin .add .W64 (.lit 4096) (.var j)) →
      (Sym.var j).eval (fiEnv m st u L c) = x + BitVec.ofNat 64 (32 + 4096 * L) →
      reg d r = x + BitVec.ofNat 64 (32 + 4096 * (L + 1)) := fun x {d S r j} hm hr hj ↦ by
    refine (hm.regs r _ hr).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.var j).eval (fiEnv m st u L c) = (fiEnv m st u L c).vars j from rfl] at hj
    rw [hj, addr_lit, show 4096 + (32 + 4096 * L) = 32 + 4096 * (L + 1) by omega]
  have hA1 : alongLane L 1 < 25 := by simp only [alongLane]; omega
  have hA2 : alongLane L 2 < 25 := by simp only [alongLane]; omega
  refine ProverAsm.Runtime.walk_thenIn hp fwI hwf (.of ⟨ProverAsm.Runtime.rwIn fun i hi ↦ hst _ (inRange_sub (by omega) (by decide) hi),
    ProverAsm.Runtime.roIn (show 1 ∈ [1, 2, 3] by decide) fun i hi ↦ hu _ (inRange_sub (by omega) (by decide) hi),
    ProverAsm.Runtime.roIn (show 2 ∈ [1, 2, 3] by decide) fun i hi ↦ hu _ (inRange_sub (by omega) (by decide) hi),
    ProverAsm.Runtime.roIn (show 3 ∈ [1, 2, 3] by decide) fun i hi ↦ hu _ (inRange_sub (by omega) (by decide) hi), trivial⟩)
    ⟨trivial, trivial, trivial, trivial⟩ rfl hm0
    ⟨fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_,
      fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, trivial⟩
  · have hce : (!decide (64 + c = 4096)) = true := by rw [← hc0]; exact hcs.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hce
    obtain ⟨hmem, hf, hfr, h9, h10, h8⟩ := leaf _ _ hm rfl fwI_regs0.2.2.2.2.2.2 fwI_regs0.2.2.2.2.1
    refine ⟨hf, .inl ⟨hpc, ⟨hL, by omega, by omega, (hm.regs .rax _ fwI_regs0.1).trans h.rax,
      (hm.regs .rcx _ fwI_regs0.2.1).trans h.rcx, (hm.regs .rsi _ fwI_regs0.2.2.1).trans h.rsi,
      (hm.regs .rdi _ fwI_regs0.2.2.2.1).trans h.rdi, h8, hm.regs .rdx _ fwI_regs0.2.2.2.2.2.1, h9,
      h10, hfr, by rwa [show 512 * L + (c + 64) / 8 = 512 * L + c / 8 + 8 by omega]⟩⟩⟩
  · have hce0 : (!decide (64 + c = 4096)) = false := by rw [← hc0]; exact hcs.2.1
    have hce1 : (!decide (L + 1 = 25)) = true := by rw [← hc1]; exact hcs.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hce0
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hce1
    obtain ⟨hmem, hf, hfr, h9, h10, -⟩ := leaf _ _ hm fwI_mem hS1 h81
    refine ⟨hf, .inr (.inl ⟨hpc, by omega, ⟨by omega, hadd st hm fwI_regs1.1 h.rax,
      hadd u hm fwI_regs1.2.1 h.rcx, ?_, h9, h10, hfr,
      by rwa [show 512 * (L + 1) = 512 * L + c / 8 + 8 by omega]⟩⟩)⟩
    exact (hm.regs .rdx _ fwI_regs1.2.2.2.1).trans (eval_add_lit hv35 1)
  · have hce0 : (!decide (64 + c = 4096)) = false := by rw [← hc0]; exact hcs.2.1
    have hce1 : (!decide (L + 1 = 25)) = false := by rw [← hc1]; exact hcs.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hce0 hce1
    obtain ⟨hmem, hf, hfr, -⟩ := leaf _ _ hm fwI_mem hS1 h81
    exact ⟨hf, .inr (.inr ⟨hpc, by omega, by omega,
      by rwa [show 12800 = 512 * L + c / 8 + 8 by omega], hfr⟩)⟩

/-- χ from the word loop's head, `n` iterations before the last. -/
theorem fc_chi_loop (hp : Placed fcCode k) {st u f : BitVec 64} {U : Buf} : ∀ (n : Nat)
    {m : MachineData} {L c : Nat}, 64 * L + c / 64 + n = 1599 → FcInnerOk m st u f U L c →
    (∀ q, InRange st 102400 q → Rd q ∧ Wr q) → (∀ q, InRange u 102400 q → Rd q) → (∀ i < fcFrameBytes, Rd (f + BitVec.ofNat 64 i)) →
    Eventually (step1Acc Rd Wr Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 829) ∧
      ChiMem s.data.dmem st u U 12800 ∧ FcFrame s.data st u f ∧ FcChiFrame st m s.data)
      ⟨m, Host.addrOf (k + 812)⟩ := by
  intro n
  induction n with
  | zero =>
    intro m L c hn h hst hu hfi
    refine (fc_inner_step hp h hst hu).monoR fun s ⟨hf, hs⟩ ↦ ?_
    have := h.hc
    have := h.hc64
    rcases hs with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨hpc, -, -, hmem, hfr⟩
    · exact absurd h'.hc (by omega)
    · exact absurd h'.hL (by omega)
    · exact ⟨hpc, hmem, hfr, hf⟩
  | succ n ih =>
    intro m L c hn h hst hu hfi
    refine (fc_inner_step hp h hst hu).bindR fun s ⟨hf, hs⟩ ↦ ?_
    have := h.hc
    have := h.hc64
    obtain ⟨d, pc⟩ := s
    rcases hs with ⟨hpc, h'⟩ | ⟨hpc, hc, h'⟩ | ⟨-, hL, hc, -⟩
    · simp only at hpc
      subst hpc
      exact (ih (by omega) h' hst hu hfi).monoR fun s ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, hf.trans h4⟩
    · simp only at hpc
      subst hpc
      refine (fc_head_step hp h' hu hfi).bindR fun s ⟨hpc2, h2, hf2⟩ ↦ ?_
      obtain ⟨d2, pc2⟩ := s
      simp only at hpc2
      subst hpc2
      exact (ih (by omega) h2 hst hu hfi).monoR fun s ⟨h1, h3, h4, h5⟩ ↦ ⟨h1, h3, h4, hf.trans (hf2.trans h5)⟩
    · omega

end

end

end ProverAsm.Witness.X64.Tramp.Fc
