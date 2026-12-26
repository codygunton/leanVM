module

public import ProverX64V3Clmul.Ntt.Transform.ValTpCap
public import ProverX64V3Clmul.Ntt.Transform.ValPre

/-!
# The transpose's dispatch's head: the kit's context

The facts that `Call.tp_hin` (`ValTpHinDrain`) takes: what `segments_of` takes at the transpose's head (`c291`), the kit's facts there (`KitIn`), from the
fact at `c291`, the closure's contract (`TlmSpec`), the pool's for race-free jobs (`DrainSpecRaceFree`), the futex
wake's (`FutexWakeSpec`), the stacks they need within `transform`'s, and worker `0`'s `SCRATCH` cell apart from the
GOT slots.

The kit's context is `Call.kctx w0`, `w0` the dispatcher's `WORKER_ID` (`PoolReady`); the job's environment is
the frame's word at region `0`'s `176`, the closure `Call.tpCapR` with the stream byte at ghost `64`. The calls'
preconditions beyond `DrainPre` (`Call.tpPreD`, `Call.tpPreI`) are `DrainIn` and `TrampIn` for that closure, for
some stream byte: they are fixed before the ghosts. `tp_drain` and `kit_tramp` give the calls' contracts;
`drain`'s states its facts for a job whose claims keep the live blocks, which `tlm_keepsLive` proves
(`jobVal_keep`).

What the dispatch may change lies in region `0`'s `624` bytes or the outer memory (`Call.kit_cov`), and it keeps
the source's tag word and `TOPOLOGY`'s `Once` word (`Call.kit_keep`): the cuts' other regions are `TransformPre`'s
arguments (`Call.ArgSafe`), `transform`'s return address and `TOPOLOGY`, a dispatch's shared bytes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose ProverAsm.Model.Ntt
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs (ScratchCellByte CellSame)

/-- `omega` with `2^64` an atom. -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = M at *; omega))

@[expose] public section

/-! ## A site's facts weakened -/

section
variable [Kraken.Labels]

/-- `DispPost` with weaker facts. -/
theorem dispPost_mono {S : Nat} {X Bf : BitVec 64 → Prop} {rt : Runtime} {σ : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {V V' : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hV : ∀ σ' lines' m m', V σ lines σ' lines' m m' → V' σ lines σ' lines' m m') {m m' : MachineData}
    (h : DispPost S X Bf rt σ T tbs off lines V m m') : DispPost S X Bf rt σ T tbs off lines V' m m' :=
  let ⟨h1, h2, σ', l', h3, h4, h5⟩ := h
  ⟨h1, h2, σ', l', h3, h4, hV σ' l' m m' h5⟩

/-- **`JobVal` once the job's claims keep the live blocks**: its last part outright. -/
theorem jobVal_keep {T n : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {Bf Free : BitVec 64 → Prop} {tbs : Nat → BitVec 64} {off : Nat} {H : DataMem → List (BitVec 64 × Nat)}
    {Keep : Prop} (hk : Keep) {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : JobVal T n eff Same Bf Free tbs off H Keep σ lines σ' lines' m m') :
    JobVal T n eff Same Bf Free tbs off H True σ lines σ' lines' m m' :=
  ⟨h.1, h.2.1, fun _ ↦ h.2.2 hk⟩

end

/-! ## Bytes -/

theorem eq_of_inRange_one {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  obtain rfl : j = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A byte `o` to `o + n` bytes from `a` is one of the `n` bytes from `a + o`. -/
theorem inRange_shift {a q : BitVec 64} {o n : Nat} (ho : o < 2 ^ 64) (h1 : o ≤ (q - a).toNat)
    (h2 : (q - a).toNat < o + n) : InRange (a + BitVec.ofNat 64 o) n q := by
  unfold InRange
  have hle : BitVec.ofNat 64 o ≤ q - a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]; exact h1
  rw [sub_add_eq_sub_sub, BitVec.toNat_sub_of_le hle,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  omega

/-- One of the `n` bytes from `a + o`, not wrapping around, is one of the `o + n` bytes from `a`. -/
theorem inRange_unshift {a q : BitVec 64} {o n : Nat} (hnw : a.toNat + o + n ≤ 2 ^ 64)
    (h : InRange (a + BitVec.ofNat 64 o) n q) : o ≤ (q - a).toNat ∧ (q - a).toNat < o + n := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega


/-! ## The calls' preconditions beyond `DrainPre` -/

namespace Call
variable [Kraken.Labels] (c : Call)

/-- `transform`'s frame's base (ghost `17`). -/
abbrev tpB : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 fsz

/-- **The transpose's job**: the kit's at `transform`'s frame, of the closure's tiles. -/
abbrev tpJob : Job := tpK.job (c.kctx 0) c.tpc.tiles

/-- The transpose's closure at its head, the stream byte `s`. -/
abbrev tpCapS (s : BitVec 64) : TCapture := c.tpCapR c.tpB s

/-- **`drain`'s precondition beyond `DrainPre`** at the transpose's site, with `St` bytes of stack for the
closure's callees: the pool's race-free contract's on the job, for the closure with some stream byte. -/
def tpPreD (St : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ s, DrainIn c.rt (tlmStack St) c.T c.sc.tbs c.sc.off c.tpJob (TlmInv c.sc.off c.tpJob.data (c.tpCapS s))
    (InRegions (tlmRegions (c.tpCapS s) c.tpJob.data)) (fun _ _ ↦ True) (fun _ ↦ []) c.tpBf σ lines m

/-- **The trampoline's precondition beyond its registers and stack** at the transpose's site, as `tpPreD`. -/
def tpPreI (St : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ s, TrampIn c.rt (tlmStack St) c.T c.sc.tbs c.sc.off c.tpJob c.cell
    (TlmInv c.sc.off c.tpJob.data (c.tpCapS s)) (InRegions (tlmRegions (c.tpCapS s) c.tpJob.data))
    (fun _ _ ↦ True) (fun _ ↦ []) c.tpBf σ lines m

omit [Kraken.Labels] in
/-- The job's environment: region `0`'s `176`. -/
theorem tpJob_data [Kraken.Labels] : c.tpJob.data = c.tpB + BitVec.ofNat 64 176 :=
  kbase_off (fun _ ↦ c.tpB) 176

omit [Kraken.Labels] in
/-- Region `0`'s `632` is the stack argument's. -/
theorem tpB_632 : c.tpB + BitVec.ofNat 64 632 = off (rspOf c.m0) 8 := by
  show rspOf c.m0 - BitVec.ofNat 64 624 + BitVec.ofNat 64 (624 + 8) = rspOf c.m0 + BitVec.ofNat 64 8
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

end Call

/-! ## Bytes of `transform`'s regions at a dispatch's head -/

section
variable [Host] {c : Call}

/-- The output of the transpose's closure lies in the window. -/
theorem Pre.tpOut_win (h : Pre c) {q : BitVec 64} (hq : InRange c.tpc.out (8 * c.tpc.outLen) q) :
    InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
  have hle := h.msgRows_le
  have : c.a.numNtts * c.msgRows ≤ c.a.windowRows * c.a.numNtts := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hle
  change (q - c.a.w).toNat < 8 * (c.a.numNtts * c.msgRows) at hq
  unfold InRange
  have : 8 * (c.a.numNtts * c.msgRows) ≤ 8 * (c.a.windowRows * c.a.numNtts) := Nat.mul_le_mul_left 8 this
  omega

/-- A safe byte is not the kit's call's stack. -/
theorem Call.ArgSafe.notStk {q : BitVec 64} (hs : c.ArgSafe q) (hS : fsz + 8 ≤ c.S) {K : DispSite}
    (hK : K.fsz = 640) (w0 : Nat) : ¬ K.Stk (c.kctx w0) q :=
  fun h' ↦ hs.stk ((Pre.kstk_iff hS hK w0).mp h')

/-- **A safe byte is none of a dispatch's shared bytes** after the dispatches so far. -/
theorem Call.ArgSafe.notShared {q : BitVec 64} (hs : c.ArgSafe q) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d) (w0 : Nat) :
    ¬ (c.kctx w0).X.Shared lines d.dmem q := by
  have hD := hd.choose_spec.1
  rintro ((⟨-, hpm⟩ | hit | ⟨i, hi, hl⟩) | (hst | hit | hcl))
  · exact hs.reads (.inl (hD.2.2.2.1 q hpm))
  · exact hs.it (eq_of_inRange_one hit)
  · exact hs.not_rtMem hd (.inr (.inr ⟨i, hi, hl⟩))
  · rcases hst with h1 | h1 | h1
    · exact hs.reads (.inr (.inl h1))
    · exact hs.reads (.inr (.inr (.inl h1)))
    · exact hs.reads (.inr (.inr (.inr (.inr h1))))
  · exact hs.it (eq_of_inRange_one hit)
  · exact hs.reads (.inr (.inr (.inr (.inl hcl))))

/-- **The workers' `SCRATCH` cells** are neither the kit's call's stack nor a dispatch's shared bytes, after the
dispatches so far. -/
theorem Pre.cell_off (h : Pre c) (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640) {bs : List Nat}
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d) (w0 : Nat) :
    ∀ i < c.T, ∀ q, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q →
      ¬ K.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines d.dmem q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hSP, -, -, hIDP, -, -, -, hSA, -⟩ := h.pre
  have hD := hd.choose_spec.1
  have hTls : TlsScratch σc c.T c.sc.tbs c.sc.off lines d.dmem := hD.2.2.1.1.2.2.2.1
  intro i hi q hq
  have hsc : InRegions (c.sc.regions c.T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have nreads : ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun hr ↦ by
    obtain ⟨r, hr', hin⟩ := hsc
    exact (hSA.2.2.2 q hr).2.2.2 ⟨r, List.mem_append_left _ hr', hin⟩
  have nit : q ≠ c.itA := fun he ↦ hSP q hsc ⟨_, mI, by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩
  refine ⟨fun hst ↦ hIDP.2.1 q hsc ((Pre.kstk_iff hS hK w0).mp hst), ?_⟩
  rintro ((⟨-, hpm⟩ | hit | ⟨j, hj, hl⟩) | (hst | hit | hcl))
  · exact nreads (.inl (hD.2.2.2.1 q hpm))
  · exact nit (eq_of_inRange_one hit)
  · by_cases hij : i = j
    · subst hij
      exact ((hTls i hi).2.2.2 q hq).2 hl
    · exact (hTls i hi).2.2.1 j hj hij q (.inl hq) (.inr hl)
  · rcases hst with h1 | h1 | h1
    · exact nreads (.inr (.inl h1))
    · exact nreads (.inr (.inr (.inl h1)))
    · exact nreads (.inr (.inr (.inr (.inr h1))))
  · exact nit (eq_of_inRange_one hit)
  · exact nreads (.inr (.inr (.inr (.inl hcl))))

/-- A byte of `transform`'s frame (`632` bytes from its base) is `transform`'s stack. -/
theorem Pre.frame_sr (h : Pre c) {o n : Nat} (hon : o + n ≤ 632) {q : BitVec 64}
    (hq : InRange (c.tpB + BitVec.ofNat 64 o) n q) : scratchRet c.m0 c.S q := by
  obtain ⟨-, -, hRt, -⟩ := h.pre
  have hS0 := hRt.1.1
  have hS1 := hRt.1.2.1
  have hst := h.stack
  have hf : fsz = 624 := rfl
  have e1 : c.tpB.toNat = (rspOf c.m0).toNat - 624 :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [hf] at hst; omega)
  have e2 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hS0
  obtain ⟨h1, h2⟩ := inRange_unshift (by rw [e1]; omega) hq
  have hqe : q = c.tpB + BitVec.ofNat 64 (q - c.tpB).toNat := ProverAsm.Runtime.eq_add_off.symm
  have e3 : q.toNat = c.tpB.toNat + (q - c.tpB).toNat := by
    rw [hqe, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by rw [e1]; omega), ← hqe]
  unfold scratchRet
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2]
  rw [hf] at hst
  omega


/-- **A byte of the cuts' argument regions** (the stack argument, the window's and the table's headers, the
source, the result) is safe and none of the window's words. -/
theorem Pre.regs_arg (h : Pre c) {q : BitVec 64}
    (hq : InRange (off (rspOf c.m0) 8) 8 q ∨ InRange (reg c.m0 .rdx) 33 q ∨ InRange (reg c.m0 .rsi) 48 q ∨
      InRange (reg c.m0 .r8) 32 q ∨ InRange (reg c.m0 .rdi) 48 q) :
    c.ArgSafe q ∧ ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -,
    hmap8, -, -, -, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨hE, -⟩ := h.entry_facts
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have mA : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ c.rs ev tb := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have mW : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions]
  have nwW := (hR.entry (mem_rw_tables (mA _ mW))).1.1
  have nwI := (hR.entry (mem_rw_tables mI)).1.1
  -- the argument regions' pairs: apart from `IN_TASK`'s byte and the window's words
  have hpA : (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (List.pairwise_append.mp (List.pairwise_cons.mp hR.pw).2).1
  have apI : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, Apart r.1 r.2 c.itA 1 := fun r hr ↦
    (List.pairwise_append.mp (List.pairwise_cons.mp hR.pw).2).2.2 _ hr _ List.mem_cons_self
  simp only [TransformArgs.regions, nttRegions, List.cons_append, List.nil_append] at hpA
  obtain ⟨p1, hpA⟩ := List.pairwise_cons.mp hpA
  obtain ⟨p2, hpA⟩ := List.pairwise_cons.mp hpA
  obtain ⟨p3, -⟩ := List.pairwise_cons.mp hpA
  -- a byte of a region `r` of `TransformPre`'s, apart from `IN_TASK`'s and the window's, data memory at the entry
  have safe : ∀ r ∈ c.rs ev tb, Apart r.1 r.2 c.itA 1 →
      (Apart r.1 r.2 c.a.w (8 * (c.a.windowRows * c.a.numNtts)) ∨
        Apart c.a.w (8 * (c.a.windowRows * c.a.numNtts)) r.1 r.2) →
      InRange r.1 r.2 q → (c.m0.dmem.get? q).isSome →
      c.ArgSafe q ∧ ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
    intro r hr hrI hrW hin hm
    obtain ⟨h1, h2, -, h4, h5⟩ := h.rs_off hR hSP hSA hr hin
    have nwr := (hR.entry (mem_rw_tables hr)).1.1
    refine ⟨⟨h2, hm, h4, h5, h1, fun he ↦ not_both_of_apart hrI nwr nwI hin (he ▸ ProverX64V3Clmul.DispKit.inRange_self _)⟩, fun hw ↦ ?_⟩
    rcases hrW with hrW | hrW
    · exact not_both_of_apart hrW nwr nwW hin hw
    · exact not_both_of_apart hrW nwW nwr hw hin
  have mapped : ∀ {a : BitVec 64} {n : Nat}, Mapped c.m0.dmem a n → InRange a n q → (c.m0.dmem.get? q).isSome :=
    fun hm hin ↦ by
      have := hm _ hin
      rwa [ProverAsm.Runtime.eq_add_off] at this
  have eE : ∀ x ∈ [(rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg c.m0 .rdx, 33), (reg c.m0 .rsi, 48),
      (reg c.m0 .r8, 32), (reg c.m0 .rdi, 48), (addrOf topologyLabel, 20)], Mapped c.m0.dmem x.1 x.2 :=
    fun x hx ↦ (hE x hx).2
  rcases hq with hq | hq | hq | hq | hq
  · have hp0 := (List.pairwise_cons.mp hR.pw).1
    exact safe _ List.mem_cons_self (hp0 _ (List.mem_append_right _ List.mem_cons_self))
      (.inl (hp0 _ (List.mem_append_left _ mW))) hq (mapped hmap8 hq)
  · have hq' : InRange c.a.win windowBytes q := by
      rw [← hrdx]; unfold InRange at hq ⊢; simp only [windowBytes]; omega
    exact safe (c.a.win, windowBytes) (mA _ (by simp [TransformArgs.regions]))
      (apI _ (by simp [TransformArgs.regions])) (.inl (p2 (c.a.w, _) List.mem_cons_self)) hq'
      (mapped (eE (reg c.m0 .rdx, 33) (by simp)) hq)
  · exact safe (reg c.m0 .rsi, nttBytes) (mA _ (by simp [TransformArgs.regions, nttRegions]))
      (apI _ (by simp [TransformArgs.regions, nttRegions]))
      (.inr (p3 (reg c.m0 .rsi, nttBytes) (by simp))) hq (mapped (eE (reg c.m0 .rsi, 48) (by simp)) hq)
  · have hm := mapped (eE (reg c.m0 .r8, 32) (by simp)) hq
    rw [hr8] at hq
    exact safe (c.a.src, 32) (mA _ (by simp [TransformArgs.regions])) (apI _ (by simp [TransformArgs.regions]))
      (.inr (p3 (c.a.src, 32) (by simp))) hq hm
  · exact safe (reg c.m0 .rdi, 48) (mA _ (by simp [TransformArgs.regions]))
      (apI _ (by simp [TransformArgs.regions]))
      (.inl (p1 (c.a.w, _) (by simp))) hq (mapped (eE (reg c.m0 .rdi, 48) (by simp)) hq)


end

/-! ## What a dispatch of `transform`'s may change -/

section
variable [Host] {K : DispSite} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
  {Bf : BitVec 64 → Prop} {d : MachineData}

omit [Host] in
theorem base16_frame (hf : FrameOk K c) {q : BitVec 64} (h : InRange c.base 16 q) : InRange c.base K.fsz q := by
  have := hf.f16
  unfold InRange at h ⊢
  omega

omit [Host] in
/-- A byte of a slot within the frame is a frame byte. -/
theorem slot_frame (hf : FrameOk K c) {s : Nat × Nat × DVal} (hs : s.1 + s.2.1 ≤ K.fsz) {q : BitVec 64}
    (hin : InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q) : InRange c.base K.fsz q := by
  have := hf.top
  obtain ⟨h1, h2⟩ := inRange_unshift (by omega) hin
  unfold InRange
  omega

/-- **`TOPOLOGY`'s bytes**, shared, are none a dispatch may change. -/
theorem topo_notKitW (hI : HeadInv K c σc lines d) (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ K.fsz)
    (hbf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d.dmem q) {q : BitVec 64}
    (hq : InRange (addrOf topologyLabel) topoBytes q) : ¬ KitW K c σc lines Bf d q := by
  have hsh : c.X.Shared lines d.dmem q := .inr (.inl (Or.inl hq))
  have nstk : ¬ K.Stk c q := fun h' ↦ hI.stackX q h' hsh
  rintro ((hx | hx | ⟨s, hs, hin⟩ | ⟨hT, hpm⟩ | hx) | hx | hx | hx | ⟨i, hi, hin⟩)
  · exact hI.pub.itStatics (by rw [← hx]; exact Or.inl hq)
  · exact nstk (hI.fr.frame_stk (base16_frame hI.fr hx))
  · exact nstk (hI.fr.frame_stk (slot_frame hI.fr (hsl s hs) hin))
  · exact ((hI.pool hT).statics q hpm).1 (.inl hq)
  · exact nstk (hI.fr.out_stack hx).1
  · exact (hbf q hx).2 hsh
  · exact (hI.own q hsh).1 hx
  · exact not_isNone_of_isSome (hI.mapped q hsh) hx
  · exact hI.linesApart i hi q hin (.inr (.inr (.inl (Or.inl hq))))

/-- **The frame's top** (from offset `632`, above the site's slots: the caller's return address) is none of the
bytes a dispatch may change. -/
theorem frameTop_notKitW (hI : HeadInv K c σc lines d) (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 632)
    (hbf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d.dmem q) {o : Nat} (h1 : 632 ≤ o) (h2 : o < K.fsz) :
    ¬ KitW K c σc lines Bf d (c.base + BitVec.ofNat 64 o) := by
  have hst := hI.fr.frame_stack h2
  rintro (hx | hx | hx | hx | ⟨i, hi, hin⟩)
  · exact notDispW_frame hI (by omega) h2 (fun s hs ↦ offSlot_of hI.fr h2 (by have := hsl s hs; omega)
      (.inr (by have := hsl s hs; omega))) hx
  · exact (hbf _ hx).1 hst
  · exact hI.stkOwn _ hst hx
  · exact not_isNone_of_isSome (hI.stkMapped _ hst) hx
  · exact hI.stackX _ hst (.inl (.inr (.inr ⟨i, hi, hin⟩)))

end

section
variable [Host] {c : Call}

/-- **A safe byte**, not the output's, is none a dispatch of `transform`'s may change. -/
theorem Call.ArgSafe.notKitW {q : BitVec 64} (hs : c.ArgSafe q) (hS : fsz + 8 ≤ c.S) {K : DispSite}
    (hK : K.fsz = 640) (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ K.fsz) {w0 : Nat} {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    (hI : HeadInv K (c.kctx w0) σc lines d) {Bf : BitVec 64 → Prop} (hBf : ¬ Bf q) :
    ¬ KitW K (c.kctx w0) σc lines Bf d q := by
  have nstk := hs.notStk hS hK w0
  have hD := hd.choose_spec.1
  rintro ((hx | hx | ⟨s, hs', hin⟩ | ⟨-, hpm⟩ | hx) | hx | hx)
  · exact hs.it hx
  · exact nstk (hI.fr.frame_stk (base16_frame hI.fr hx))
  · exact nstk (hI.fr.frame_stk (slot_frame hI.fr (hsl s hs') hin))
  · exact hs.reads (.inl (hD.2.2.2.1 q hpm))
  · exact nstk (hI.fr.out_stack hx).1
  · exact hBf hx
  · exact hs.not_rtMem hd hx

/-- **What a dispatch of `transform`'s may change** lies in region `0`'s `624` bytes or the outer memory, for a site
whose slots are below `632` and an output `Bf` off the call's stack, the shared bytes and the safe bytes but the
window's words. -/
theorem Call.kit_cov (h : Pre c) (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 632) {w0 : Nat} {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    (hI : HeadInv K (c.kctx w0) σc lines d) {Bf : BitVec 64 → Prop}
    (hbf : ∀ q, Bf q → ¬ K.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines d.dmem q)
    (hBfA : ∀ q, Bf q → c.ArgSafe q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → False)
    {g : Nat → BitVec 64} (h17 : g 17 = c.tpB) :
    ∀ q, KitW K (c.kctx w0) σc lines Bf d q → InRange (g 17) 624 q ∨ c.Out q := by
  intro q hW
  by_cases h6 : InRange (g 17) 624 q
  · exact .inl h6
  refine .inr fun ⟨r, hr, hin⟩ ↦ ?_
  have hsl' : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ K.fsz := fun s hs ↦ by have := hsl s hs; omega
  have argC : ∀ (hq : InRange (off (rspOf c.m0) 8) 8 q ∨ InRange (reg c.m0 .rdx) 33 q ∨
      InRange (reg c.m0 .rsi) 48 q ∨ InRange (reg c.m0 .r8) 32 q ∨ InRange (reg c.m0 .rdi) 48 q), False :=
    fun hq ↦ let ⟨hs, hw⟩ := h.regs_arg hq
      hs.notKitW hS hK hsl' hd hI (fun hb ↦ hBfA q hb hs hw) hW
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- region `0`: `transform`'s return address or the stack argument
    rw [h17] at h6
    have hj : 624 ≤ (q - c.tpB).toNat := by unfold InRange at h6; omega
    have hj' : (q - c.tpB).toNat < 640 := hin
    by_cases hj2 : (q - c.tpB).toNat < 632
    · have hq : q = (c.kctx w0).base + BitVec.ofNat 64 ((q - c.tpB).toNat + 8) := by
        rw [show (c.kctx w0).base = kbase (fun _ ↦ c.tpB) from rfl, kbase_off]
        exact ProverAsm.Runtime.eq_add_off.symm
      exact frameTop_notKitW hI hsl hbf (by omega) (by rw [hK]; omega) (hq ▸ hW)
    · refine argC (.inl ?_)
      rw [← Call.tpB_632]
      exact inRange_shift (by decide) (by omega) (by omega)
  · exact argC (.inr (.inl hin))
  · exact argC (.inr (.inr (.inl hin)))
  · exact argC (.inr (.inr (.inr (.inl hin))))
  · exact argC (.inr (.inr (.inr (.inr hin))))
  · exact topo_notKitW hI hsl' hbf hin hW

/-- **A dispatch of `transform`'s keeps the source's tag word and `TOPOLOGY`'s `Once` word.** -/
theorem Call.kit_keep (h : Pre c) (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ K.fsz) {w0 : Nat} {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    (hI : HeadInv K (c.kctx w0) σc lines d) {Bf : BitVec 64 → Prop}
    (hbf : ∀ q, Bf q → ¬ K.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines d.dmem q)
    (hBfA : ∀ q, Bf q → c.ArgSafe q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → False)
    {src : BitVec 64} (hsrc : src = reg c.m0 .r8) :
    ∀ q, InRange src 8 q ∨ InRange (addrOf topologyLabel + 16#64) 4 q → ¬ KitW K (c.kctx w0) σc lines Bf d q := by
  rintro q (hq | hq)
  · subst hsrc
    obtain ⟨hs, hw⟩ := h.regs_arg (q := q) (.inr (.inr (.inr (.inl (by unfold InRange at hq ⊢; omega)))))
    exact hs.notKitW hS hK hsl hd hI (fun hb ↦ hBfA q hb hs hw)
  · have hnw := hI.pub.topoNw
    unfold NoWrap topoBytes at hnw
    obtain ⟨h1, h2⟩ := inRange_unshift (o := 16) (by omega) hq
    exact topo_notKitW hI hsl hbf (by unfold InRange topoBytes; omega)

end

/-! ## The transpose's closure's address facts -/

section
variable [Host] {c : Call}

theorem tlsIndex_eq : tlsIndex = addrOf scratchTlsIndexLabel := by
  unfold tlsIndex addrOf
  rw [show scratchSym ++ "@TLSLD" = scratchTlsIndexLabel by decide]

theorem dtpoff_eq : (Kraken.label! (scratchSym ++ "@DTPOFF")).toBitVec = addrOf scratchDtpoffLabel := by
  unfold addrOf
  rw [show scratchSym ++ "@DTPOFF" = scratchDtpoffLabel by decide]

/-- **The closure's words** lie in `transform`'s frame: region `0`'s `88` to `104` and `128` to `384`. -/
theorem Call.reads_frame (s : BitVec 64) :
    ∀ r ∈ (c.tpCapS s).reads c.tpJob.data, ∃ o, 88 ≤ o ∧ o + r.2 ≤ 384 ∧ 0 < r.2 ∧ (o + r.2 ≤ 104 ∨ 128 ≤ o) ∧
      r.1 = c.tpB + BitVec.ofNat 64 o := by
  intro r hr
  rw [Call.tpJob_data] at hr
  simp only [TCapture.reads, Call.tpCapS, Call.tpCapR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨176, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨88, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨296, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨216, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨328, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨152, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨200, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨128, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨208, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
  · exact ⟨192, by decide, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩

/-- A region of `transform`'s frame does not wrap around. -/
theorem Pre.frame_nw (h : Pre c) {o n : Nat} (hon : o + n ≤ 632) (hn : 0 < n) : NoWrap (c.tpB + BitVec.ofNat 64 o) n := by
  obtain ⟨-, -, hRt, -⟩ := h.pre
  have hS0 := hRt.1.1
  have hS1 := hRt.1.2.1
  have hst := h.stack
  have hf : fsz = 624 := rfl
  have e1 : c.tpB.toNat = (rspOf c.m0).toNat - 624 :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [hf] at hst; omega)
  unfold NoWrap
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by rw [e1]; rw [hf] at hst; omega), e1]
  rw [hf] at hst
  omega

/-- **The closure's bytes off the frame**: the output (in the window), the message, `SCRATCH`'s `tls_index`; each
safe and apart from the GOT slots. -/
theorem Pre.jobByte (h : Pre c) {q : BitVec 64}
    (hq : InRange c.tpc.out (8 * c.tpc.outLen) q ∨ InRange c.tpc.msg (8 * c.tpc.msgLen) q ∨
      InRange tlsIndex 16 q) : c.ArgSafe q ∧ GotApart q 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  have mA : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ c.rs ev tb := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  rcases hq with hq | hq | hq
  · have hw := h.tpOut_win hq
    exact ⟨h.argSafe (.inl hw), (h.rs_off hR hSP hSA
      (mA (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) (by simp [TransformArgs.regions])) hw).2.2.1⟩
  · exact ⟨h.argSafe (.inr hq), (h.rs_off hR hSP hSA
      (mA (c.a.msgPtr, 8 * c.a.msg.length) (by simp [TransformArgs.regions])) hq).2.2.1⟩
  · rw [tlsIndex_eq] at hq
    have hro : InRegions roRs q := ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hq⟩
    exact ⟨(h.argSafe_ro hro).1, (h.rs_off hR hSP hSA (List.mem_cons_of_mem _ (List.mem_append_right _
      (mem_ro (List.mem_append_right _ (List.mem_singleton_self _))))) hq).2.2.1⟩

/-- A safe byte apart from the GOT slots is off the runtime's state after the dispatches so far. -/
theorem Call.ArgSafe.offRt {q : BitVec 64} (hs : c.ArgSafe q) (hg : GotApart q 1) {bs : List Nat}
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d) :
    OffRt σc c.T c.sc.tbs c.sc.off lines q :=
  ⟨fun ho ↦ hs.not_rtMem hd (.inl ho), hg, fun i hi hin ↦ hin.elim
    (fun h1 ↦ hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩)
    fun h1 ↦ hs.not_rtMem hd (.inr (.inr ⟨i, hi, h1⟩))⟩

/-- **The transpose's closure's address facts** at its head, for any stream byte. -/
theorem Pre.tlmOk (h : Pre c) (hGot : ∀ p, ScratchCellByte (c.sc.tbs 0) c.sc.off p → GotApart p 1) (s : BitVec 64) :
    TlmOk (c.sc.tbs 0) c.sc.off c.tpJob.data (c.tpCapS s) := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, hwin, -, -, -, -, -, -, -, -, -, -, -, -, hks, -, -, -, -,
    -, -, -, -, -, hR, hSP, -, -, hIDP, hTI, -, hCxa, hSA, -⟩ := h.pre
  have hcap := c.tpCap_R c.tpB s
  have hnwW := h.win_noWrap
  have hle : 8 * (c.a.numNtts * c.msgRows) ≤ 8 * (c.a.windowRows * c.a.numNtts) := by
    have := h.msgRows_le
    rw [Nat.mul_comm c.a.numNtts]; exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ this)
  have hnwO : NoWrap c.a.w (8 * (c.a.numNtts * c.msgRows)) := by unfold NoWrap at hnwW ⊢; omega
  have mA : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ c.rs ev tb := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have mW : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions]
  have mM : (c.a.msgPtr, 8 * c.a.msg.length) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions]
  have mT : (addrOf scratchTlsIndexLabel, 16) ∈ trInl c.sc :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hpA : (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (List.pairwise_append.mp (List.pairwise_cons.mp hR.pw).2).1
  simp only [TransformArgs.regions, nttRegions, List.cons_append, List.nil_append] at hpA
  obtain ⟨-, hpA⟩ := List.pairwise_cons.mp hpA
  obtain ⟨-, hpA⟩ := List.pairwise_cons.mp hpA
  obtain ⟨p3, -⟩ := List.pairwise_cons.mp hpA
  have apM : Apart c.a.w (8 * (c.a.windowRows * c.a.numNtts)) c.a.msgPtr (8 * c.a.msg.length) :=
    p3 (c.a.msgPtr, _) (by simp)
  have apT : Apart c.a.w (8 * (c.a.windowRows * c.a.numNtts)) (addrOf scratchTlsIndexLabel) 16 :=
    hR.cross' (List.mem_cons_of_mem _ (List.mem_append_left _ mW))
      (mem_trRo (List.mem_append_right _ (List.mem_singleton_self _)))
  have offW := (hR.entry (mem_rw_tables (mA _ mW))).1.2
  -- the stack's bounds
  have hS0 := hRt.1.1
  have hS1 := hRt.1.2.1
  have hst := h.stack
  have hf : fsz = 624 := rfl
  have e1 : c.tpB.toNat = (rspOf c.m0).toNat - 624 :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [hf] at hst; omega)
  have e2 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hS0
  have eo : ∀ o, o < 632 → (c.tpB + BitVec.ofNat 64 o).toNat = c.tpB.toNat + o := fun o ho ↦
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by rw [e1]; rw [hf] at hst; omega)
  have tlsNw : NoWrap tlsIndex 16 := tlsIndex_eq ▸ hTI.2.1
  refine ⟨Call.TpCap.geom h hcap, fun r hr ↦ ?_, fun r hr ↦ ?_, fun p hp hc ↦ ?_, hGot, hCxa,
    hwin.2.2.2.2.2.2.1⟩
  · -- the regions do not wrap
    simp only [tlmRegions, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact hnwO
    · exact hks.1
    · exact tlsNw
    · obtain ⟨o, -, ho, hn, -, he⟩ := c.reads_frame s r hr
      rw [he]
      exact h.frame_nw (by omega) hn
  · -- the output apart from the others
    simp only [tlmRegions, List.tail_cons, List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact apart_of_sub apM (Nat.le_refl _) (by show c.a.w.toNat + 8 * (c.a.numNtts * c.msgRows) ≤ _; omega)
    · rw [tlsIndex_eq]
      exact apart_of_sub apT (Nat.le_refl _) (by show c.a.w.toNat + 8 * (c.a.numNtts * c.msgRows) ≤ _; omega)
    · obtain ⟨o, -, ho, hn, -, he⟩ := c.reads_frame s r hr
      rw [he]
      have := eo o (by omega)
      unfold Apart at offW ⊢
      dsimp only at offW
      rw [e2] at offW
      show c.a.w.toNat + 8 * (c.a.numNtts * c.msgRows) ≤ (c.tpB + BitVec.ofNat 64 o).toNat ∨
        (c.tpB + BitVec.ofNat 64 o).toNat + r.2 ≤ c.a.w.toNat
      rw [this, e1]
      rw [hf] at hst
      omega
  · -- worker `0`'s cell off the regions
    have hsc : InRegions (c.sc.regions c.T) p := ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h.T_pos,
      List.mem_cons_self⟩, hc⟩
    obtain ⟨r, hr, hin⟩ := hp
    simp only [tlmRegions, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact hSP p hsc ⟨_, mA _ mW, h.tpOut_win hin⟩
    · exact hSP p hsc ⟨_, mA _ mM, hin⟩
    · exact hSP p hsc ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ mT), tlsIndex_eq ▸ hin⟩
    · obtain ⟨o, -, ho, -, -, he⟩ := c.reads_frame s r hr
      rw [he] at hin
      exact hIDP.2.1 p hsc (h.frame_sr (by omega) hin)

end

/-! ## The head -/

section
variable [Host] {c : Call}

omit [Host] in
/-- The transpose's site's trampoline is the closure's entry. -/
theorem tpK_tramp : tpK.tramp = tlmLabel := rfl

omit [Host] in
/-- The transpose's site's vtable is one of `transform`'s. -/
theorem tpK_vt : (tpK.vt, tpK.tramp) ∈ transformVtables := by
  rw [tpK_tramp]
  exact List.mem_cons_self

/-- A byte of `transform`'s frame region `o` to `o + n` is the kit's frame byte `o' + 8`, off the dispatch's writes
for `o ≥ 88` (above the site's slots but `112`, which the closure's bytes avoid). -/
theorem Pre.frameByte (h : Pre c) {o n : Nat} (hon : o + n ≤ 632) {q : BitVec 64}
    (hq : InRange (c.tpB + BitVec.ofNat 64 o) n q) :
    ∃ o', o ≤ o' ∧ o' < o + n ∧ q = c.tpB + BitVec.ofNat 64 o' := by
  have hnw := h.frame_nw (o := 0) (n := 632) (by decide) (by decide)
  rw [show c.tpB + BitVec.ofNat 64 0 = c.tpB from BitVec.add_zero _] at hnw
  obtain ⟨h1, h2⟩ := inRange_unshift (by unfold NoWrap at hnw; omega) hq
  exact ⟨_, h1, h2, ProverAsm.Runtime.eq_add_off.symm⟩

/-- **The head's frame bytes of the closure** (region `0`'s `88` to `104` and `128` to `384`) are none the
transpose's dispatch writes. -/
theorem tp_notDispW {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hI : HeadInv tpK (c.kctx w0) σc lines d) {o : Nat} (h1 : 88 ≤ o) (h2 : o < 384) (h3 : o < 104 ∨ 128 ≤ o) :
    ¬ DispW tpK (c.kctx w0) d (c.tpB + BitVec.ofNat 64 o) ∧
      InRange (c.kctx w0).base tpK.fsz (c.tpB + BitVec.ofNat 64 o) := by
  have he : c.tpB + BitVec.ofNat 64 o = (c.kctx w0).base + BitVec.ofNat 64 (o + 8) :=
    (kbase_off (fun _ ↦ c.tpB) o).symm
  rw [he]
  refine ⟨notDispW_frame hI (by omega) (by show o + 8 < 640; omega) fun s hs ↦ ?_,
    inRange_of_lt _ (by show o + 8 < 640; omega)⟩
  have hsl : ∀ s ∈ tpK.slots, s.1 + s.2.1 ≤ 120 ∧ (s.1 + s.2.1 ≤ 28 ∨ s.1 = 112 ∧ s.2.1 = 8) := by decide
  obtain ⟨hs1, hs2⟩ := hsl s hs
  exact offSlot_of hI.fr (by show o + 8 < 640; omega) (by show s.1 + s.2.1 ≤ 640; omega) (by omega)

end

end

end ProverX64V3Clmul.Ntt.Transform
