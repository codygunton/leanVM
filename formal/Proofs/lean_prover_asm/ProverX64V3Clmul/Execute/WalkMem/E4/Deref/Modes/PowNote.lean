module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowStart
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Pow

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `GPow::note(k)`, inlined

From the tag test of `g^K`'s home slot (`4899`, `4956`; `pow_start`'s `TagRegs`): the tag bit
clear, or the probe loop (`4907`, `4964`) to an empty slot, is a miss: `Index::insert(&mut
index, g^K, K)` (`5050`, `5119`; `MemNoteSpec`), then the strides' count reloaded (`5051`, `5120`);
`g^K` found goes on. Either way the machine is at `g^K` again (`5053`, `5122`) with the `Mem`
`gNote K` (`note_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)
open ProverX64V3Clmul.Hints (GPowHdr IndexHdr)
open ProverX64V3Clmul.Hints.FindProof (mixB homeOf kOf kOf_eq slotAt probe_loop find_of_empty
  find_of_found slot_some)
open ProverAsm.Model.Hints (GPow Index)
open ProverAsm.Model.Execute (Mem)

/-! ## The model -/

public section

/-- A covered `k`: `grow_to` keeps the table. -/
theorem growTo_of_covers {t : GPow} {k : Nat} (h : t.covers k = true) : t.growTo k = t := by
  unfold GPow.growTo
  have : ¬ t.strides.size ≤ k / ProverAsm.Model.Hints.stride := by
    unfold GPow.covers at h; have := of_decide_eq_true h; omega
  simp [this]

/-- A covered `k`'s note keeps the strides. -/
theorem gNote_strides {x : Mem GPow} {k : Nat} (hc : x.g.covers k = true) :
    (x.gNote k).g.strides = x.g.strides := by
  show (GPow.note x.g k).strides = _
  simp only [GPow.note, growTo_of_covers hc]
  split <;> rfl

/-- **`g^k` already announced**: `g_note(k)` keeps the machine. -/
theorem gNote_of_find {x : Mem GPow} {k : Nat} (hc : x.g.covers k = true)
    (hf : (x.g.index.find (x.g.pow k)).isSome) : x.gNote k = x := by
  show ({ x with g := GPow.note x.g k } : Mem GPow) = x
  have hn : (x.g.index.find (x.g.pow k)).isNone = false := by
    cases h : x.g.index.find (x.g.pow k) <;> simp_all
  have : GPow.note x.g k = x.g := by
    simp only [GPow.note, growTo_of_covers hc, hn, Bool.false_eq_true, ite_false]
  rw [this]

end

/-! ## The leaves -/

public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

/-- **A leaf with no store** keeps the cut. -/
theorem ModeRun.quiet {m m' : MachineData} (h : ModeRun c s0 L m0 o1 a2 a3 s m) {ex : List Region}
    {ret : BitVec 64} (hwf : (c.env m ex [5] ret).WFRo) {S : SState}
    (hm : Match (c.env m ex [5] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8)) (hmem : S.mem = []) :
    ModeRun c s0 L m0 o1 a2 a3 s m' :=
  h.leaf hwf hm hrsp (lim := []) (by simp [writesWithin, hmem]) (by decide) (by simp) rfl rfl

/-- **A leaf with no store**, from `sNone`'s environment. -/
theorem ModeRun.quiet0 {m m' : MachineData} (h : ModeRun c s0 L m0 o1 a2 a3 s m) {ret : BitVec 64}
    (hwf : (c.env m [] [] ret).WFRo) {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8)) (hmem : S.mem = []) :
    ModeRun c s0 L m0 o1 a2 a3 s m' :=
  h.leaf hwf hm hrsp (lim := []) (by simp [writesWithin, hmem]) (by decide) (by simp) rfl rfl

/-- A register a move keeps. -/
theorem MoveLeaf.reg {rs : List Reg64} {S : SState} (h : MoveLeaf rs S) {m m' : MachineData}
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hm : Match (c.env m ex ro ret) S m')
    (r : Reg64) (hr : (Reg64.rsp :: .r11 :: rs).contains r = false) : reg m' r = reg m r :=
  hm.regs r _ (h.2.2.2 r (List.mem_filter.mpr ⟨by cases r <;> simp [allRegs], by simp [hr]⟩))

/-- A register a leaf keeps. -/
theorem Keeps.reg {rs : List Reg64} {S : SState} (h : Keeps S rs) {m m' : MachineData}
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hm : Match (c.env m ex ro ret) S m')
    (r : Reg64) (hr : r ∈ rs) : reg m' r = reg m r :=
  hm.regs r _ (h r hr)

end

/-! ## `GPow::note` -/

public section

variable [Host] {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

/-- **The registers past the note** (at `5053`, `5122`): RBX `K % 64`, R12 `K / 64`, R11 the
`Mem`, R13 to R15 those of `m`. -/
structure NoteRegs (c : Ctx) (K n : Nat) (m : MachineData) (m' : MachineData) : Prop where
  rbx : reg m' .rbx = BitVec.ofNat 64 (K % 64)
  r12 : reg m' .r12 = BitVec.ofNat 64 (K / 64)
  r11 : reg m' .r11 = c.ma
  r13 : reg m' .r13 = reg m .r13
  r14 : reg m' .r14 = reg m .r14
  r15 : reg m' .r15 = reg m .r15
  /-- RSI the strides' count `n`, which the bounds check of `g^K` again reads. -/
  rsi : reg m' .rsi = BitVec.ofNat 64 n

/-- **`GPow::note(K)`, inlined**, from the tag test (`iT`) with `TagRegs`: at `g^K` again (`iB`)
with the `Mem` `gNote K`; or a stop. The walks: the tag test's (`iT`: the tag clear to the insert
`iI`, no slots the panic, else the loop `iL`), the loop's (`iL`: an empty slot to the insert, `g^K`
to `iB`, else on), the insert's call and its return's (`iI + 1` to `iB`); `kS` the insert's
`K`. -/
theorem note_step {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {iT iL iI iB : Nat}
    {cT cL cR : List Nat} {kS : Sym} {ST0 ST1 ST2 SL0 SL1 SL2 SR : SState}
    (hwT : NativeRustcX64.Sym.run ExecuteMem.code jt cT iT (sTag .r9 .rdi [(.r11, .ptr 2 0)]) =
      some [⟨[(tagC, true)], ST0, .at iI⟩, ⟨[(nC, true), (tagC, false)], ST1, .at 8376⟩,
        ⟨[(nC, false), (tagC, false)], ST2, .at iL⟩])
    (hwL : NativeRustcX64.Sym.run ExecuteMem.code jt cL iL (sSlotM .rdx .rdi) =
      some [⟨[(emptyC, true)], SL0, .at iI⟩, ⟨[(foundC, true), (emptyC, false)], SL1, .at iB⟩,
        ⟨[(foundC, false), (emptyC, false)], SL2, .at iL⟩])
    {SC : SState}
    (hwC : NativeRustcX64.Sym.run ExecuteMem.code jt [] iI sNone =
      some [⟨[], SC, .call ProverX64V3Clmul.Hints.indexInsertLabel (iI + 1)⟩])
    (hSC : callLeaf SC = true)
    (hwR : NativeRustcX64.Sym.run ExecuteMem.code jt cR (iI + 1) sNone = some [⟨[], SR, .at iB⟩])
    (hT0 : InsLeaf kS ST0) (hT2 : MoveLeaf [.rdx, .r8, .r9] ST2 ∧ ST2.reg .rdx = some (.load 2 80 8))
    (hL0 : InsLeaf kS SL0) (hL1 : MoveLeaf [.r8] SL1)
    (hL2 : MoveLeaf [.r8, .rdi] SL2 ∧
      SL2.reg .rdi = some (.bin .and .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .rcx)))
    (hR : MoveLeaf [.rsi] SR) (hRs : SR.reg .rsi = some (.load 2 64 8))
    {s : LS} {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + iT)) {K : Nat} (hT : TagRegs c s.hm.gh s.mem.g K st.data)
    (hcov : s.mem.g.covers K = true) (hK : K < ProverAsm.Model.Hints.maxIndex)
    (hkS : ∀ {m : MachineData} {ex ro ret}, ModeRun c s0 L m0 o1 a2 a3 s m →
      reg m .r13 = reg st.data .r13 → (kS.eval (c.env m ex ro ret)).setWidth 32 = BitVec.ofNat 32 K)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (K / 64)) (hrsi : reg st.data .rsi = BitVec.ofNat 64 s.mem.g.strides.size)
    (hnote : MemNoteSpec c.rt c.S) (hbaby : BabyBlocksPos) {R : MachineState → Prop} {F : Prop}
    (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iB) → ∀ s' : LS,
      ModeRun c s0 L m0 o1 a2 a3 s' st'.data → s'.mem = s.mem.gNote K →
      NoteRegs c K s.mem.g.strides.size st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hon := h.run.on
  have H := hon.held
  have hco := H.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  set y := (s.mem.g.pow K).lane.toBitVec with hy
  have hn2 := hco.n_pos
  have hnle := hco.n_le
  have hhl := hco.home_lt y
  have hky : kOf y = s.mem.g.pow K := rfl
  -- The registers the probe keeps, against `st`.
  let Kept (m : MachineData) : Prop :=
    reg m .rax = y ∧ reg m .rcx = BitVec.ofNat 64 (co.n - 1) ∧ reg m .r11 = c.ma ∧
      ∀ r ∈ [Reg64.rbx, .rsi, .r12, .r13, .r14, .r15], reg m r = reg st.data r
  have hK0 : Kept st.data := ⟨hT.rax, hT.rcx, hT.r11, fun r _ ↦ rfl⟩
  -- **The note's end** from a state with the `Mem` `x = gNote K`, the registers kept.
  have fin : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iB) → ∀ s' : LS,
      ModeRun c s0 L m0 o1 a2 a3 s' st'.data → s'.mem = s.mem.gNote K →
      reg st'.data .r11 = c.ma →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) →
      reg st'.data .rsi = BitVec.ofNat 64 s.mem.g.strides.size →
      Eventually (step1 Host.exe) R st' := fun st' hpc' s' H' hx h11 hk hsi ↦
    cont st' hpc' s' H' hx ⟨(hk .rbx (by simp)).trans hT.rbx, (hk .r12 (by simp)).trans hr12,
      h11, hk .r13 (by simp), hk .r14 (by simp), hk .r15 (by simp), hsi⟩
  -- **The insert**, `g^K` missed: at `iI` with the registers kept.
  have ins : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + iI) →
      ModeRun c s0 L m0 o1 a2 a3 s st1.data → (s.mem.g.index.find (s.mem.g.pow K)).isNone →
      reg st1.data .rdi = c.ma + 72#64 → reg st1.data .rsi = y → u32Arg st1.data .rdx = K →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st1 := by
    intro st1 hpc1 H1 hmiss hrdi hrsi1 hu hk1
    refine H1.call (Wc := fun _ ↦ False) (eb := []) (x' := s.mem.gNote K) (rt := fun _ _ ↦ True)
      hpl h0 hwC hSC hpc1 (hnote s.σ s.hm s.mem s.tb c.ma K).at
      (fun m1 hr _ _ hpre ↦ ⟨hpre, by rw [hr .rdi (by decide), hrdi], hK, hcov, hmiss,
        by rw [hr .rsi (by decide), hrsi1], by
          unfold u32Arg at hu ⊢; rw [hr .rdx (by decide)]; exact hu⟩)
      (fun m1 m' _ hq ↦ hq) (fun p hp ↦ hp.elim) hbaby (fun _ h ↦ hstop _ (.inl h))
      fun st2 hpc2 σ' hm' tb' hrun _ _ _ _ _ hsaved ↦ ?_
    have H2 := hrun rfl
    obtain ⟨hwf2, hm2⟩ := H2.run.on.none_match 0
    refine walk_then hpl hwR hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    refine fin st3 hpc3 _ (H2.quiet0 hwf2 hm3 hR.1 hR.2.1) rfl
      ((hm3.regs _ _ hR.2.2.1).trans (ptr2_eval _ _ _ _)) (fun r hr ↦ ?_)
      ((hm3.regs _ _ hRs).trans (H2.run.on.l64.trans (by rw [show (s.mem.gNote K).g.strides = _ from gNote_strides hcov])))
    have hsv : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsaved
    have hk2 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st2.data r = reg st.data r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsv _ (by decide)).trans (hk1 _ (by simp))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (hR.reg hm3 _ (by decide)).trans (hk2 _ (by simp))
  have hK32 : K < 2 ^ 32 := by
    have : ProverAsm.Model.Hints.maxIndex = 2 ^ 30 := rfl
    omega
  -- **An insert leaf** (`InsLeaf`) from a state `m` of the probe.
  have insLeaf : ∀ {m : MachineData} {ex : List Region} {ret : BitVec 64} {S : SState}
      {st1 : MachineState}, ModeRun c s0 L m0 o1 a2 a3 s m → Kept m →
      (c.env m ex [5] ret).WFRo → InsLeaf kS S → Match (c.env m ex [5] ret) S st1.data →
      st1.pc = Host.addrOf (k + iI) → (s.mem.g.index.find (s.mem.g.pow K)).isNone →
      Eventually (step1 Host.exe) R st1 := by
    intro m ex ret S st1 Hm hKm hwf hI hm1 hpc1 hmiss
    obtain ⟨hrsp, hmem, hrdi, hrsi, hrdx, -, hkeep⟩ := hI
    refine ins st1 hpc1 (Hm.quiet hwf hm1 hrsp hmem) hmiss ?_ ?_ ?_ fun r hr ↦ ?_
    · rw [show reg st1.data .rdi = _ from hm1.regs _ _ hrdi]
      have := eval_ptr (env := c.env m ex [5] ret)
        (c.env_base_fixed m ex [5] ret (j := 2) (r := (c.ma, memBytes)) rfl) 72
      simpa using this
    · exact (hm1.regs _ _ hrsi).trans hKm.1
    · unfold u32Arg
      rw [show reg st1.data .rdx = _ from hm1.regs _ _ hrdx]
      rw [hkS Hm (hKm.2.2.2 .r13 (by simp)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK32]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact (hkeep.reg hm1 _ (by simp)).trans (hKm.2.2.2 _ (by simp))
  -- **The tag test.**
  obtain ⟨hwfT, hmT, hbT⟩ := hon.tag_env (tR := .r9) (iR := .rdi) (q := homeOf co y) hhl hT.r9
    hT.rdi (rs := [(.r11, .ptr 2 0)]) 0 (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      exact hT.r11.trans (ptr2_eval _ _ _ _).symm)
  set envT := c.env st.data [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)] [5] 0
  have htag := tagC_eval (env := envT) _ hbT
  have hn64 : envT.regs .rdx = BitVec.ofNat 64 co.n := hT.rdx
  refine walk_then hpl hwT hwfT ⟨trivial, trivial, trivial, trivial⟩ hpc hmT
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨_, hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The tag clear: a miss.
    refine insLeaf h hK0 hwfT hT0 hm1 hpc1 ?_
    have hf := find_of_tag_clear hco (y := y) hT.r8 (by
      have h1 : (!(SBool.cmp .bit .W32 (.un (.zext .W8) .W32 (.load 5 0 1))
          (.bin .and .W32 (.reg .r8) (.lit 7))).eval envT) = true := hc
      rw [htag] at h1
      simp only [Bool.not_eq_true'] at h1; exact h1)
    rw [Option.isNone_iff_eq_none]; exact hf
  · -- No slots: the index has at least two.
    exfalso
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (envT.regs .rdx) (envT.regs .rdx))
        (BitVec.ofNat 64 0) = true := hc
    rw [hn64] at h0
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.and_self, beq_iff_eq] at h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    rw [Nat.mod_eq_of_lt (show co.n < 2 ^ 64 by omega)] at this
    omega
  -- **The probe loop** from the home slot of `y`: at offset `j`, RDX the slots, RDI the slot.
  have hsl := hon.l80 (ex := [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)]) (ro := [5])
    (ret := 0)
  refine probe_loop hco.wf (y := y) (fun j st1 ↦ st1.pc = Host.addrOf (k + iL) ∧
      ModeRun c s0 L m0 o1 a2 a3 s st1.data ∧ Kept st1.data ∧
      reg st1.data .rdx = s.hm.gh.index.slots ∧
      reg st1.data .rdi = BitVec.ofNat 64 ((homeOf co y + j) % co.n))
    (fun j st1 P hj hfull next ↦ ?_) ⟨hpc1, h.quiet hwfT hm1 hT2.1.1 hT2.1.2.1, ?_, ?_, ?_⟩
  rotate_left
  · obtain ⟨hT2', -⟩ := hT2
    refine ⟨(hT2'.reg hm1 .rax (by decide)).trans hT.rax, (hT2'.reg hm1 .rcx (by decide)).trans hT.rcx,
      (hm1.regs _ _ hT2'.2.2.1).trans (ptr2_eval _ _ _ _), fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hT2'.reg hm1 _ (by decide)
  · exact (hm1.regs _ _ hT2.2).trans hsl
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hhl, ← hT.rdi]
    exact hT2.1.reg hm1 .rdi (by decide)
  -- One probe: the slot `q`.
  obtain ⟨hpc1, H1, hK1, hp1, hi1⟩ := P
  have hq : (homeOf co y + j) % co.n < co.n := Nat.mod_lt _ (by omega)
  obtain ⟨hwfL, hmL, hkey, -⟩ := H1.run.on.slot_env (pR := .rdx) (iR := .rdi) hq hp1 hi1
    (rs := [(.r11, .ptr 2 0)]) 0 (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      exact hK1.2.2.1.trans (ptr2_eval _ _ _ _).symm)
  set envL := c.env st1.data
    [(s.hm.gh.index.slots + BitVec.ofNat 64 (16 * ((homeOf co y + j) % co.n)), 16)] [5] 0
  have hkey' : envL.load 5 0 8 = (slotAt co y j).1.lane.toBitVec := hkey
  have hrax : envL.regs .rax = y := hK1.1
  -- The slot's key against `0` and `y`.
  have hz : ∀ b, emptyC.eval envL = b → ((slotAt co y j).1 = 0 ↔ b = true) := fun b hb ↦ by
    simp only [emptyC, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self, hkey'] at hb
    subst hb
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact (kOf_eq (beq_iff_eq.mp h0)).trans rfl
  have hy' : ∀ b, foundC.eval envL = b → ((slotAt co y j).1 = kOf y ↔ b = true) := fun b hb ↦ by
    simp only [foundC, SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits,
      BitVec.setWidth_eq, hkey', hrax] at hb
    subst hb
    constructor
    · intro h1; rw [h1]; simp
    · intro h1; exact kOf_eq (beq_iff_eq.mp h1)
  -- The registers a move keeps.
  have kept : ∀ {S : SState} {rs : List Reg64} {st2 : MachineState}, MoveLeaf rs S →
      Match envL S st2.data → (∀ r ∈ [Reg64.rax, .rcx, .rbx, .rsi, .r12, .r13, .r14, .r15],
        (Reg64.rsp :: .r11 :: rs).contains r = false) → Kept st2.data :=
    fun hS hm2 hrs ↦ ⟨(hS.reg hm2 .rax (hrs _ (by simp))).trans hK1.1,
      (hS.reg hm2 .rcx (hrs _ (by simp))).trans hK1.2.1,
      (hm2.regs _ _ hS.2.2.1).trans (ptr2_eval _ _ _ _), fun r hr ↦
        (hS.reg hm2 r (hrs r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))).trans
          (hK1.2.2.2 r hr)⟩
  refine walk_then hpl hwL hwfL ⟨trivial, trivial, trivial, trivial⟩ hpc1 hmL
    ⟨fun st2 ⟨hm2, ⟨hc, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, ⟨hc1, hc0, _⟩, hpc2⟩ ↦ ?_,
      fun st2 ⟨hm2, ⟨hc1, hc0, _⟩, hpc2⟩ ↦ ?_, trivial⟩
  · -- An empty slot: a miss.
    refine insLeaf H1 hK1 hwfL hL0 hm2 hpc2 ?_
    rw [Option.isNone_iff_eq_none]
    exact find_of_empty hco.wf hj hfull ((hz _ hc).2 rfl)
  · -- `g^K` found: the `Mem` kept.
    have h0 : (slotAt co y j).1 ≠ 0 := fun h ↦ by have := (hz _ hc0).1 h; simp at this
    have hfy := (hy' _ hc1).2 rfl
    have hf : co.t.find (kOf y) = some (slotAt co y j).2 :=
      find_of_found hco.wf (hfy ▸ h0) (hfy ▸ slot_some hq)
    have hx : s.mem.gNote K = s.mem := gNote_of_find hcov (by
      show (co.t.find (kOf y)).isSome; rw [hf]; rfl)
    refine fin st2 hpc2 s (H1.quiet hwfL hm2 hL1.1 hL1.2.1) hx.symm ?_ (fun r hr ↦ ?_)
      ((hL1.reg hm2 .rsi (by decide)).trans ((hK1.2.2.2 .rsi (by simp)).trans hrsi))
    · exact (hm2.regs _ _ hL1.2.2.1).trans (ptr2_eval _ _ _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact (hL1.reg hm2 _ (by decide)).trans (hK1.2.2.2 _ (by simp))
  · -- Another key: the next slot.
    have h0 : (slotAt co y j).1 ≠ 0 := fun h ↦ by have := (hz _ hc0).1 h; simp at this
    have hne : (slotAt co y j).1 ≠ kOf y := fun h ↦ by have := (hy' _ hc1).1 h; simp at this
    obtain ⟨hL2', hL2r⟩ := hL2
    refine next st2 h0 hne ⟨hpc2, H1.quiet hwfL hm2 hL2'.1 hL2'.2.1,
      kept hL2' hm2 (by decide), (hL2'.reg hm2 .rdx (by decide)).trans hp1, ?_⟩
    rw [show reg st2.data .rdi = _ from hm2.regs _ _ hL2r]
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [show envL.regs .rdi = reg st1.data .rdi from rfl, hi1,
      show envL.regs .rcx = reg st1.data .rcx from rfl, hK1.2.1, hco.n_sub]
    have hn := hco.n_le
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (homeOf co y + j) % co.n < 2 ^ 64 by omega),
      show (1 : Nat) % 2 ^ 64 = 1 from rfl,
      Nat.mod_eq_of_lt (show (homeOf co y + j) % co.n + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ co.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
      Nat.and_two_pow_sub_one_eq_mod, ← hco.pow, Nat.mod_add_mod, Nat.add_assoc,
      Nat.mod_eq_of_lt (show (homeOf co y + (j + 1)) % co.n < 2 ^ 64 by
        have := Nat.mod_lt (homeOf co y + (j + 1)) (show 0 < co.n by omega); omega)]

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
