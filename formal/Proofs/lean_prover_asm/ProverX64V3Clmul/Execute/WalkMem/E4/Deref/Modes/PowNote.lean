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

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)
open ProverX64V3Clmul.Hints (GPowHdr IndexHdr)
open ProverX64V3Clmul.Hints.FindProof (mixB homeOf kOf)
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

/-- **`g^k` already announced**: `g_note(k)` keeps the machine. -/
theorem gNote_of_find {x : Mem GPow} {k : Nat} (hc : x.g.covers k = true)
    (hf : (x.g.index.find (x.g.pow k)).isSome) : x.gNote k = x := by
  show ({ x with g := GPow.note x.g k } : Mem GPow) = x
  have : GPow.note x.g k = x.g := by
    simp only [GPow.note, growTo_of_covers hc]
    rw [if_neg (by simpa using hf)]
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

omit [Host] in
/-- A register a move keeps. -/
theorem MoveLeaf.reg [Kraken.Labels] {rs : List Reg64} {S : SState} (h : MoveLeaf rs S) {env : Env}
    {m' : MachineData} (hm : Match env S m') (r : Reg64)
    (hr : (allRegs.filter fun r ↦ !((Reg64.rsp :: .r11 :: rs).contains r)).contains r = true) :
    reg m' r = env.regs r :=
  hm.regs r _ (h.2.2.2 r (List.elem_iff.mp hr))

omit [Host] in
/-- A register a leaf keeps. -/
theorem Keeps.reg [Kraken.Labels] {rs : List Reg64} {S : SState} (h : Keeps S rs) {env : Env}
    {m' : MachineData} (hm : Match env S m') (r : Reg64) (hr : rs.contains r = true) :
    reg m' r = env.regs r :=
  hm.regs r _ (h r (List.elem_iff.mp hr))

end

/-! ## `GPow::note` -/

public section

variable [Host] {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

/-- **The registers past the note** (at `5053`, `5122`): RBX `K % 64`, R12 `K / 64`, RSI the
strides' count, R11 the `Mem`, R13 to R15 those of `m`. -/
structure NoteRegs (c : Ctx) (K : Nat) (x : Mem GPow) (m : MachineData) (m' : MachineData) :
    Prop where
  rbx : reg m' .rbx = BitVec.ofNat 64 (K % 64)
  r12 : reg m' .r12 = BitVec.ofNat 64 (K / 64)
  rsi : reg m' .rsi = BitVec.ofNat 64 x.g.strides.size
  r11 : reg m' .r11 = c.ma
  r13 : reg m' .r13 = reg m .r13
  r14 : reg m' .r14 = reg m .r14
  r15 : reg m' .r15 = reg m .r15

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
    (hR : MoveLeaf [.rsi] SR ∧ SR.reg .rsi = some (.load 2 64 8))
    {s : LS} {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + iT)) {K : Nat} (hT : TagRegs c s.hm.gh s.mem.g K st.data)
    (hcov : s.mem.g.covers K = true) (hK : K < ProverAsm.Model.Hints.maxIndex)
    (hkS : ∀ {m : MachineData} {ex ro ret}, ModeRun c s0 L m0 o1 a2 a3 s m →
      reg m .r13 = reg st.data .r13 → (kS.eval (c.env m ex ro ret)).setWidth 32 = BitVec.ofNat 32 K)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 s.mem.g.strides.size)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (K / 64))
    (hnote : MemNoteSpec c.rt c.S) (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iB) → ∀ s' : LS,
      ModeRun c s0 L m0 o1 a2 a3 s' st'.data → s'.mem = s.mem.gNote K →
      NoteRegs c K s'.mem st.data st'.data → Eventually (step1 Host.exe) R st') :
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
      reg st'.data .rsi = BitVec.ofNat 64 s'.mem.g.strides.size → reg st'.data .r11 = c.ma →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st' := fun st' hpc' s' H' hx hsi h11 hk ↦
    cont st' hpc' s' H' hx ⟨(hk .rbx (by simp)).trans hT.rbx, (hk .r12 (by simp)).trans hr12, hsi,
      h11, hk .r13 (by simp), hk .r14 (by simp), hk .r15 (by simp)⟩
  -- **The insert**, `g^K` missed: at `iI` with the registers kept.
  have ins : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + iI) →
      ModeRun c s0 L m0 o1 a2 a3 s st1.data → (s.mem.g.index.find (s.mem.g.pow K)).isNone →
      reg st1.data .rdi = c.ma + 72#64 → reg st1.data .rsi = y → u32Arg st1.data .rdx = K →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st1 := by
    intro st1 hpc1 H1 hmiss hrdi hrsi1 hu hk1
    refine H1.call (Wc := fun _ ↦ False) (eb := []) (x' := s.mem.gNote K) (rt := fun _ _ ↦ True)
      hpl h0 hwC hSC hpc1 (hnote s.σ s.hm s.mem s.tb c.ma K)
      (fun m1 hr hpre ↦ ⟨hpre, by rw [hr .rdi (by decide), hrdi], hK, hcov, hmiss,
        by rw [hr .rsi (by decide), hrsi1], by
          unfold u32Arg at hu ⊢; rw [hr .rdx (by decide)]; exact hu⟩)
      (fun m1 m' _ hq ↦ hq) (fun p hp ↦ hp.elim) hbaby hstop
      fun st2 hpc2 σ' hm' tb' hrun _ _ _ _ _ hsaved ↦ ?_
    have H2 := hrun rfl
    obtain ⟨hwf2, hm2⟩ := H2.run.on.none_match 0
    refine walk_then hpl hwR hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    obtain ⟨hR', hRsi⟩ := hR
    refine fin st3 hpc3 _ (H2.quiet0 hwf2 hm3 hR'.1 hR'.2.1) rfl
      ((hm3.regs _ _ hRsi).trans H2.run.on.l64) ((hm3.regs _ _ hR'.2.2.1).trans (ptr2_eval _ _ _ _))
      fun r hr ↦ ?_
    have hsv : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsaved
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (hR'.reg hm3 _ (by decide)).trans ((hsv _ rfl).trans (hk1 _ (by simp)))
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
    · rw [hkeep.reg hm1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)]
      exact hKm.2.2.2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
  -- **The tag test.**
  obtain ⟨hwfT, hmT, hbT⟩ := hon.tag_env (tR := .r9) (iR := .rdi) (q := homeOf co y) hhl hT.r9
    hT.rdi (rs := [(.r11, .ptr 2 0)]) 0 (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      exact hT.r11.trans (ptr2_eval _ _ _ _).symm)
  set envT := c.env st.data [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)] [5] 0
  have htag := tagC_eval (env := envT) _ hbT
  have hn64 : envT.regs .rdx = BitVec.ofNat 64 co.n := hT.rdx
  refine walk_then hpl hwT hwfT ⟨trivial, trivial, trivial, trivial⟩ hpc hmT
    ⟨fun st1 ⟨hm1, ⟨hc, -⟩, hpc1⟩ ↦ ?_, fun st1 ⟨-, ⟨hc, -⟩, -⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨-, hc, -⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The tag clear: a miss.
    refine insLeaf h hK0 hwfT hT0 hm1 hpc1 ?_
    have hf := find_of_tag_clear hco (y := y) hT.r8 (by
      have : tagC.eval envT = true := hc
      simp only [tagC, SBool.eval, Bool.not_eq_true'] at this
      rw [htag] at this
      exact this)
    rw [Option.isNone_iff_eq_none]; exact hf
  · sorry
  · sorry

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
