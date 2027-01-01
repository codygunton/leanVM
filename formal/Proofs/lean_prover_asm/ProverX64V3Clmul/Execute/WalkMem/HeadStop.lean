module

public import ProverX64V3Clmul.Execute.WalkMem.Head

/-!
# `walk::<Mem>`'s loop head: the stop (x86-64)

The head's stop tests past the `at` entry (`Head.lean`'s stage B), each from its walk in
`HeadWalks.lean`:

- `head_C` (157, `Stop::First`): the pc's list's mark; none (182), or the marked stream past its
  bounds check (166);
- `head_C2` (166): the marked stream at its start, the stop reached (the write-back, 7396), else
  182;
- `head_D` (170, `Stop::At`): another pc (182), or the stop's stream past its bounds check (179);
- `head_D2` (179): the stop's stream at the stop's pops, the stop reached (7390), else 182.

Each takes its continuations at 182 and the next stage, which the head's assembly
(`HeadPass.lean`) discharges.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan HintList walk walkEmits walkHead)

@[expose] public section

/-- List `j`'s 28 bytes: its hints' pointer and count, its first stream, its mark. -/
abbrev listReg (c : Ctx) (j : Nat) : Region := (c.ph.lists + BitVec.ofNat 64 (32 * j), 28)

/-- The mark word is `u32::MAX` exactly for `None`. -/
theorem markWord_eq {mk : Option Nat} (h : ∀ m, mk = some m → m < 2 ^ 32 - 1) :
    (markWord mk = 2 ^ 32 - 1 ↔ mk = none) ∧ markWord mk < 2 ^ 32 := by
  cases mk with
  | none => exact ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, by simp only [markWord]; omega⟩
  | some m =>
    have := h m rfl
    exact ⟨⟨fun h' ↦ absurd h' (by simp only [markWord]; omega), fun h' ↦ absurd h' (by simp)⟩,
      by simp only [markWord]; omega⟩

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **The environment of a stage that reads the pc's `at` entry and list**: well formed, regions
`5` and `6` read-only, then any further regions `ex'` of the loop's blocks. -/
theorem env_at_list_wf {s : LS} {m : MachineData} (H : PassCore c a L s m) {l : HintList}
    (hl : c.plan.lists s.r.pc = some l) (hlt : s.r.pc < c.plan.prog.size) {ex' : List Region}
    (hex' : ∀ e ∈ ex', Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hlen : ex'.length ≤ 1) {ro : List Nat} (hro : ro = [5, 6] ++ ex'.map (fun _ ↦ 7))
    {ret : BitVec 64} :
    (c.env m ([atReg c s.r.pc, listReg c (c.ph.atv s.r.pc - 1)] ++ ex') ro ret).WFRo := by
  subst hro
  have hon := H.on
  have hPA := c.K.shared_plan _ _ _ _ _ hon.held.shared
  obtain ⟨hatW, hatM⟩ := hPA.atEntry s.r.pc hlt
  obtain ⟨hnwA, hrdA⟩ := c.K.shared_at _ _ _ _ _ hon.held.shared s.r.pc hlt
  rw [hl] at hatM
  obtain ⟨hat0, hatN, -⟩ := hatM
  obtain ⟨hnwL, hrdL⟩ :=
    c.K.shared_lists _ _ _ _ _ hon.held.shared (c.ph.atv s.r.pc - 1) (by omega)
  refine hon.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) (fun j j' e e' hne hro hj hj' ↦ ?_)
  · rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨hatW.1, hnwA⟩
      · exact ⟨fun j hj ↦ (hon.held.readsOk _ (hrdL j hj)).2.1, hnwL⟩
    · exact ⟨(hex' e he).1, (hex' e he).2.1⟩
  · rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hon.reads_apart hnwA (Nat.succ_pos _) hrdA
      · exact hon.reads_apart hnwL (Nat.succ_pos _) hrdL
    · exact (hex' e he).2.2
  · exfalso
    have h1 := (List.getElem?_eq_some_iff.mp hj).1
    have h2 := (List.getElem?_eq_some_iff.mp hj').1
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
    rcases hro with hro | hro <;>
      · apply hro
        rcases ex' with _ | ⟨x, _ | ⟨y, t⟩⟩
        · simp only [List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
          simp only [List.length_nil] at h1 h2
          omega
        · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false]
          simp only [List.length_cons, List.length_nil] at h1 h2
          omega
        · simp only [List.length_cons] at hlen; omega

/-- The `at` entry's and the list's values, as a stage's environment reads them. -/
theorem at_list_evals {s : LS} {m : MachineData} (H : PassCore c a L s m) {l : HintList}
    (hl : c.plan.lists s.r.pc = some l) (hlt : s.r.pc < c.plan.prog.size) {env : Env}
    (hb5 : env.base 5 = c.ph.atp + BitVec.ofNat 64 (4 * s.r.pc))
    (hb6 : env.base 6 = c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)))
    (hmem : env.mem0 = m.dmem) :
    0 < c.ph.atv s.r.pc ∧ c.ph.atv s.r.pc ≤ c.ph.nLists ∧ c.ph.atv s.r.pc < 2 ^ 32 ∧
      ListAt hintFields m.dmem (c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)))
        c.ph.streams c.ph.nStreams (c.ph.lhp (c.ph.atv s.r.pc - 1)) (c.ph.lfirst (c.ph.atv s.r.pc - 1)) l ∧
      (Sym.load 5 0 4).eval env = BitVec.ofNat 64 (c.ph.atv s.r.pc) ∧
      lsI.eval env = BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)) ∧
      (Sym.load 6 24 4).eval env = BitVec.ofNat 64 (markWord l.mark) ∧
      (Sym.load 6 16 8).eval env = BitVec.ofNat 64 (c.ph.lfirst (c.ph.atv s.r.pc - 1)) ∧
      (Sym.load 6 8 8).eval env = BitVec.ofNat 64 l.hints.length ∧
      (Sym.load 6 0 8).eval env = c.ph.lhp (c.ph.atv s.r.pc - 1) := by
  have hPA := c.K.shared_plan _ _ _ _ _ H.on.held.shared
  obtain ⟨hatW, hatM⟩ := hPA.atEntry s.r.pc hlt
  rw [hl] at hatM
  obtain ⟨hat0, hatN, hLA⟩ := hatM
  have hatv : c.ph.atv s.r.pc < 2 ^ 32 := by have := lt_of_wordAt hatW; simpa using this
  rw [← hmem] at hatW
  have hLA' := hLA
  rw [← hmem] at hLA'
  have eAt : (Sym.load 5 0 4).eval env = BitVec.ofNat 64 (c.ph.atv s.r.pc) :=
    load_of_wordAt hb5 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hatW)
  refine ⟨hat0, hatN, hatv, hLA, eAt, ?_, load_of_wordAt hb6 hLA'.mark, load_of_wordAt hb6 hLA'.firstW,
    load_of_wordAt hb6 hLA'.len, ?_⟩
  · show BinOp.apply .shl .W64 (BinOp.apply .sub .W64 ((Sym.load 5 0 4).eval env) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 5) = _
    rw [eAt, sub64_one (by omega) (by omega), shl5]
  · have hp0 : WordAt env.mem0 (c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)) +
        BitVec.ofNat 64 0) 8 (c.ph.lhp (c.ph.atv s.r.pc - 1)).toNat := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hLA'.ptr
    show env.load 6 0 8 = _
    rw [load_of_wordAt hb6 hp0, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## `Stop::First` -/

/-- **`Stop::First`, the list's mark** (157): no mark (182), the marked stream past its bounds check
(166), or `panic_bounds_check`. -/
theorem head_C (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 157)) (A : AtList c a L s st.data) (hst : c.stop = .first)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 s.r.pc) (hrax : reg st.data .rax = c.ph.lists)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)))
    (k182 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 182) → At182 c a L s st'.data →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st')
    (k166 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 166) → HeadCore c a L s st'.data →
      WordAt st'.data.dmem (c.slot 20) 4 s.r.pc → WordAt st'.data.dmem (c.slot 432) 8 s.r.pc →
      ∀ (l : HintList) (mk : Nat), c.plan.lists s.r.pc = some l → l.mark = some mk →
      mk < s.r.streams.size → reg st'.data .rdi = BitVec.ofNat 64 s.r.pc →
      reg st'.data .rax = BitVec.ofNat 64 (5 * mk) → reg st'.data .rcx = s.hs.ptr →
      reg st'.data .rdx = BitVec.ofNat 64 s.r.steps →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st') :
    Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st := by
  have H := A.core
  have hon := H.on
  obtain ⟨l, hl⟩ := A.some
  have hpcL := H.pcLt
  set env := c.env st.data ([atReg c s.r.pc, listReg c (c.ph.atv s.r.pc - 1)] ++ [])
    [5, 6] (Host.addrOf (k + 8090)).toBitVec with henv
  have hwf : env.WFRo := env_at_list_wf H.toPassCore hl A.pcLt (ex' := []) (by simp) (by simp) rfl
  have hb5 : env.base 5 = c.ph.atp + BitVec.ofNat 64 (4 * s.r.pc) := Env.base_eq rfl
  have hb6 : env.base 6 = c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)) :=
    Env.base_eq rfl
  obtain ⟨hat0, hatN, hatv, hLA, eAt, eLsI, eMark, -, -, -⟩ := at_list_evals H.toPassCore hl A.pcLt hb5 hb6 rfl
  have hmk := markWord_eq hLA.markLt
  have e1 : (Sym.reg .rdi).eval env = BitVec.ofNat 64 s.r.pc := hrdi
  have e3 : (Sym.un .trunc .W32 (.reg .rdi)).eval env = BitVec.ofNat 64 s.r.pc := by
    show UnOp.apply .trunc .W32 ((Sym.reg .rdi).eval env) = _
    rw [e1, trunc32_ofNat hpcL]
  have eAtp : (Sym.load 0 1832 8).eval env = c.ph.atp := by
    show env.load 0 (1824 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1824) (n := 8) (v := c.ph.atp.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have eLists : (Sym.load 0 1816 8).eval env = c.ph.lists := by
    show env.load 0 (1808 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1808) (n := 8) (v := c.ph.lists.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have eLen : (Sym.load 0 720 8).eval env = BitVec.ofNat 64 s.r.streams.size :=
    load_slot' (hon.slotWord (o := 712) (n := 8) (v := s.r.streams.size) (by simp [slotWords]))
  have hszL : s.r.streams.size < 2 ^ 64 := by
    have := lt_of_wordAt (hon.slotWord (o := 712) (n := 8) (v := s.r.streams.size)
      (by simp [slotWords]))
    simpa using this
  have hm : Match env (handlerS [4, 28] [5, 6] (hdR ++ [(.rax, .load 0 1816 8), (.r12, lsI)]) []
      [(atA, 5, 0), (lsA, 6, 0)]) st.data := by
    refine hon.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) fun q hq ↦ ?_
    · rcases List.mem_append.mp hp with hp | hp
      · exact hdR_regs H.toPassCore p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hrax.trans eLists.symm
        · exact hr12.trans eLsI.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 ((Sym.load 0 1832 8).eval env)
          (BinOp.apply .mul .W64 ((Sym.un .trunc .W32 (.reg .rdi)).eval env) (BitVec.ofNat 64 4)) = _
        rw [eAtp, e3, hb5]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
        rw [mul4]
      · show BinOp.apply .add .W64 ((Sym.load 0 1816 8).eval env) (lsI.eval env) = _
        rw [eLists, eLsI, hb6]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  have hmL : markWord l.mark < 2 ^ 64 := by have := hmk.2; omega
  have cM := eq64 hmL (show 4294967295 < 2 ^ 64 by decide)
  have cL := ult64 hszL hmL
  have cE := eq64 hszL hmL
  obtain ⟨m0, w0, c0, r0sp, r0bp, r014⟩ := wC_S0
  obtain ⟨m2, w2, a2, i2, x2, d2, r2sp, r2bp, r214⟩ := wC_S2
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  refine walk_then hpl wC hwf ⟨trivial, rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, eMark, eLen, lit_eval, cM, cL, cE, Bool.or_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq, Bool.or_eq_false_iff, and_true] at hc
  · -- no mark
    have hnone : l.mark = none := hmk.1.1 (by omega)
    have H' := H.leaf hwf hm' r0sp r0bp r014 w0 (by decide)
    refine k182 st' hpc' ⟨H', by rw [rg hm' c0]; exact A.rcx,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) A.w20,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) A.w432, A.pcLt, A.head, ?_⟩
    simp [Plan.reached, hl, hst, hnone]
  · -- `panic_bounds_check`: dead, the mark names a stream
    exfalso
    obtain ⟨mk, hmkv⟩ : ∃ mk, l.mark = some mk := by
      cases h : l.mark with
      | none => exact absurd (hmk.1.2 h) (by omega)
      | some mk => exact ⟨mk, rfl⟩
    have hmw : markWord l.mark = mk := by rw [hmkv]; rfl
    have h1 := (A.core.wf.streams s.r.pc l hl).2 mk hmkv
    have h2 := A.core.streams.1
    omega
  · -- the marked stream
    obtain ⟨mk, hmkv⟩ : ∃ mk, l.mark = some mk := by
      cases h : l.mark with
      | none => exact absurd (hmk.1.2 h) (by omega)
      | some mk => exact ⟨mk, rfl⟩
    have hmw : markWord l.mark = mk := by rw [hmkv]; rfl
    have H' := H.leaf hwf hm' r2sp r2bp r214 w2 (by decide)
    refine k166 st' hpc' H' (hon.slot_keep hwf hm' w2 rfl (by decide) (by decide) A.w20)
      (hon.slot_keep hwf hm' w2 rfl (by decide) (by decide) A.w432) l mk hl hmkv (by omega) (by rw [rg hm' i2]; exact e1) ?_ ?_ (by rw [rg hm' d2]; exact A.rcx)
    · rw [rg hm' a2]
      show BinOp.apply .add .W64 ((Sym.load 6 24 4).eval env)
        (BinOp.apply .mul .W64 ((Sym.load 6 24 4).eval env) (BitVec.ofNat 64 4)) = _
      rw [eMark, hmw]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, show mk + mk * 4 = 5 * mk by omega]
    · rw [rg hm' x2]
      show env.load 0 (1272 + 8) 8 = _
      rw [load_slot' (hon.slotWord (o := 1272) (n := 8) (v := s.hs.ptr.toNat) (by simp [slotWords])),
        BitVec.ofNat_toNat]; rfl

/-- **`Stop::First`, the marked stream** (166): not at its start (182), or the stop reached, at the
write-back (7396) with `true`. -/
theorem head_C2 (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 166)) (H : HeadCore c a L s st.data)
    (w20 : WordAt st.data.dmem (c.slot 20) 4 s.r.pc) (w432 : WordAt st.data.dmem (c.slot 432) 8 s.r.pc)
    (hlt : s.r.pc < c.plan.prog.size) (hhd : walkHead c.plan s.r = .ok false)
    (hst : c.stop = .first) {l : HintList} {mk : Nat} (hl : c.plan.lists s.r.pc = some l) (hmkv : l.mark = some mk)
    (hms : mk < s.r.streams.size) (hrdi : reg st.data .rdi = BitVec.ofNat 64 s.r.pc)
    (hrax : reg st.data .rax = BitVec.ofNat 64 (5 * mk)) (hrcx : reg st.data .rcx = s.hs.ptr)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 s.r.steps)
    (k182 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 182) → At182 c a L s st'.data →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st') :
    Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st := by
  have hon := H.on
  have hpcL := H.pcLt
  obtain ⟨hmS, hnwS, hapS⟩ := hon.stream_region hms
  set env := c.env st.data ([atReg c s.r.pc, listReg c (c.ph.atv s.r.pc - 1)] ++ [streamReg s mk])
    [5, 6, 7] 0 with henv
  have hwf : env.WFRo := env_at_list_wf H.toPassCore hl hlt (fun e he ↦ by
    simp only [List.mem_singleton] at he; subst he; exact ⟨hmS, hnwS, hapS⟩) (by simp) rfl
  have hb5 : env.base 5 = c.ph.atp + BitVec.ofNat 64 (4 * s.r.pc) := Env.base_eq rfl
  have hb6 : env.base 6 = c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv s.r.pc - 1)) :=
    Env.base_eq rfl
  have hb7 : env.base 7 = s.hs.ptr + BitVec.ofNat 64 (40 * mk) := Env.base_eq rfl
  obtain ⟨hat0, hatN, hatv, hLA, eAt, eLsI, eMark, -, -, -⟩ := at_list_evals H.toPassCore hl hlt hb5 hb6 rfl
  have hmw : markWord l.mark = mk := by rw [hmkv]; rfl
  have e1 : (Sym.reg .rdi).eval env = BitVec.ofNat 64 s.r.pc := hrdi
  have e3 : (Sym.un .trunc .W32 (.reg .rdi)).eval env = BitVec.ofNat 64 s.r.pc := by
    show UnOp.apply .trunc .W32 ((Sym.reg .rdi).eval env) = _
    rw [e1, trunc32_ofNat hpcL]
  have eAtp : (Sym.load 0 1832 8).eval env = c.ph.atp := by
    show env.load 0 (1824 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1824) (n := 8) (v := c.ph.atp.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have eLists : (Sym.load 0 1816 8).eval env = c.ph.lists := by
    show env.load 0 (1808 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1808) (n := 8) (v := c.ph.lists.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have ePtr : (Sym.load 0 1280 8).eval env = s.hs.ptr := by
    show env.load 0 (1272 + 8) 8 = _
    rw [load_slot' (hon.slotWord (o := 1272) (n := 8) (v := s.hs.ptr.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat]; rfl
  have eMk5 : mk5.eval env = BitVec.ofNat 64 (5 * mk) := by
    show BinOp.apply .add .W64 ((Sym.load 6 24 4).eval env)
      (BinOp.apply .mul .W64 ((Sym.load 6 24 4).eval env) (BitVec.ofNat 64 4)) = _
    rw [eMark, hmw]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, show mk + mk * 4 = 5 * mk by omega]
  have hSt := (hon.held.taken.2.1 mk hms).1
  have eNext : (Sym.load 7 32 8).eval env = BitVec.ofNat 64 s.r.streams[mk].next :=
    load_of_wordAt hb7 hSt.next
  have hnL : s.r.streams[mk].next < 2 ^ 64 := by have := lt_of_wordAt hSt.next; simpa using this
  have hm : Match env (handlerS [4, 28, 40] [5, 6, 7] (hdR ++ [(.rax, mk5), (.rcx, .load 0 1280 8)])
      [] [(atA, 5, 0), (lsA, 6, 0), (msA, 7, 0)]) st.data := by
    refine hon.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) fun q hq ↦ ?_
    · rcases List.mem_append.mp hp with hp | hp
      · exact hdR_regs H.toPassCore p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hrax.trans eMk5.symm
        · exact hrcx.trans ePtr.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show BinOp.apply .add .W64 ((Sym.load 0 1832 8).eval env)
          (BinOp.apply .mul .W64 ((Sym.un .trunc .W32 (.reg .rdi)).eval env) (BitVec.ofNat 64 4)) = _
        rw [eAtp, e3, hb5]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
        rw [mul4]
      · show BinOp.apply .add .W64 ((Sym.load 0 1816 8).eval env) (lsI.eval env) = _
        rw [eLists, eLsI, hb6]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
      · show BinOp.apply .add .W64 ((Sym.load 0 1280 8).eval env)
          (BinOp.apply .mul .W64 (mk5.eval env) (BitVec.ofNat 64 8)) = _
        rw [ePtr, eMk5, hb7]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
        rw [← BitVec.ofNat_mul, show 5 * mk * 8 = 40 * mk by omega]
  have cZ := eq64 hnL (show 0 < 2 ^ 64 by decide)
  obtain ⟨m0, w0, c0, r0sp, r0bp, r014⟩ := wC2_S0
  obtain ⟨m1, w1, a1, b1, c1, d1, r1sp, r1bp, r114⟩ := wC2_S1
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  have hget : s.r.streams[mk]? = some s.r.streams[mk] := Array.getElem?_eq_getElem hms
  refine walk_then hpl wC2 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, eNext, lit_eval, cZ, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false', and_true] at hc
  · -- not at its start
    have H' := H.leaf hwf hm' r0sp r0bp r014 w0 (by decide)
    refine k182 st' hpc' ⟨H', by rw [rg hm' c0]; exact hrdx,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) w20,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) w432, hlt, hhd, ?_⟩
    simp [Plan.reached, hl, hst, hmkv, hget, hc]
  · -- the stop reached
    have hreach : c.plan.reached c.stop s.r = true := by
      simp [Plan.reached, hl, hst, hmkv, hget, hc]
    obtain ⟨hw, he⟩ := walk_reached (prog := c.prog) (ks := s.ks) (m := s.mem) hhd hreach
    have H' := H.leaf hwf hm' r1sp r1bp r114 w1 (by decide)
    refine .done _ (.inl ⟨s, true, H'.on, H'.acc, H.rel, H.cnt, H.rows, hw, he, H.pcLt,
      u32_of_cell H.fpLt, H.stepsLt,
      by rw [rg hm' c1]; exact hrdx, .inl ⟨hpc', ?_, ?_, H'.r14, ?_⟩⟩)
    · rw [rg hm' d1]
      show env.load 0 (20 + 8) 4 = _
      exact load_slot' w20
    · rw [rg hm' a1]
      show (env.load 0 (92 + 8) 4).setWidth 32 = _
      rw [load_slot' hon.held.fp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    · rw [rg hm' b1]
      show BitVec.setWidth 8 (BinOp.apply .merge .W8 ((Sym.reg .rbx).eval env) (BitVec.ofNat 64 1)) = _
      rw [setWidth8_merge]
      rfl

/-! ## `Stop::At` -/

/-- **`Stop::At`, the pc** (170): another pc (182), the stop's stream past its bounds check (179),
or `panic_bounds_check`. -/
theorem head_D (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 170)) (A : AtList c a L s st.data) {p q n : Nat}
    (hst : c.stop = .at p q n)
    (k182 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 182) → At182 c a L s st'.data →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st')
    (k179 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 179) → AtList c a L s st'.data →
      s.r.pc = p → q < s.r.streams.size → reg st'.data .rax = BitVec.ofNat 64 n →
      reg st'.data .rdx = (streamReg s q).1 → reg st'.data .rcx = BitVec.ofNat 64 s.r.steps →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st') :
    Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st := by
  have H := A.core
  have hon := H.on
  obtain ⟨l, hl⟩ := A.some
  have hpcL := H.pcLt
  obtain ⟨-, spc, sst, pops, w1356, w1792, w2112, w2104, -, hall⟩ := hon.slots.2.1
  obtain ⟨rfl, rfl, rfl⟩ := hall p q n hst
  set env := c.env st.data [] [] (Host.addrOf (k + 8339)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] hdR []) st.data :=
    hon.handler_match (by simp) (by simp) (hdR_regs H.toPassCore) (by simp) (by simp)
  have e28 : (Sym.load 0 28 4).eval env = BitVec.ofNat 64 s.r.pc := load_slot' A.w20
  have e1364 : (Sym.load 0 1364 4).eval env = BitVec.ofNat 64 spc := load_slot' w1356
  have eLen : (Sym.load 0 720 8).eval env = BitVec.ofNat 64 s.r.streams.size :=
    load_slot' (hon.slotWord (o := 712) (n := 8) (v := s.r.streams.size) (by simp [slotWords]))
  have e1800 : (Sym.load 0 1800 8).eval env = BitVec.ofNat 64 sst := load_slot' w1792
  have e2120 : (Sym.load 0 2120 8).eval env = BitVec.ofNat 64 pops := load_slot' w2112
  have e2112 : (Sym.load 0 2112 8).eval env = (streamReg s sst).1 := by
    rw [show (Sym.load 0 2112 8).eval env = env.load 0 (2104 + 8) 8 from rfl, load_slot' w2104,
      BitVec.ofNat_toNat]; rfl
  have hspc : spc < 2 ^ 32 := by have := lt_of_wordAt w1356; simpa using this
  have hsst : sst < 2 ^ 64 := by have := lt_of_wordAt w1792; simpa using this
  have hszL : s.r.streams.size < 2 ^ 64 := by
    have := lt_of_wordAt (hon.slotWord (o := 712) (n := 8) (v := s.r.streams.size)
      (by simp [slotWords]))
    simpa using this
  have cP := eq32 hpcL hspc
  have cL := ult64 hszL hsst
  have cE := eq64 hszL hsst
  obtain ⟨m0, w0, c0, r0sp, r0bp, r014⟩ := wD_S0
  obtain ⟨m2, w2, a2, d2, c2, r2sp, r2bp, r214⟩ := wD_S2
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  refine walk_then hpl wD hwf ⟨trivial, rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, e28, e1364, eLen, e1800, cP, cL, cE, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false',
      Bool.or_eq_false_iff, and_true] at hc
  · -- another pc
    have H' := H.leaf hwf hm' r0sp r0bp r014 w0 (by decide)
    refine k182 st' hpc' ⟨H', by rw [rg hm' c0]; exact A.rcx,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) A.w20,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) A.w432, A.pcLt, A.head, ?_⟩
    simp [Plan.reached, hl, hst, hc]
  · -- `panic_bounds_check`: dead, the stop names a stream
    exfalso
    have h1 := A.core.streams.2 _ _ _ hst
    omega
  · -- the stop's stream
    have H' := H.leaf hwf hm' r2sp r2bp r214 w2 (by decide)
    exact k179 st' hpc' ⟨H', by rw [rg hm' c2]; exact A.rcx,
      hon.slot_keep hwf hm' w2 rfl (by decide) (by decide) A.w20,
      hon.slot_keep hwf hm' w2 rfl (by decide) (by decide) A.w432, A.pcLt, A.head, A.some⟩
      (by omega) (by omega) (by rw [rg hm' a2]; exact e2120) (by rw [rg hm' d2]; exact e2112)
      (by rw [rg hm' c2]; exact A.rcx)

/-- **`Stop::At`, the stop's stream** (179): at the stop's pops, the stop reached (7390), else 182. -/
theorem head_D2 (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 179)) (A : AtList c a L s st.data) {p q n : Nat}
    (hst : c.stop = .at p q n) (hpe : s.r.pc = p) (hq : q < s.r.streams.size)
    (hrax : reg st.data .rax = BitVec.ofNat 64 n) (hrdx : reg st.data .rdx = (streamReg s q).1)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 s.r.steps)
    (k182 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 182) → At182 c a L s st'.data →
      Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st') :
    Eventually (step1 Host.exe) (HeadGoal k c a L s.r.steps) st := by
  subst hpe
  have H := A.core
  have hon := H.on
  obtain ⟨l, hl⟩ := A.some
  obtain ⟨-, spc, sst, pops, -, -, w2112, -, -, hall⟩ := hon.slots.2.1
  obtain ⟨-, -, rfl⟩ := hall _ q n hst
  have hnL : pops < 2 ^ 64 := by have := lt_of_wordAt w2112; simpa using this
  obtain ⟨hmS, hnwS, hapS⟩ := hon.stream_region hq
  set env := c.env st.data [streamReg s q] [5] 0 with henv
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) (fun j j' e e' hne hro hj hj' ↦ ?_)
    · simp only [List.mem_singleton] at he; subst he; exact ⟨hmS, hnwS⟩
    · simp only [List.mem_singleton] at he; subst he; exact hapS
    · have h1 := (List.getElem?_eq_some_iff.mp hj).1
      have h2 := (List.getElem?_eq_some_iff.mp hj').1
      simp at h1 h2; omega
  have hb5 : env.base 5 = s.hs.ptr + BitVec.ofNat 64 (40 * q) := Env.base_eq rfl
  have hSt := (hon.held.taken.2.1 q hq).1
  have eNext : (Sym.load 5 32 8).eval env = BitVec.ofNat 64 s.r.streams[q].next :=
    load_of_wordAt hb5 hSt.next
  have hxL : s.r.streams[q].next < 2 ^ 64 := by have := lt_of_wordAt hSt.next; simpa using this
  have eRax : (Sym.reg .rax).eval env = BitVec.ofNat 64 pops := hrax
  have hm : Match env (handlerS [40] [5] hdR [] [(.reg .rdx, 5, 0)]) st.data := by
    refine hon.handler_match (by simp) (by simp) (hdR_regs H.toPassCore) (by simp) fun x hx ↦ ?_
    simp only [List.mem_singleton] at hx
    subst hx
    show reg st.data .rdx = _
    rw [hrdx, hb5]
    simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
  have cN := eq64 hxL hnL
  obtain ⟨m0, w0, c0, r0sp, r0bp, r014⟩ := wD2_S0
  have rg : ∀ {S : SState} {m' : MachineData}, Match env S m' → ∀ {r : Reg64} {v : Sym},
      S.reg r = some v → reg m' r = v.eval env := fun hm' _ _ h ↦ hm'.regs _ _ h
  have hget : s.r.streams[q]? = some s.r.streams[q] := Array.getElem?_eq_getElem hq
  refine walk_then hpl wD2 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, eNext, eRax, cN, decide_eq_false_iff_not,
      decide_eq_true_eq, and_true] at hc
  · -- the stop reached
    have hreach : c.plan.reached c.stop s.r = true := by
      simp [Plan.reached, hl, hst, hget, hc]
    obtain ⟨hw, he⟩ := walk_reached (prog := c.prog) (ks := s.ks) (m := s.mem) A.head hreach
    have H' := H.leaf hwf hm' r0sp r0bp r014 w0 (by decide)
    exact .done _ (.inl ⟨s, true, H'.on, H'.acc, H.rel, H.cnt, H.rows, hw, he, H.pcLt,
      u32_of_cell H.fpLt, H.stepsLt,
      by rw [rg hm' c0]; exact hrcx, .inr ⟨hpc', rfl, q, pops, hst⟩⟩)
  · -- not the stop's pops
    have H' := H.leaf hwf hm' r0sp r0bp r014 w0 (by decide)
    refine k182 st' hpc' ⟨H', by rw [rg hm' c0]; exact hrcx,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) A.w20,
      hon.slot_keep hwf hm' w0 rfl (by decide) (by decide) A.w432, A.pcLt, A.head, ?_⟩
    simp [Plan.reached, hl, hst, hget, hc]

end

end ProverX64V3Clmul.Execute.WalkMem
