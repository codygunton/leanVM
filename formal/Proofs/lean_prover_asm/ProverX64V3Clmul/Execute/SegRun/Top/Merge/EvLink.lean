module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvUnw
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvPutCell

/-!
# The merge's events in `segments::run` (x86-64): a link's read (`3070`)

`readL_step`: `Link a b` at its read. By the two cells against the next segment's first frame:

- both in it: the failure (`4339`);
- one in it: the first cell's page's slot (`3209`), or, past `used`, the failure;
- none in it: the first cell's slot (`3246`); past `used`, the second one's (`3311`); both past it, `Mem::link`'s block
  (`3058`).

`bFlag`, `cond_flag`: the second cell's test, a flag of two merged bytes. `EvLk`: the registers a link's cuts share.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event inRange replay)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (EventAt pageCells)

@[expose] public section

/-- `b < hi`, in a byte merged into RCX. -/
def bHi : Sym := .bin .merge .W8 (.reg .rcx) (.ite (.cmp .ult .W32 (.load 14 8 4) (.load 0 44 4)) (.lit 1) (.lit 0))

/-- `lo ≤ b`, in a byte merged into the tag. -/
def bLo : Sym := .bin .merge .W8 (.load 14 0 4)
  (.ite (.or (.cmp .ult .W32 (.load 0 168 4) (.load 14 8 4)) (.cmp .eq .W32 (.load 0 168 4) (.load 14 8 4))) (.lit 1)
    (.lit 0))

/-- **`b` lies in the next segment's first frame**: both flags. -/
def bFlag : Sym := .bin .merge .W8 bHi (.bin .and .W8 bHi bLo)

/-- **The registers of a link's cuts**: `used` in RAX, the cells in RBX and R12, the pages' count in RSI. -/
structure EvLk (m : Mem GPow) (a b : Nat) (d : MachineData) : Prop where
  rax : reg d .rax = BitVec.ofNat 64 m.used
  rbx : reg d .rbx = BitVec.ofNat 64 a
  r12 : reg d .r12 = BitVec.ofNat 64 b
  rsi : reg d .rsi = BitVec.ofNat 64 m.pages

end

public section

/-- The low byte of a merged byte. -/
theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := setWidth_replaceLow x _

/-- The low byte of a conjunction of bytes. -/
theorem low8_and (x y : BitVec 64) : low .W8 (BinOp.apply .and .W8 x y) = low .W8 x &&& low .W8 y :=
  BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide)

section
variable [Host] {E0 : Env}

/-- **The second cell's test** (`test %cl, %cl`). -/
theorem cond_flag {lo hi b : Nat} {r : Bool} (h160 : (Sym.load 0 168 4).eval E0 = BitVec.ofNat 64 lo)
    (h36 : (Sym.load 0 44 4).eval E0 = BitVec.ofNat 64 hi) (h8 : (Sym.load 14 8 4).eval E0 = BitVec.ofNat 64 b)
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 bFlag bFlag) (.lit 0)).eval E0 = r) : inRange (lo, hi) b = !r := by
  subst h
  have c1 : (SBool.cmp .ult .W32 (.load 14 8 4) (.load 0 44 4)).eval E0 = decide (b < hi) :=
    Bool.eq_iff_iff.mpr ((cond_hi h36 h8 hhi hb rfl).symm.trans decide_eq_true_iff.symm)
  have c2 : (SBool.or (.cmp .ult .W32 (.load 0 168 4) (.load 14 8 4))
      (.cmp .eq .W32 (.load 0 168 4) (.load 14 8 4))).eval E0 = decide (lo ≤ b) := by
    have h1 := cond_lo h160 h8 hlo hb rfl
    have e : (SBool.and (.not (.cmp .ult .W32 (.load 0 168 4) (.load 14 8 4)))
        (.not (.cmp .eq .W32 (.load 0 168 4) (.load 14 8 4)))).eval E0 =
        !(SBool.or (.cmp .ult .W32 (.load 0 168 4) (.load 14 8 4))
          (.cmp .eq .W32 (.load 0 168 4) (.load 14 8 4))).eval E0 := (Bool.not_or _ _).symm
    rw [e, Bool.not_eq_true'] at h1
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_iff, ← Nat.not_lt, h1, Bool.not_eq_false]
  have ite1 : ∀ (p : SBool) (q : Bool), p.eval E0 = q →
      low .W8 ((Sym.ite p (.lit 1) (.lit 0)).eval E0) = if q then 1#8 else 0#8 := fun p q hp ↦ by
    subst hp
    simp only [Sym.eval]
    cases p.eval E0 <;> decide +kernel
  have eH : low .W8 (bHi.eval E0) = if decide (b < hi) then 1#8 else 0#8 := (low8_merge _ _).trans (ite1 _ _ c1)
  have eL : low .W8 (bLo.eval E0) = if decide (lo ≤ b) then 1#8 else 0#8 := (low8_merge _ _).trans (ite1 _ _ c2)
  have eF : low .W8 (bFlag.eval E0) = low .W8 (bHi.eval E0) &&& low .W8 (bLo.eval E0) :=
    (low8_merge _ _).trans (low8_and _ _)
  have eT : (SBool.cmp .eq .W8 (.bin .and .W8 bFlag bFlag) (.lit 0)).eval E0 =
      (low .W8 (bFlag.eval E0) &&& low .W8 (bFlag.eval E0) == low .W8 (BitVec.ofNat 64 0)) :=
    congrArg (· == low .W8 (BitVec.ofNat 64 0)) (low8_and _ _)
  rw [eT, eF, eH, eL]
  have hin : inRange (lo, hi) b = (decide (lo ≤ b) && decide (b < hi)) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [inRange_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  rw [hin]
  cases decide (lo ≤ b) <;> cases decide (b < hi) <;> decide +kernel

end

variable [Host] {F : EvFix} {l : List Event} {m : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {a b : Nat}

/-- **`Link a b`** at its read (module docstring): to `Mem::link`'s block (`kL`), the second cell's page's slot
(`kB`), the first one's (`kA`), the first one's when one cell lies in the held frame (`kH`), or the failure (`kF`). -/
theorem readL_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (h : EvS F cEv (.link a b :: l) m g st)
    (hv : EventAt st.data.dmem (g 46) (.link a b)) (hr : EvReg F.c (l.length + 1) (g 46) st.data)
    (h13 : reg st.data .r13 = g 46 + 8#64) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evB 3058 3064) (.link a b :: l) m g' st' → m.used ≤ a →
      m.used ≤ b → a < 2 ^ 32 → b < 2 ^ 32 → EvSkip F a false → EvSkip F b false →
      reg st'.data .rbx = BitVec.ofNat 64 a → reg st'.data .r12 = BitVec.ofNat 64 b → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st')
    (kB : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3311 .rcx) (.link a b :: l) m g' st' → m.used ≤ a →
      b < m.used → a < 2 ^ 32 → b < 2 ^ 32 → EvSkip F a false → EvSkip F b false → PgAt b g' →
      reg st'.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b) → EvLk m a b st'.data →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kA : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3246 .rcx) (.link a b :: l) m g' st' → a < m.used →
      a < 2 ^ 32 → b < 2 ^ 32 → EvSkip F a false → EvSkip F b false → PgAt a g' →
      reg st'.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a) → EvLk m a b st'.data →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kH : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3209 .r8) (.link a b :: l) m g' st' → a < m.used →
      a < 2 ^ 32 → b < 2 ^ 32 → a ≠ b → (EvAll F fun sk ↦ sk a ≠ sk b) → PgAt a g' →
      reg st'.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a) → reg st'.data .r8 = g' 65 →
      EvLk m a b st'.data → EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrs : cEv.rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  obtain ⟨lo, hi, hlo, hhi, w160, w36, hsk⟩ := h.skips
  obtain ⟨e160, e36, hld⟩ := h.read w160 w36
  obtain ⟨v0, v4, v8⟩ := id hv
  have e0 := hld (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact v0)
  have e4 := hld (o := 4) v4
  have e8 := hld (o := 8) v8
  have ha : a < 2 ^ 32 := (word4_lt v4).trans_eq (by norm_num)
  have hb : b < 2 ^ 32 := (word4_lt v8).trans_eq (by norm_num)
  obtain ⟨g64, g66, hu, hpg, hcell⟩ := h.cell hL hrs evT_memW
  have t0 := cond_tag0 e0 (.inr (.inl rfl))
  have t1 := cond_tag1 e0 (.inr (.inl rfl))
  -- the leaves of the other tags
  have d0 : ∀ {cs : List (SBool × Bool)} {S : SState} {sp : Stop},
      (SBool.cmp .eq .W32 (.bin .and .W32 (.load 14 0 4) (.load 14 0 4)) (.lit 0), true) ∈ cs →
      ∀ st', (Leaf.mk cs S sp).Holds (cEv.envAt F.c.k g st.data) F.c.k st' → Eventually (step1 Host.exe) R st' :=
    fun hin st' ⟨_, hc, _⟩ ↦ absurd ((mem_of_allOf hc hin).symm.trans t0) (by decide)
  have d1 : ∀ {cs : List (SBool × Bool)} {S : SState} {sp : Stop},
      (SBool.not (.cmp .eq .W32 (.load 14 0 4) (.lit 1)), true) ∈ cs →
      ∀ st', (Leaf.mk cs S sp).Holds (cEv.envAt F.c.k g st.data) F.c.k st' → Eventually (step1 Host.exe) R st' :=
    fun hin st' ⟨_, hc, _⟩ ↦ absurd ((mem_of_allOf hc hin).symm.trans t1) (by decide)
  have cur : ∀ {S : SState} {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) S st'.data →
      writesWithin S scrLim = true → S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) →
      EvCur F l.length st'.data := fun hm hw r13 r14 ↦ by
    unfold EvCur
    rw [show reg _ .r13 = reg st.data .r13 from hm.regs .r13 _ r13]
    exact h.leaf_reg hL hrs hm hw r14 (hr.cur h13)
  have ed : ∀ {k : Sym} {x : Nat}, k.eval (cEv.envAt F.c.k g st.data) = BitVec.ofNat 64 x → x < 2 ^ 32 →
      (Sym.bin .shr .W32 k (.lit 16)).eval (cEv.envAt F.c.k g st.data) = BitVec.ofNat 64 (x / pageCells) :=
    fun {k x} hk hx ↦ by
    show BinOp.apply .shr .W32 (k.eval _) (BitVec.ofNat 64 16) = _
    rw [hk, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.shr16 hx]
  have ez : ∀ {k : Sym} {x : Nat}, k.eval (cEv.envAt F.c.k g st.data) = BitVec.ofNat 64 x →
      (Sym.un (.zext .W16) .W32 k).eval (cEv.envAt F.c.k g st.data) =
        UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 x) := fun {k x} hk ↦ by
    show UnOp.apply (.zext .W16) .W32 (k.eval _) = _
    rw [hk]
  -- the targets
  have toL : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S8 st'.data →
      st'.pc = Host.addrOf (F.c.k + 3058) → m.used ≤ a → m.used ≤ b → EvSkip F a false → EvSkip F b false →
      Eventually (step1 Host.exe) R st' := fun hm hpc h1 h2 h3 h4 ↦ by
    obtain ⟨-, rbx, -, -, r12, r13, r14, -, hw⟩ := wEv_f8
    exact kL _ _ (h.toBlock hL hrs hm hw hpc wEv_8_3058.1 wEv_8_3058.2) h1 h2 ha hb h3 h4
      ((hm.regs .rbx _ rbx).trans e4) ((hm.regs .r12 _ r12).trans e8) (cur hm hw r13 r14)
  have toB : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S10 st'.data →
      st'.pc = Host.addrOf (F.c.k + 3311) → m.used ≤ a → b < m.used → EvSkip F a false → EvSkip F b false →
      Eventually (step1 Host.exe) R st' := fun hm hpc h1 h2 h3 h4 ↦ by
    obtain ⟨rax, rbx, rcx, rdx, rsi, rdi, -, r12, r13, r14, -, hw⟩ := wEv_f10
    obtain ⟨q1, q2⟩ := h.toPage hL hrs evT_memW hm hw hpc (gs := wEv_σ10_3311) (by decide) wEv_10_3311.1 wEv_10_3311.2
      rfl rfl h2 (slot_eval rfl e8 hb) (hm.regs .rcx _ rcx) ((hm.regs .rdi _ rdi).trans (ed e8 hb))
    exact kB _ _ q1 h1 h2 ha hb h3 h4 q2 ((hm.regs .rdx _ rdx).trans (ez e8))
      ⟨(hm.regs .rax _ rax).trans g64, (hm.regs .rbx _ rbx).trans e4, (hm.regs .r12 _ r12).trans e8,
        (hm.regs .rsi _ rsi).trans g66⟩ (cur hm hw r13 r14)
  have toA : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S12 st'.data →
      st'.pc = Host.addrOf (F.c.k + 3246) → a < m.used → EvSkip F a false → EvSkip F b false →
      Eventually (step1 Host.exe) R st' := fun hm hpc h1 h3 h4 ↦ by
    obtain ⟨rax, rbx, rcx, rdx, rsi, rdi, -, r12, r13, r14, -, hw⟩ := wEv_f12
    obtain ⟨q1, q2⟩ := h.toPage hL hrs evT_memW hm hw hpc (gs := wEv_σ12_3246) (by decide) wEv_12_3246.1 wEv_12_3246.2
      rfl rfl h1 (slot_eval rfl e4 ha) (hm.regs .rcx _ rcx) ((hm.regs .rdi _ rdi).trans (ed e4 ha))
    exact kA _ _ q1 h1 ha hb h3 h4 q2 ((hm.regs .rdx _ rdx).trans (ez e4))
      ⟨(hm.regs .rax _ rax).trans g64, (hm.regs .rbx _ rbx).trans e4, (hm.regs .r12 _ r12).trans e8,
        (hm.regs .rsi _ rsi).trans g66⟩ (cur hm hw r13 r14)
  have toH : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S14 st'.data →
      st'.pc = Host.addrOf (F.c.k + 3209) → a < m.used → a ≠ b → (EvAll F fun sk ↦ sk a ≠ sk b) →
      Eventually (step1 Host.exe) R st' := fun hm hpc h1 h3 h4 ↦ by
    obtain ⟨rax, rbx, -, rdx, rsi, rdi, -, r8, r12, r13, r14, -, hw⟩ := wEv_f14
    obtain ⟨q1, q2⟩ := h.toPage hL hrs evT_memW hm hw hpc (gs := wEv_σ14_3209) (by decide) wEv_14_3209.1 wEv_14_3209.2
      rfl rfl h1 (slot_eval rfl e4 ha) (hm.regs .r8 _ r8) ((hm.regs .rdi _ rdi).trans (ed e4 ha))
    exact kH _ _ q1 h1 ha hb h3 h4 q2 ((hm.regs .rdx _ rdx).trans (ez e4)) (hm.regs .r8 _ r8)
      ⟨(hm.regs .rax _ rax).trans g64, (hm.regs .rbx _ rbx).trans e4, (hm.regs .r12 _ r12).trans e8,
        (hm.regs .rsi _ rsi).trans g66⟩ (cur hm hw r13 r14)
  have toF : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S13 st'.data →
      st'.pc = Host.addrOf (F.c.k + 4339) → m.used ≤ a → (EvAll F fun sk ↦ sk a ≠ sk b) →
      Eventually (step1 Host.exe) R st' := fun hm hpc h1 h4 ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, hw⟩ := wEv_f13
    refine kF _ _ (h.toFail hL (fun s' gs w gj a1 a2 ↦ ?_) hrs hm hw hpc wEv_13_4339.1 wEv_13_4339.2)
    refine (replay_held (h4 s' gs w gj a1 a2)).trans (ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ ?_))
    exact absurd h'.1.1 (Nat.not_lt.mpr h1)
  -- the tests
  have cL : ∀ {r : Bool}, _ → (a < lo ↔ r = true) := fun {r} hc ↦
    cond_lo (E := cEv.envAt F.c.k g st.data) (b := r) e160 e4 hlo ha hc
  have cH : ∀ {r : Bool}, (SBool.not (.cmp .ult .W32 (.load 14 4 4) (.load 0 44 4))).eval
      (cEv.envAt F.c.k g st.data) = r → (a < hi ↔ r = false) := fun {r} hc ↦ by
    rw [cond_hi (E := cEv.envAt F.c.k g st.data) (b := !r) e36 e4 hhi ha (by
      rw [← hc]
      exact (Bool.not_not _).symm), Bool.not_eq_true']
  have cF : ∀ {r : Bool}, _ → inRange (lo, hi) b = !r := fun {r} hc ↦
    cond_flag (E0 := cEv.envAt F.c.k g st.data) (r := r) e160 e36 e8 hlo hhi hb hc
  have cU : ∀ {r : Bool}, _ → (m.used ≤ a ↔ r = true) := fun {r} hc ↦
    cond_used (E := cEv.envAt F.c.k g st.data) (b := r) (a := .var 64) g64 e4 hu (Nat.lt_trans ha (by norm_num)) hc
  have cV : ∀ {r : Bool}, _ → (m.used ≤ b ↔ r = true) := fun {r} hc ↦
    cond_used (E := cEv.envAt F.c.k g st.data) (b := r) (a := .var 64) g64 e8 hu (Nat.lt_trans hb (by norm_num)) hc
  have cP : ∀ {r : Bool}, _ → (a / pageCells < m.pages ↔ r = false) := fun {r} hc ↦
    cond_page (E := cEv.envAt F.c.k g st.data) (b := r) (a := .var 66) g66 e4 hpg ha hc
  have cQ : ∀ {r : Bool}, _ → (b / pageCells < m.pages ↔ r = false) := fun {r} hc ↦
    cond_page (E := cEv.envAt F.c.k g st.data) (b := r) (a := .var 66) g66 e8 hpg hb hc
  have panic : ∀ {x} {G : Prop}, ¬ x / pageCells < m.pages → ¬ m.used ≤ x → G := fun h1 h2 ↦
    absurd (hcell _ (Nat.not_le.mp h2)).1 h1
  -- where the two cells lie
  have sOut : ∀ {x : Nat}, inRange (lo, hi) x = false → EvSkip F x false := fun {x} hx ↦ by
    have hs := hsk x
    rwa [hx] at hs
  have aOut : a < lo ∨ ¬ a < hi → inRange (lo, hi) a = false := inRange_false
  have ne : inRange (lo, hi) a ≠ inRange (lo, hi) b → a ≠ b ∧ EvAll F fun sk ↦ sk a ≠ sk b := fun hne ↦
    ⟨fun e ↦ hne (by rw [e]), fun s' gs w gj a1 a2 e ↦
      hne ((hsk a s' gs w gj a1 a2).symm.trans (e.trans (hsk b s' gs w gj a1 a2)))⟩
  have nf : ∀ {p : Prop}, (p ↔ false = true) → ¬ p := fun h' hp' ↦ absurd (h'.mp hp') (by decide)
  have nt : ∀ {p : Prop}, (p ↔ true = false) → ¬ p := fun h' hp' ↦ absurd (h'.mp hp') (by decide)
  refine At2.walkB hp h.at2 wEv (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩)
    ⟨d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds),
      d0 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds),
      d1 (by in_conds), d1 (by in_conds), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  -- `a` below the frame
  · exact toL hm hpc ((cU hc.2.1).mpr rfl) ((cV hc.1).mpr rfl) (sOut (aOut (.inl ((cL hc.2.2.2.1).mpr rfl))))
      (sOut (cF hc.2.2.1))
  · exact panic (nt (cQ hc.1)) (nf (cV hc.2.1))
  · exact toB hm hpc ((cU hc.2.2.1).mpr rfl) (Nat.not_le.mp (nf (cV hc.2.1)))
      (sOut (aOut (.inl ((cL hc.2.2.2.2.1).mpr rfl)))) (sOut (cF hc.2.2.2.1))
  · exact panic (nt (cP hc.1)) (nf (cU hc.2.1))
  · exact toA hm hpc (Nat.not_le.mp (nf (cU hc.2.1))) (sOut (aOut (.inl ((cL hc.2.2.2.1).mpr rfl))))
      (sOut (cF hc.2.2.1))
  · exact toF hm hpc ((cU hc.1).mpr rfl) (ne (by
      rw [aOut (.inl ((cL hc.2.2.1).mpr rfl)), cF hc.2.1]
      decide)).2
  · exact panic (nt (cP hc.1)) (nf (cU hc.2.1))
  · obtain ⟨q1, q2⟩ := ne (by
      rw [aOut (.inl ((cL hc.2.2.2.1).mpr rfl)), cF hc.2.2.1]
      decide)
    exact toH hm hpc (Nat.not_le.mp (nf (cU hc.2.1))) q1 q2
  -- `a` past the frame
  · exact toL hm hpc ((cU hc.2.1).mpr rfl) ((cV hc.1).mpr rfl) (sOut (aOut (.inr (nt (cH hc.2.2.2.1)))))
      (sOut (cF hc.2.2.1))
  · exact panic (nt (cQ hc.1)) (nf (cV hc.2.1))
  · exact toB hm hpc ((cU hc.2.2.1).mpr rfl) (Nat.not_le.mp (nf (cV hc.2.1)))
      (sOut (aOut (.inr (nt (cH hc.2.2.2.2.1))))) (sOut (cF hc.2.2.2.1))
  · exact panic (nt (cP hc.1)) (nf (cU hc.2.1))
  · exact toA hm hpc (Nat.not_le.mp (nf (cU hc.2.1))) (sOut (aOut (.inr (nt (cH hc.2.2.2.1)))))
      (sOut (cF hc.2.2.1))
  · exact toF hm hpc ((cU hc.1).mpr rfl) (ne (by
      rw [aOut (.inr (nt (cH hc.2.2.1))), cF hc.2.1]
      decide)).2
  · exact panic (nt (cP hc.1)) (nf (cU hc.2.1))
  · obtain ⟨q1, q2⟩ := ne (by
      rw [aOut (.inr (nt (cH hc.2.2.2.1))), cF hc.2.2.1]
      decide)
    exact toH hm hpc (Nat.not_le.mp (nf (cU hc.2.1))) q1 q2
  -- `a` in the frame
  · obtain ⟨-, -, -, -, -, -, -, -, hw⟩ := wEv_f15
    have hA : inRange (lo, hi) a = true :=
      inRange_iff.mpr ⟨Nat.not_lt.mp (nf (cL hc.2.2.1)), (cH hc.2.1).mpr rfl⟩
    have hB : inRange (lo, hi) b = true := cF (r := false) ((Bool.not_eq_true' _).mp hc.1)
    refine kF _ _ (h.toFail hL (fun s' gs w gj a1 a2 ↦ ?_) hrs hm hw hpc wEv_15_4339.1 wEv_15_4339.2)
    exact replay_both ((hsk a s' gs w gj a1 a2).trans hA) ((hsk b s' gs w gj a1 a2).trans hB)
  · have hA : inRange (lo, hi) a = true :=
      inRange_iff.mpr ⟨Nat.not_lt.mp (nf (cL hc.2.2.2.1)), (cH hc.2.2.1).mpr rfl⟩
    have hB : inRange (lo, hi) b = false := cF (r := true) ((Bool.not_eq_false' _).mp hc.2.1)
    exact toF hm hpc ((cU hc.1).mpr rfl) (ne (by
      rw [hA, hB]
      decide)).2
  · exact panic (nt (cP hc.1)) (nf (cU hc.2.1))
  · have hA : inRange (lo, hi) a = true :=
      inRange_iff.mpr ⟨Nat.not_lt.mp (nf (cL hc.2.2.2.2.1)), (cH hc.2.2.2.1).mpr rfl⟩
    have hB : inRange (lo, hi) b = false := cF (r := true) ((Bool.not_eq_false' _).mp hc.2.2.1)
    obtain ⟨q1, q2⟩ := ne (by
      rw [hA, hB]
      decide)
    exact toH hm hpc (Nat.not_le.mp (nf (cU hc.2.1))) q1 q2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
