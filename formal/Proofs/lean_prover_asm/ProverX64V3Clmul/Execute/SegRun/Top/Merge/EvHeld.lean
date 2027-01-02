module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvLink
public import ProverX64V3Clmul.Execute.WalkMem.CellStore

/-!
# The merge's events in `segments::run` (x86-64): a link into the held frame

`heldL_step`: a link with one cell in the next segment's first frame, from the first cell's page's slot (`3209`). Both
cells written with one word, the next event; else the failure. `EvS.page2`: the second cell's page (`3220`) with the
first cell still at `RCX + RDX`, to the comparison (`3222`, two windows). `cond_two`: the comparison of two lanes at
once.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event replay)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (off32)

public section

section
variable [Host] {E0 : Env}

omit [Host] in
/-- `vpxor`, `vptest`: a 64-bit part of the difference is zero when the parts are equal. -/
theorem xor_zero (x y : BitVec 64) : CmpOp.apply .eq .W64
    (BinOp.apply .and .W64 (BinOp.apply .xor .W64 x y) (BinOp.apply .xor .W64 x y)) (BitVec.ofNat 64 0) =
      decide (x = y) := by
  have e : ∀ z : BitVec 64, low .W64 z = z := low_W64
  have e' : ∀ z : BitVec 64, ext .W64 z = z := fun z ↦ BitVec.setWidth_eq z
  rw [eq64_apply]
  show decide (ext .W64 (low .W64 (ext .W64 (low .W64 x ^^^ low .W64 y)) &&&
    low .W64 (ext .W64 (low .W64 x ^^^ low .W64 y))) = BitVec.ofNat 64 0) = _
  rw [e x, e y, e' (x ^^^ y), e (x ^^^ y), BitVec.and_self]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : x ^^^ y = 0#64 := h
    exact BitVec.xor_eq_zero_iff.mp h'
  · rw [h, BitVec.xor_self]
    rfl

/-- **Two lanes compared at once.** -/
theorem cond_two {a1 a2 k1 k2 : Sym} {x1 x2 y1 y2 : UInt64} {r : Bool} (h1 : a1.eval E0 = BitVec.ofNat 64 x1.toNat)
    (h2 : a2.eval E0 = BitVec.ofNat 64 x2.toNat) (h3 : k1.eval E0 = BitVec.ofNat 64 y1.toNat)
    (h4 : k2.eval E0 = BitVec.ofNat 64 y2.toNat)
    (h : (SBool.and (.cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 k1 a1) (.bin .xor .W64 k1 a1)) (.lit 0))
      (.and (.cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 k2 a2) (.bin .xor .W64 k2 a2)) (.lit 0))
        (.lit true))).eval E0 = r) : x1 = y1 ∧ x2 = y2 ↔ r = true := by
  subst h
  have lane : ∀ {x y : UInt64}, x = y ↔ BitVec.ofNat 64 y.toNat = BitVec.ofNat 64 x.toNat := fun {x y} ↦
    ⟨fun h ↦ by rw [h], fun h ↦ (UInt64.toNat_inj.mp (ofNat64_inj y.toNat_lt x.toNat_lt h)).symm⟩
  show _ ↔ (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .xor .W64 (k1.eval E0) (a1.eval E0))
      (BinOp.apply .xor .W64 (k1.eval E0) (a1.eval E0))) (BitVec.ofNat 64 0) &&
    (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .xor .W64 (k2.eval E0) (a2.eval E0))
      (BinOp.apply .xor .W64 (k2.eval E0) (a2.eval E0))) (BitVec.ofNat 64 0) && true)) = true
  rw [h1, h2, h3, h4, xor_zero, xor_zero, Bool.and_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    ← lane, ← lane]

/-- `mov %r12d, …`: a 32-bit register's value. -/
theorem trunc_u32 {x : Sym} {k : Nat} (hx : x.eval E0 = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    (Sym.un .trunc .W32 x).eval E0 = BitVec.ofNat 64 k := by
  show UnOp.apply .trunc .W32 (x.eval E0) = _
  rw [hx]
  refine BitVec.eq_of_toNat_eq ?_
  show (((BitVec.ofNat 64 k).setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end

variable [Host] {F : EvFix} {l : List Event} {m : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {a b : Nat}

/-- **The covered cells' places**: each cell's address from its page's slot, and two cells apart. -/
theorem EvM.places [ObPin] {A : Cut2} {xb : List Region} {mo : Mem GPow} {rest : List (Nat × Nat)} (hL : Layout F.c)
    (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest) (hmw : ∀ w ∈ memW, w ∈ A.words) :
    ∃ ad : Nat → BitVec 64, (∀ k < mo.used, WinW F.c st.data.dmem (g 45) (ad k) 32 ∧
      CellAt st.data.dmem (ad k) (mo.cells k) ∧ ∀ g' : Nat → BitVec 64, g' 65 = g 65 → ClAt k g' st.data.dmem →
        g' 46 = ad k) ∧
      ∀ k k', k < mo.used → k' < mo.used → k ≠ k' → Apart (ad k) 32 (ad k') 32 := by
  obtain ⟨bl, σ, tb, hE⟩ := h.ev
  obtain ⟨hm, rs, hbl, hM⟩ := hE.heldMem
  obtain ⟨-, g65, -⟩ := mem_words h.base h.at2 hrs hmw hM
  have hle : ∀ {k}, k < mo.used → k < pageCells * (gless mo).pages := fun hk ↦
    Nat.lt_of_lt_of_le hk hM.full.mem.usedLe
  refine ⟨cellAddr hm.pg, fun k hk ↦ ?_, fun k k' hk hk' hne ↦
    cells_apart (pages_disjoint hM.disj) (hle hk) (hle hk') hne⟩
  obtain ⟨-, -, hpt, hW, hC⟩ := hE.cell hL hbl hM h.out hk
  refine ⟨hW, hC, fun g' e65 ⟨pa, hpa, e⟩ ↦ ?_⟩
  rw [e65, g65] at hpa
  obtain rfl : pa = hm.pg (k / pageCells) := BitVec.eq_of_toNat_eq (hpa.2.symm.trans hpt.2)
  exact e

/-- **The second cell's page** (`3220`), the first cell at `RCX + RDX`: to the comparison's cut, both cells in its
windows. -/
theorem EvS.page2 [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (h : EvS F (evPg 3220 .r8) l m g st) (ha : a < m.used)
    (hb : b < m.used) (hne : a ≠ b) (hg : PgAt b g)
    (hsi : reg st.data .rsi = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b)) {ga : Nat → BitVec 64}
    (e65 : ga 65 = g 65) (hca : ClAt a ga st.data.dmem) (h46 : ga 46 = reg st.data .rcx + reg st.data .rdx)
    {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F cCl2 l m g' st' →
      CellAt st'.data.dmem (g' 46) (m.cells a) → CellAt st'.data.dmem (g' 47) (m.cells b) →
      Match ((evPg 3220 .r8).envAt F.c.k g st.data) wPg3220.S0 st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrs : (evPg 3220 .r8).rs = Serial.baseRs ++ outR :: [(46, 8)] := rfl
  obtain ⟨-, pa, hpa, -⟩ := (h.cell hL hrs evT_memW).2.2.2.2 b hb
  obtain ⟨ad, hpl, hap⟩ := h.places hL hrs evT_memW
  obtain ⟨hWa, hCa, eA⟩ := hpl a ha
  obtain ⟨hWb, hCb, eB⟩ := hpl b hb
  have ea := eA ga e65 hca
  have hb14 : ((evPg 3220 .r8).envAt F.c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 8) (show ((evPg 3220 .r8).regions g)[14]? = _ by rw [regions_of h.base hrs]; rfl)
  have hld : (Sym.load 14 0 8).eval ((evPg 3220 .r8).envAt F.c.k g st.data) = pa := by
    refine (SegWalk.Arith.Back.Get.load_of (v := pa.toNat) hb14 ?_).trans (Trace.ofNat_toNat' pa)
    rw [hg, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hpa
  have hsh : (Sym.bin .shl .W32 (.reg .rsi) (.lit 5)).eval ((evPg 3220 .r8).envAt F.c.k g st.data) =
      BitVec.ofNat 64 (cellBytes * (b % pageCells)) := by
    show BinOp.apply .shl .W32 (reg st.data .rsi) (BitVec.ofNat 64 5) = _
    rw [hsi, off32]
  -- the second cell's address
  have eb : pa + BitVec.ofNat 64 (cellBytes * (b % pageCells)) = ad b :=
    eB (fun n ↦ if n = 65 then g 65 else pa + BitVec.ofNat 64 (cellBytes * (b % pageCells))) rfl ⟨pa, hpa, rfl⟩
  obtain ⟨rax, rsi, -, -, -, -, -, hmem, hwr⟩ := wPg3220_f0
  obtain ⟨rcx, rdx⟩ := wPg3220_k
  refine At2.walkB hp h.at2 wPg3220 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨⟨bl, σ, tb, hE⟩, -, -, h176⟩ := h.leaf hL hrs hm hwr
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro h.at2.wf hmem
  have rAx : reg st'.data .rax = pa := (hm.regs .rax _ rax).trans hld
  have rSi : reg st'.data .rsi = BitVec.ofNat 64 (cellBytes * (b % pageCells)) := (hm.regs .rsi _ rsi).trans hsh
  have rCx : reg st'.data .rcx = reg st.data .rcx := hm.regs .rcx _ rcx
  have rDx : reg st'.data .rdx = reg st.data .rdx := hm.regs .rdx _ rdx
  have g46 : gOf wPg3220_σ0_3222 ((evPg 3220 .r8).envAt F.c.k g st.data) 46 = ad a := by
    refine Eq.trans ?_ (h46.symm.trans ea)
    exact Trace.add_apply _ _
  have g47 : gOf wPg3220_σ0_3222 ((evPg 3220 .r8).envAt F.c.k g st.data) 47 = ad b := by
    refine Eq.trans ?_ eb
    show BinOp.apply .add .W64 ((Sym.load 14 0 8).eval _) ((Sym.bin .shl .W32 (.reg .rsi) (.lit 5)).eval _) = _
    rw [hld, hsh, Trace.add_apply]
  have hσ : ∀ q ∈ wPg3220_σ0_3222, 45 ≤ q.1 := by decide
  have hg' : BaseG F.c F.it (gOf wPg3220_σ0_3222 ((evPg 3220 .r8).envAt F.c.k g st.data)) :=
    h.base.of_gOf hσ fun _ ↦ rfl
  have hRr : cCl2.regions (gOf wPg3220_σ0_3222 ((evPg 3220 .r8).envAt F.c.k g st.data)) = _ :=
    regions_of hg' (C := cCl2) (rest := [outR, (46, 32), (47, 32)]) rfl
  have b14 : (cCl2.envAt F.c.k (gOf wPg3220_σ0_3222 ((evPg 3220 .r8).envAt F.c.k g st.data)) st'.data).base 14 = ad a :=
    (Env.base_eq (n := 32) (show (cCl2.regions _)[14]? = _ by rw [hRr]; rfl)).trans g46
  have b15 : (cCl2.envAt F.c.k (gOf wPg3220_σ0_3222 ((evPg 3220 .r8).envAt F.c.k g st.data)) st'.data).base 15 = ad b :=
    (Env.base_eq (n := 32) (show (cCl2.regions _)[15]? = _ by rw [hRr]; rfl)).trans g47
  have hA' : At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH cCl2 (fun _ _ ↦ True)
      (gOf wPg3220_σ0_3222 ((evPg 3220 .r8).envAt F.c.k g st.data)) st' F.c.rel := by
    refine win_next_of (B := cCl2) hL h.base h.at2 hm (rest := [(46, 32), (47, 32)])
      (al := [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 14, 0), (.bin .add .W64 (.reg .rdx) (.reg .rcx), 14, 0),
        (.bin .add .W64 (.reg .rax) (.reg .rsi), 15, 0), (.bin .add .W64 (.reg .rsi) (.reg .rax), 15, 0)])
      (bd := evAligned) rfl rfl rfl hpc hσ wPg3220_0_3222.1
      (fun x hx ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) wPg3220_0_3222.2
        (fun _ h ↦ h) x (.inl hx)).elim .inl fun h ↦ False.elim h)
      h176 (fresh_rw hg' (rest := [(46, 32), (47, 32)]) rfl (fun k hk ↦ ?_) (fun q hq ↦ ?_)
        fun x x' q q' hne' h1 h2 ↦ ?_) (fun q hq ↦ ?_) (evAligned_ok hL hg' (by
          show (cCl2.regions _)[0]? = _
          rw [hRr]
          rfl)) trivial
    · have hk2 : k = 0 ∨ k = 1 := by
        have : k < 2 := hk
        omega
      rcases hk2 with rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show WinW F.c st'.data.dmem _ (gOf _ _ 46) 32
        rw [g46, hd]
        exact hWa
      · show WinW F.c st'.data.dmem _ (gOf _ _ 47) 32
        rw [g47, hd]
        exact hWb
    · have hAp := hap a b ha hb hne
      have a1 := (List.getElem?_eq_some_iff.mp h1).1
      have a2 := (List.getElem?_eq_some_iff.mp h2).1
      simp only [List.length_cons, List.length_nil] at a1 a2
      have hx : (x = 0 ∧ x' = 1) ∨ (x = 1 ∧ x' = 0) := by omega
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := (Option.some.inj h1).symm
        obtain rfl := (Option.some.inj h2).symm
        show Apart (gOf _ _ 46) 32 (gOf _ _ 47) 32
        rw [g46, g47]
        exact hAp
      · obtain rfl := (Option.some.inj h1).symm
        obtain rfl := (Option.some.inj h2).symm
        show Apart (gOf _ _ 47) 32 (gOf _ _ 46) 32
        rw [g46, g47]
        unfold Apart at hAp ⊢
        omega
    · have z : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
      have eAd : reg st'.data .rcx + reg st'.data .rdx = ad a := by rw [rCx, rDx, ← h46, ea]
      have eBd : reg st'.data .rax + reg st'.data .rsi = ad b := by rw [rAx, rSi, eb]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> dsimp only
      · rw [b14, z, BitVec.add_zero, ← eAd]
        exact Trace.add_apply _ _
      · rw [b14, z, BitVec.add_zero, ← eAd, BitVec.add_comm]
        exact Trace.add_apply _ _
      · rw [b15, z, BitVec.add_zero, ← eBd]
        exact Trace.add_apply _ _
      · rw [b15, z, BitVec.add_zero, ← eBd, BitVec.add_comm]
        exact Trace.add_apply _ _
  refine kC _ st' ⟨hg', ⟨bl, σ, tb, hE.atPc rfl (base_of_at2 hA' rfl hL (hm.df.trans hE.env.base.df)
    hE.env.base.sofar)⟩, hA', h176⟩ ?_ ?_ hm
  · rw [g46, hd]
    exact hCa
  · rw [g47, hd]
    exact hCb

/-- **A link into the held frame**, from the first cell's page's slot: the next event with the same memory (`kL`), or
the failure (`kF`). -/
theorem heldL_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (h : EvS F (evPg 3209 .r8) (.link a b :: l) m g st)
    (ha : a < m.used) (hb : b < 2 ^ 32) (hne : a ≠ b) (hs : EvAll F fun sk ↦ sk a ≠ sk b)
    (hg : PgAt a g) (hdx : reg st.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a))
    (h8 : reg st.data .r8 = g 65) (hk : EvLk m a b st.data) (hcur : EvCur F l.length st.data) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m g' st' → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨rcx, rdx, -, -, r12, r13, r14, hmem, hwr⟩ := wPg3209_f0
  obtain ⟨kax, ksi, k8⟩ := wPg3209_k
  refine h.page hp hL ha hg hdx wPg3209 hwr hmem rcx rdx rfl wPg3209_0_3211.1 wPg3209_0_3211.2
    fun g2 st2 h2 e2 hc hd hm2 ↦ ?_
  have hrs2 : (evCl 3211 .rcx .rdx).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  have hcur2 : EvCur F l.length st2.data := by
    unfold EvCur
    rw [show reg st2.data .r13 = reg st.data .r13 from hm2.regs .r13 _ r13]
    exact h.leaf_reg hL (rest := [(46, 8)]) rfl hm2 hwr r14 hcur
  have xax : reg st2.data .rax = BitVec.ofNat 64 m.used := (hm2.regs .rax _ kax).trans hk.rax
  have xsi : reg st2.data .rsi = BitVec.ofNat 64 m.pages := (hm2.regs .rsi _ ksi).trans hk.rsi
  have x12 : reg st2.data .r12 = BitVec.ofNat 64 b := (hm2.regs .r12 _ r12).trans hk.r12
  have x8 : reg st2.data .r8 = g2 65 := ((hm2.regs .r8 _ k8).trans h8).trans e2.1.symm
  obtain ⟨-, hV⟩ := h2.cellVals hL ha hc
  obtain ⟨g64, g66, hu, hpg, hcell⟩ := h2.cell hL hrs2 evT_memW
  -- the replay, when it is not both cells written alike
  have hno : ¬((a < m.used ∧ (m.cells a).state = .written) ∧ (b < m.used ∧ (m.cells b).state = .written) ∧
      (m.cells a).word = (m.cells b).word) → EvAll F fun sk ↦ replay sk m (.link a b) = none :=
    fun hn s' gs w gj a1 a2 ↦ (replay_held (hs s' gs w gj a1 a2)).trans (ite_eq_right_of_eq_false _ _ (eq_false hn))
  have tU : ∀ {r : Bool}, _ → (m.used ≤ b ↔ r = true) := fun {r} hc ↦
    cond_used (E := (evCl 3211 .rcx .rdx).envAt F.c.k g2 st2.data) (a := .reg .rax) (k := .reg .r12) (b := r) xax x12 hu
      (Nat.lt_trans hb (by norm_num)) hc
  obtain ⟨-, -, -, -, -, -, w0⟩ := wCl3211_f0
  obtain ⟨-, -, -, -, -, -, w1⟩ := wCl3211_f1
  obtain ⟨s3, d3, -, -, -, u13, u14, m3, w3⟩ := wCl3211_f3
  obtain ⟨k3c, k3d, k38⟩ := wCl3211_k
  refine At2.walkB hp h2.at2 wCl3211 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · refine kF _ _ (h2.toFail hL (hno fun hn ↦ ?_) hrs2 hm3 w0 hpc3 wCl3211_0_4339.1 wCl3211_0_4339.2)
    exact absurd ((cond_written8 hV.s hc3.1).mp hn.1.2) (by decide)
  · refine kF _ _ (h2.toFail hL (hno fun hn ↦ ?_) hrs2 hm3 w1 hpc3 wCl3211_1_4339.1 wCl3211_1_4339.2)
    exact absurd hn.2.1.1 (Nat.not_lt.mpr ((tU hc3.1).mpr
      rfl))
  · have hb' : ¬ m.used ≤ b := fun h' ↦ absurd
      ((tU hc3.2.1).mp h') (by decide)
    have hp' := cond_page (E := (evCl 3211 .rcx .rdx).envAt F.c.k g2 st2.data) (b := true) (a := .reg .rsi)
      (k := .un .trunc .W32 (.reg .r12)) xsi (trunc_u32 (x := .reg .r12) x12 hb) hpg hb hc3.1
    exact absurd (hp'.mp (hcell b (Nat.not_le.mp hb')).1) (by decide)
  -- the first cell written, the second covered
  have hsa : (m.cells a).state = .written := (cond_written8 hV.s hc3.2.2.1).mpr rfl
  have hbu : b < m.used := Nat.not_le.mp fun h' ↦ absurd
    ((tU hc3.2.1).mp h') (by decide)
  have eT : (Sym.un .trunc .W32 (.reg .r12)).eval ((evCl 3211 .rcx .rdx).envAt F.c.k g2 st2.data) = BitVec.ofNat 64 b :=
    trunc_u32 (x := .reg .r12) x12 hb
  have ed : (Sym.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)).eval
      ((evCl 3211 .rcx .rdx).envAt F.c.k g2 st2.data) = BitVec.ofNat 64 (b / pageCells) := by
    show BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.reg .r12)).eval _) (BitVec.ofNat 64 16) = _
    rw [eT, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.shr16 hb]
  obtain ⟨h3, hg3⟩ := h2.toPage hL hrs2 evT_memW hm3 w3 hpc3 (gs := wCl3211_σ3_3220) (by decide) wCl3211_3_3220.1
    wCl3211_3_3220.2 rfl rfl hbu (slot_eval (b := .reg .r8) x8 eT hb) ((hm3.regs .r8 _ k38).trans x8)
    ((hm3.regs .rdi _ d3).trans ed)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro h2.at2.wf m3
  have hsi3 : reg st3.data .rsi = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b) := by
    refine (hm3.regs .rsi _ s3).trans ?_
    show UnOp.apply (.zext .W16) .W32 (reg st2.data .r12) = _
    rw [x12]
  have hcur3 : EvCur F l.length st3.data := by
    unfold EvCur
    rw [show reg st3.data .r13 = reg st2.data .r13 from hm3.regs .r13 _ u13]
    exact h2.leaf_reg hL hrs2 hm3 w3 u14 hcur2
  obtain ⟨-, -, -, -, -, v13, v14, -, hw4⟩ := wPg3220_f0
  refine EvS.page2 hp hL h3 ha hbu hne hg3 hsi3 (ga := g2) rfl (by rw [hd3]; exact hc) (by
    rw [e2.2, show reg st3.data .rcx = reg st2.data .rcx from hm3.regs .rcx _ k3c,
      show reg st3.data .rdx = reg st2.data .rdx from hm3.regs .rdx _ k3d]) fun g4 st4 h4 hCa hCb hm4 ↦ ?_
  have hcur4 : EvCur F l.length st4.data := by
    unfold EvCur
    rw [show reg st4.data .r13 = reg st3.data .r13 from hm4.regs .r13 _ v13]
    exact h3.leaf_reg hL (rest := [(46, 8)]) rfl hm4 hw4 v14 hcur3
  have hrs4 : cCl2.rs = Serial.baseRs ++ outR :: [(46, 32), (47, 32)] := rfl
  have hR4 := regions_of h4.base hrs4
  have b14 : (cCl2.envAt F.c.k g4 st4.data).base 14 = g4 46 :=
    Env.base_eq (n := 32) (show (cCl2.regions g4)[14]? = _ by rw [hR4]; rfl)
  have b15 : (cCl2.envAt F.c.k g4 st4.data).base 15 = g4 47 :=
    Env.base_eq (n := 32) (show (cCl2.regions g4)[15]? = _ by rw [hR4]; rfl)
  have vA := CellVals.of_load (o := 0) b14 (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hCa)
  have vB := CellVals.of_load (o := 0) b15 (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hCb)
  have t0 : ∀ {q : Bool}, _ → ((m.cells a).word.c0.lane = (m.cells b).word.c0.lane ↔ q = false) := fun {q} hc ↦
    cond_lane (b := q) vA.c0 vB.c0 hc
  have t12 : ∀ {q : Bool}, _ → ((m.cells a).word.c1.lane = (m.cells b).word.c1.lane ∧
      (m.cells a).word.c2.lane = (m.cells b).word.c2.lane ↔ q = true) := fun {q} hc ↦
    cond_two (r := q) vA.c1 vA.c2 vB.c1 vB.c2 hc
  obtain ⟨-, -, -, -, -, -, z0⟩ := wCl3222_f0
  obtain ⟨-, -, -, -, -, -, -, -, -, z1⟩ := wCl3222_f1
  obtain ⟨-, -, -, -, -, -, y13, y14, -, z2⟩ := wCl3222_f2
  refine At2.walkB hp h4.at2 wCl3222 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st5 ⟨hm5, hc5, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, hc5, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, hc5, hpc5⟩ ↦ ?_,
      fun st5 ⟨hm5, hc5, hpc5⟩ ↦ ?_, trivial⟩
  · refine kF _ _ (h4.toFail hL (hno fun hn ↦ ?_) hrs4 hm5 z0 hpc5 wCl3222_0_4339.1 wCl3222_0_4339.2)
    exact absurd ((cond_written8 vB.s hc5.1).mp hn.2.1.2) (by decide)
  · refine kF _ _ (h4.toFail hL (hno fun hn ↦ ?_) hrs4 hm5 z1 hpc5 wCl3222_1_4339.1 wCl3222_1_4339.2)
    exact absurd ((t0 hc5.1).mp (by rw [hn.2.2])) (by decide)
  · have hw : (m.cells a).word = (m.cells b).word :=
      word_ext ((t0 hc5.2.1).mpr rfl) ((t12 hc5.1).mpr rfl).1 ((t12 hc5.1).mpr rfl).2
    refine kL _ _ ((h4.toJoin hL hrs4 hm5 z2 hpc5 wCl3222_2_3064.1 wCl3222_2_3064.2).step fun s' gs w gj a1 a2 ↦ ?_) ?_
    · exact (replay_held (hs s' gs w gj a1 a2)).trans
        (ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨ha, hsa⟩, ⟨hbu, (cond_written8 vB.s hc5.2.2.1).mpr rfl⟩, hw⟩))
    · unfold EvCur
      rw [show reg st5.data .r13 = reg st4.data .r13 from hm5.regs .r13 _ y13]
      exact h4.leaf_reg hL hrs4 hm5 z2 y14 hcur4
  · refine kF _ _ (h4.toFail hL (hno fun hn ↦ ?_) hrs4 hm5 z2 hpc5 wCl3222_2_4339.1 wCl3222_2_4339.2)
    exact absurd ((t12 hc5.1).mp ⟨by rw [hn.2.2], by rw [hn.2.2]⟩) (by decide)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
