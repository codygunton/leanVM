module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountStore
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCell
public import ProverAsm.Runtime.LibcWitness.Pool

/-!
# `merge`'s counts in `segments::run` (x86-64): a cell's count

- `cpage_step` (`3526` to `3539`): the cell's address, from its page's slot; the page index past the pages (`5091`) does
  not happen, the memory covers the cell;
- `ccell_step` (`3539`): the count and the counts' maximum stored, the model's `putCount`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Over inRange putCount putCountN putCount_of_none putCount_of_some)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.Execute.SegRun (cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of ult32 eq32)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- **At the cell** (`3539`): the window (ghost `46`) at its 32 bytes, its page's address read from the page table; its
new count `N` in `R13`. The memory `m` covers it (`m0` before). -/
structure CountCellAt [Host] (x : CountCtx) (G j0 v y N : Nat) (m0 m : Mem GPow) (g : Nat → BitVec 64)
    (md : MachineData) : Prop where
  bkt : CountBkt x md G j0 v y
  mem : m = m0.ensure (x.T.key y)
  new : putCountN (inRange x.held) x.ov (x.T.key y) = some N
  r13 : reg md .r13 = BitVec.ofNat 64 N
  cell : ∃ a : BitVec 64, WordAt md.dmem (g 65 + BitVec.ofNat 64 (8 * (x.T.key y / pageCells))) 8 a.toNat ∧
    g 46 = a + BitVec.ofNat 64 (cellBytes * (x.T.key y % pageCells))

end

public section

/-- `Mem::ensure` covers the cell. -/
theorem ensure_covers {T : Type} (m : Mem T) (k : Nat) : k < (m.ensure k).used := by
  unfold Mem.ensure
  split
  · simp [Mem.grow, Mem.reserve]
  · omega

/-- A 32-bit value cut to 32 bits. -/
theorem trunc32_ofNat {v : Nat} (h : v < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A byte of a range in a region. -/
theorem lim_in {b p : BitVec 64} {o k sz : Nat} (hnw : b.toNat + sz ≤ 2 ^ 64) (ho : o + k ≤ sz) (hk : 0 < k)
    (h1 : b.toNat + o ≤ p.toNat) (h2 : p.toNat < b.toNat + (o + k)) : InRange (b + BitVec.ofNat 64 o) k p := by
  have e : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
  exact ⟨h1, by omega⟩

/-- **The new maximum** (`maxCountS`). -/
theorem maxCount_eval [Host] {E : Env} {u w : Nat} (hu : E.regs .r13 = BitVec.ofNat 64 u)
    (hw : (Sym.load 3 760 4).eval E = BitVec.ofNat 64 w) (hu32 : u < 2 ^ 32) (hw32 : w < 2 ^ 32) :
    (maxCountS.eval E).toNat = max w u := by
  have hr : (Sym.reg .r13).eval E = BitVec.ofNat 64 u := hu
  have hc : (SBool.or (.cmp .ult .W32 (.reg .r13) (.load 3 760 4)) (.cmp .eq .W32 (.reg .r13) (.load 3 760 4))).eval E =
      decide (u ≤ w) := by
    simp only [SBool.eval, hr, hw]
    rw [ult32 (low32_ofNat u) (low32_ofNat w) hu32 hw32, eq32 (low32_ofNat u) (low32_ofNat w) hu32 hw32]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  show (UnOp.apply .trunc .W32 (if (SBool.or (.cmp .ult .W32 (.reg .r13) (.load 3 760 4))
    (.cmp .eq .W32 (.reg .r13) (.load 3 760 4))).eval E = true then (Sym.load 3 760 4).eval E
      else UnOp.apply .trunc .W32 ((Sym.reg .r13).eval E))).toNat = _
  rw [hc, hr, hw]
  by_cases h : u ≤ w
  · rw [ite_eq_left (decide_eq_true h), trunc32_ofNat hw32, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by simpa using h), trunc32_ofNat hu32, trunc32_ofNat hu32, BitVec.toNat_ofNat]
    omega

/-- A covered cell's count put, as the machine holds it. -/
theorem bumpTo_covered {m : Mem GPow} {k n : Nat} (h : k < m.used) :
    gless (bumpTo m k n) = withCount (gless m) k n (max m.counts n) := by
  unfold bumpTo gless withCount
  simp only [Nat.not_le.mpr h, ↓reduceIte, Mem.mk.injEq, true_and, and_true]
  omega

variable [Host] {c : Ctx} {x : CountCtx} {q : CountObj} {g : Nat → BitVec 64} {st : MachineState}
  {G j0 v y N : Nat} {m0 : Mem GPow}

/-- **To a cut with one writable window** of `sz` bytes (ghost `46`), its aliases `al`. -/
theorem CountSt.windowW [ObPin] (hL : Layout c) {A B : Cut2} (h : CountSt c x A q g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {rs : List (Nat × Nat)} {al0 : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    (hB : B = Serial.sc i regs words rs al0 ro born vregs ret labs bnds dty) {sz : Nat}
    {al : List (Sym × Nat × Int)} (hBr : B.rs = Serial.baseRs ++ [outR, (46, sz)])
    (hal : B.aliases = outAl :: al) (hbd : B.bounds = Serial.spillAligned ++ evAligned) (hborn : 14 ∈ B.born)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    (hok : edgeOk2 σ A B 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A B) = true)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45)
    (hW : WinW c st'.data.dmem x.o (gOf σ (A.envAt c.k g st.data) 46) sz)
    (ha : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 3 = c.ma →
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 14 = gOf σ (A.envAt c.k g st.data) 46 →
      ∀ q ∈ al, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
        (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    CountSt c x B q (gOf σ (A.envAt c.k g st.data)) st' := by
  have hg' : BaseG c x.it (gOf σ (A.envAt c.k g st.data)) := h.base.of_gOf hσ fun _ ↦ rfl
  have hR := regions_of hg' hBr
  have hb3 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 3 = c.ma :=
    Env.base_eq (n := 768) (show (B.regions _)[3]? = _ by rw [hR]; rfl)
  have hb14 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 14 = gOf σ (A.envAt c.k g st.data) 46 :=
    Env.base_eq (n := sz) (show (B.regions _)[14]? = _ by rw [hR]; rfl)
  refine h.leaf hL hrs hm hw hB hg' (e45.trans h.o45) ?_
  refine win_next_of (B := B) hL h.base h.at2 hm (rest := [(46, sz)]) (al := al) (bd := evAligned) hBr hal hbd hpc hσ hok
    (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
      (fun _ h ↦ h) a (.inl h)).elim .inl fun h ↦ False.elim h) ?_
    (fresh_rw hg' hBr (fun a ha ↦ ?_) (fun q hq ↦ ?_) fun a b q q' hne ha hb ↦ ?_) (ha hb3 hb14)
    (evAligned_ok hL hg' (show (B.regions _)[0]? = _ by rw [hR]; rfl)) trivial
  · rw [e45, h.o45]
    exact (h.frame hrs hm hw).word h.h176 (by decide)
  · obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
    exact hborn
  · obtain rfl := List.mem_singleton.mp hq
    rw [e45, h.o45]
    exact hW
  · have h1 := (List.getElem?_eq_some_iff.mp ha).1
    have h2 := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_singleton] at h1 h2
    omega

/-- **The cell's address** (`3526` to `3539`). -/
theorem cpage_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c) (h : CountSt c x (evJ 3526) q g st)
    (hP : CountPut c x G j0 v y m0 q.m st.data) {R : MachineState → Prop}
    (kC : ∀ (N : Nat) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x cCountCell q g' st' →
      CountCellAt x G j0 v y N m0 q.m g' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hB, hmem, hN, hbx, h13, h88⟩ := hP
  obtain ⟨hget, hy, hf⟩ := hB.facts
  obtain ⟨w0, w32, w40, w44⟩ := h.tab.entry y hy hf
  have hk32 := wordAt4_lt w0
  have hlt : x.T.key y < q.m.used := by rw [hmem]; exact ensure_covers _ _
  obtain ⟨hm0, rs, hbl, -, hM, -⟩ := h.ev.split hL hK
  obtain ⟨hpg, hWs, hws, -, -⟩ := (evMid_iff.mpr h.ev).cell hL hbl hM h.h176 hlt
  obtain ⟨-, e65, e66⟩ := mem_words h.base h.at2 (r := [outR]) rfl (by decide) hM
  have hpu := wordAt8_lt hM.full.mem.pages.len
  have htr : (Sym.un .trunc .W32 (.reg .rbx)).eval ((evJ 3526).envAt c.k g st.data) =
      BitVec.ofNat 64 (x.T.key y) := by
    show UnOp.apply .trunc .W32 (reg st.data .rbx) = _
    rw [hbx, trunc32_ofNat hk32]
  obtain ⟨m1, s1, r13, rax, rcx, rdx, rdi⟩ := wTJ3526_regs
  refine At2.walkB hp h.at2 wTJ3526 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- `5091`
    exact absurd ((cond_page (E := (evJ 3526).envAt c.k g st.data) (a := .var 66)
      (k := .un .trunc .W32 (.reg .rbx)) e66 htr hpu hk32 hc.1).mp hpg)
      (by decide)
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro h.at2.wf m1
  have e46 : gOf wTJ3526_σ1 ((evJ 3526).envAt c.k g st.data) 46 =
      hm0.pt.ptr + BitVec.ofNat 64 (8 * (x.T.key y / pageCells)) :=
    slot_eval (b := .var 65) (k := .un .trunc .W32 (.reg .rbx)) e65 htr hk32
  have h1 := h.window hL (rest := []) rfl hm1 (writes_nil m1) (B := cCountPg) rfl (sz := 8)
    (a := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 8))) (off := 0) (bd := evAligned) rfl rfl rfl rfl
    (by decide) hpc1 (by decide) wTJ3526_edges wTJ3526_cov rfl (by rw [e46, hd1]; exact hWs.ok)
    (by
      show BinOp.apply .add .W64 (st1.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (st1.data.regs.get64 .rdi)
        (BitVec.ofNat 64 8)) = _
      rw [hm1.regs _ _ rcx, hm1.regs _ _ rdi]
      exact (BitVec.add_zero _).symm)
    fun hg' ↦ evAligned_ok hL hg' (show (cCountPg.regions _)[0]? = _ by
      rw [regions_of hg' (C := cCountPg) (rest := [outR, (46, 8)]) rfl]
      rfl)
  set g1 := gOf wTJ3526_σ1 ((evJ 3526).envAt c.k g st.data)
  have g65 : g1 65 = g 65 := rfl
  have hB1 := hB.keep (scanKept_same hm1 s1)
  obtain ⟨m2, s2, r13', rax', rcx', rdx'⟩ := wCountPg_regs
  refine At2.walkB hp h1.at2 wCountPg ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro h1.at2.wf m2
  have hR1 := regions_of h1.base (C := cCountPg) (rest := [outR, (46, 8)]) rfl
  set E1 := cCountPg.envAt c.k g1 st1.data
  have hb0 : E1.base 0 = c.R - 8#64 := Env.base_eq (n := 2456) (show (cCountPg.regions g1)[0]? = _ by rw [hR1]; rfl)
  have hb3 : E1.base 3 = c.ma := Env.base_eq (n := 768) (show (cCountPg.regions g1)[3]? = _ by rw [hR1]; rfl)
  have hb14 : E1.base 14 = hm0.pt.ptr + BitVec.ofNat 64 (8 * (x.T.key y / pageCells)) :=
    (Env.base_eq (n := 8) (show (cCountPg.regions g1)[14]? = _ by rw [hR1]; rfl)).trans e46
  have l0 : (Sym.load 14 0 8).eval E1 = hm0.pg (x.T.key y / pageCells) := by
    refine (load_of hb14 ?_).trans (ofNat_toNat' _)
    show WordAt st1.data.dmem _ 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hd1]
    exact hws
  have l96 : (Sym.load 0 96 4).eval E1 = BitVec.ofNat 64 (x.T.val y).cell.count := load_of hb0 (by
    show WordAt st1.data.dmem _ 4 _
    rw [show c.R - 8#64 + BitVec.ofNat 64 96 = c.R + BitVec.ofNat 64 88 from frame_add c 88, hd1]
    exact h88)
  have eax : (Sym.reg .rax).eval E1 = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 (x.T.key y)) := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs _ _ rax]
    show UnOp.apply (.zext .W16) .W32 (reg st.data .rbx) = _
    rw [hbx]
  have ecell : gOf wCountPg_σ E1 46 = cellAddr hm0.pg (x.T.key y) :=
    cell_eval (b := .load 14 0 8) (k := .reg .rax) l0 eax
  have hw2 : WordAt st2.data.dmem (hm0.pt.ptr + BitVec.ofNat 64 (8 * (x.T.key y / pageCells))) 8
      (hm0.pg (x.T.key y / pageCells)).toNat := by rw [hd2, hd1]; exact hws
  obtain ⟨-, -, -, hWc, -⟩ := (evMid_iff.mpr h.ev).cell hL hbl hM h.h176 hlt
  have hsum := h.tab.fit _ _ hN
  have hNe : (x.T.val y).cell.count + (x.T.val y).delta < 2 ^ 32 := hsum
  have h2 := h1.windowW hL (rest := [(46, 8)]) rfl hm2 (writes_nil m2) (B := cCountCell) rfl (sz := 32)
    (al := [(.bin .add .W64 (.reg .rcx) (.reg .rax), 14, 0), (.bin .add .W64 (.reg .rax) (.reg .rcx), 14, 0),
      (.reg .rdx, 3, 0)]) rfl rfl rfl (by decide) hpc2 (by decide) wCountPg_edges wCountPg_cov rfl
    (by rw [ecell, hd2, hd1]; exact hWc) fun h3 h14 q hq ↦ by
      have ecx : st2.data.regs.get64 .rcx + st2.data.regs.get64 .rax = gOf wCountPg_σ E1 46 := by
        rw [hm2.regs _ _ rcx', hm2.regs _ _ rax', ← ProverX64V3Clmul.Trace.add_apply]
        rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show BinOp.apply .add .W64 (st2.data.regs.get64 .rcx) (st2.data.regs.get64 .rax) = Env.base _ 14 + 0#64
        rw [ProverX64V3Clmul.Trace.add_apply, ecx, h14, BitVec.add_zero]
      · show BinOp.apply .add .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rcx) = Env.base _ 14 + 0#64
        rw [ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, ecx, h14, BitVec.add_zero]
      · show st2.data.regs.get64 .rdx = Env.base _ 3 + 0#64
        rw [hm2.regs _ _ rdx', h3, BitVec.add_zero]
        show st1.data.regs.get64 .rdx = _
        rw [hm1.regs _ _ rdx]
        show Env.base _ 3 + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact Env.base_eq (n := 768) (show ((evJ 3526).regions g)[3]? = _ by
          rw [regions_of h.base (C := evJ 3526) (rest := [outR]) rfl]
          rfl)
  refine kC _ _ st2 h2 ⟨hB1.keep (scanKept_same hm2 s2), hmem, hN, ?_, _, ?_, ecell⟩
  · -- the new count
    refine (hm2.regs _ _ r13').trans (BitVec.eq_of_toNat_eq ?_)
    show (BinOp.apply .add .W32 ((Sym.load 0 96 4).eval E1) (st1.data.regs.get64 .r13)).toNat = _
    rw [add32_toNat, l96, hm1.regs _ _ r13]
    show (_ + (reg st.data .r13).toNat) % _ = _
    rw [h13, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · show WordAt _ (g 65 + _) 8 _
    rw [e65]
    exact hw2

/-- **The count stored** (`3539`): the scan done (`kE`), or the next item (`kT`). -/
theorem ccell_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c) (h : CountSt c x cCountCell q g st)
    (hC : CountCellAt x G j0 v y N m0 q.m g st.data) (hI : ItemsPut x m0 v) {R : MachineState → Prop}
    (kE : ∀ (q' : CountObj) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x (evJ 3551) q' g' st' →
      ItemsPut x q'.m x.items.length → Eventually (step1 Host.exe) R st')
    (kT : ∀ (j1 : Nat) (q' : CountObj) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x (evJ 3496) q' g' st' →
      CountScan x st'.data G j1 (v + 1) → ItemsPut x q'.m (v + 1) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hB, hmem, hN, h13, a, hwa, h46⟩ := hC
  obtain ⟨hget, hy, hf⟩ := hB.facts
  have hk32 := h.key_lt hy hf
  have hlt : x.T.key y < q.m.used := by rw [hmem]; exact ensure_covers _ _
  have hN32 := h.tab.fit _ _ hN
  obtain ⟨hm0, rs, hbl, -, hM, -, hso, hrest, hcont⟩ := h.ev.split hL hK
  obtain ⟨hpg, -, hws, hWc, -⟩ := (evMid_iff.mpr h.ev).cell hL hbl hM h.h176 hlt
  obtain ⟨-, e65, -⟩ := mem_words h.base h.at2 (r := [outR, (46, 32)]) rfl (by decide) hM
  have henv := h.ev.env.env.1
  rw [e65] at hwa
  obtain rfl : a = hm0.pg (x.T.key y / pageCells) := BitVec.eq_of_toNat_eq (hwa.2.symm.trans hws.2)
  have hcell : g 46 = cellAddr hm0.pg (x.T.key y) := h46
  have hac : x.T.key y < pageCells * q.m.pages := Nat.lt_of_lt_of_le hlt hM.full.mem.usedLe
  have hR := regions_of h.base (C := cCountCell) (rest := [outR, (46, 32)]) rfl
  set E := cCountCell.envAt c.k g st.data with hE
  have hr3 : E.regions[3]? = some (c.ma, 768) := by
    show (cCountCell.regions g)[3]? = _
    rw [hR]
    rfl
  have hr14 : E.regions[14]? = some (cellAddr hm0.pg (x.T.key y), 32) := by
    show (cCountCell.regions g)[14]? = _
    rw [hR, ← hcell]
    rfl
  have hwcnt : WordAt st.data.dmem (c.ma + BitVec.ofNat 64 760) 4 q.m.counts := hM.full.mem.counts
  have l760 : (Sym.load 3 760 4).eval E = BitVec.ofNat 64 q.m.counts := load_of (Env.base_eq (n := 768) hr3) hwcnt
  have hc32 := wordAt4_lt hwcnt
  obtain ⟨hitem, hwin, hf14, hf3⟩ := wCountCell_store
  -- the count stored: the next join's state
  have key : ∀ {i : Nat} {st' : MachineState}, Match E wCountCell.S0 st'.data → st'.pc = Host.addrOf (c.k + i) →
      edgeOk2 [] cCountCell (evJ i) 14 wCountCell.S0 (Serial.writable ++ [(14, 0, 32)]) = true →
      (cCountCell.dirty ++ Serial.writable).all (covered [] [] cCountCell (evJ i)) = true →
      CountSt c x (evJ i) ⟨hm0.blocks (gless (putCount (inRange x.held) x.ov q.m (x.T.key y))) ++ rs, q.σ, q.tb,
        putCount (inRange x.held) x.ov q.m (x.T.key y)⟩ (gOf [] E) st' := fun {i st'} hm hpc hok hcov ↦ by
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro h.at2.wf
    have hsoL := hm.sameOutside_within h.at2.wf hwin
    have hag : ∀ p, ¬ InRange (cellAddr hm0.pg (x.T.key y) + 24#64) 4 p → ¬ InRange (c.ma + 760#64) 4 p →
        st'.data.dmem.get? p = st.data.dmem.get? p := fun p h1 h2 ↦ hsoL p fun ⟨l, hl, b, sz, hb, h3, h4⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr14.symm.trans hb))
        exact h1 (lim_in (o := 24) hWc.ok.noWrap (by decide) (by decide) h3 h4)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr3.symm.trans hb))
        exact h2 (lim_in (o := 760) (hM.disj.1 _ List.mem_cons_self) (show 760 + 4 ≤ 768 by decide) (by decide) h3 h4)
    have hw1 : WordAt st'.data.dmem (cellAddr hm0.pg (x.T.key y) + 24#64) 4 N :=
      LibcWitness.wordAt_of_write hm hr14 (o := 24) (n := 4) (by decide) hf14 (by
        show (UnOp.apply .trunc .W32 (reg st.data .r13)).toNat % _ = _
        rw [h13, trunc32_ofNat hN32, BitVec.toNat_ofNat]
        omega)
    have hw2 : WordAt st'.data.dmem (c.ma + 760#64) 4 (max q.m.counts N) :=
      LibcWitness.wordAt_of_write hm hr3 (o := 760) (n := 4) (by decide) hf3 (by
        rw [maxCount_eval h13 l760 hN32 hc32]
        omega)
    have hBk := MemBack.ofCount hL hso hM hk hac hag hw1 hw2
    have ep : gless (putCount (inRange x.held) x.ov q.m (x.T.key y)) =
        withCount (gless q.m) (x.T.key y) N (max q.m.counts N) := by
      rw [putCount_some hN, bumpTo_covered hlt]
    rw [← ep] at hBk
    have hfr : ∀ o k, o + k ≤ 2448 → SegWalk.AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) k :=
      fun o k ho z hz ↦ (hBk.quiet _ (quiet_frame hL hso henv (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_off0 (show o + z < 2448 by omega)))).1
    have h176' := WordAt.of_agree h.h176 (hfr 176 8 (by decide))
    have hg' : BaseG c x.it (gOf [] E) := h.base.of_gOf (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl
    have hA' : At2 c.k c.m0 Serial.frameSize (Out c) NoH (evJ i) (fun _ _ ↦ True) (gOf [] E) st' c.rel := by
      refine win_next_of (B := evJ i) hL h.base h.at2 hm (rest := []) (al := []) (bd := evAligned) rfl rfl rfl hpc
        (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil) hok (fun p hp ↦ ?_) ?_ (fresh_none rfl)
        (fun q hq ↦ absurd hq List.not_mem_nil) (evAligned_ok hL hg' ?_) trivial
      · obtain ⟨l, hl, b, sz, hb, h3, h4⟩ := hp
        rw [← List.append_assoc] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov (fun _ h ↦ h) p
            (.inl ⟨l, hl, b, sz, hb, h3, h4⟩)).elim .inl fun h ↦ False.elim h
        · obtain rfl := List.mem_singleton.mp hl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr14.symm.trans hb))
          have hnw : (cellAddr hm0.pg (x.T.key y)).toNat + 32 ≤ 2 ^ 64 := hWc.ok.noWrap
          have h3' : (cellAddr hm0.pg (x.T.key y)).toNat + 0 ≤ p.toNat := h3
          have h4' : p.toNat < (cellAddr hm0.pg (x.T.key y)).toNat + 32 := h4
          have e : p = cellAddr hm0.pg (x.T.key y) +
              BitVec.ofNat 64 (p.toNat - (cellAddr hm0.pg (x.T.key y)).toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          rw [e]
          exact .inr (hWc.ok.out _ (by omega))
      · show WordAt st'.data.dmem (c.R + 176#64) 8 (g 45).toNat
        rw [h.o45]
        exact h176'
      · show ((evJ i).regions _)[0]? = _
        rw [regions_of hg' (C := evJ i) (rest := [outR]) rfl]
        rfl
    have hsoF : Sofar c q.σ (hm0.blocks (gless (putCount (inRange x.held) x.ov q.m (x.T.key y))) ++ rs ++ x.own ++ x.ab)
        q.tb st'.data.dmem := Sofar.congr hBk.after fun b ↦ by
      simp only [List.mem_append]
      tauto
    have hown : ∀ p, InRegions x.own p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p ⟨b, hb, hin⟩ ↦ by
      have hb' := List.mem_append_right rs (List.mem_append_left x.ab hb)
      exact (hBk.quiet p (quiet_live hL hso hb' (hrest b hb') hin)).1
    exact {
      base := hg'
      o45 := h.o45
      ev := hcont hBk ⟨List.suffix_refl _, fun k ↦ by rw [ProverAsm.Model.Segments.putCount_links]; exact h.ev.room k⟩ (fun s' gs w g' r1 r2 r3 run ks ↦ by
        obtain ⟨e1, e2, e3⟩ := h.tab.seg s' w gs g' r1 r2 r3
        have hk := e3 (x.T.key y) (by rw [h.tab.rep y hy hf]; rfl)
        have h' := (mergeEnd_put (m := q.m) (run := run) (ks := ks) (p := x.p) (b := bnd x.n c.threads x.j)
          (last := lastOf x.j gs.length) hk).symm
        rw [e1, e2] at h'
        rw [mergeEvs_nil, mergeEvs_nil]
        exact congrArg some h') (base_of_at2 hA' rfl hL (hm.df.trans h.ev.env.base.df) hsoF)
      h176 := h176'
      tab := h.tab.agree (h.ev.slot_own h.h176) hown (fun p hp ↦ (hBk.quiet p (quiet_ro hso (hK p (.inl hp)))).1)
        (hfr 160 4 (by decide)) (hfr 36 4 (by decide))
      at2 := hA' }
  have hput : ItemsPut x (putCount (inRange x.held) x.ov q.m (x.T.key y)) (v + 1) := by
    rw [hmem]
    unfold Mem.ensure
    split
    · rename_i hu
      rw [putCount_grow hN hu]
      exact hI.put hget
    · exact hI.put hget
  refine At2.walkB hp h.at2 wCountCell ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hl := (hB.item h.items_lt hc.1).mpr rfl
    exact kE _ _ st' (key hm hpc wCountCell_edges.1 wCountCell_cov.1) (hl ▸ hput)
  · have hl : v + 1 ≠ x.items.length := fun hl ↦ absurd ((hB.item h.items_lt hc.1).mp hl) (by decide)
    have hlt' : v < x.items.length := hB.scan.lt
    exact kT _ _ _ st' (key hm hpc wCountCell_edges.2 wCountCell_cov.2)
      (hB.pass hk32 (itemKept_next hm hitem) (by omega)) hput

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
