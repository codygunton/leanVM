module

public import ProverX64V3Clmul.Execute.ExecOnce.MemPut
import all ProverX64V3Clmul.Execute.ExecOnce.Walks6
import ProverX64V3Clmul.Execute.ExecOnce.MarkRun
import ProverX64V3Clmul.Execute.ExecOnce.PostKit
import ProverX64V3Clmul.Execute.ExecOnce.Steps3
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the steps of the two `m.put`s (1074 to 1137)

- `keep_edge`: an edge whose leaf leaves the `Mem` and the function's blocks;
- `c1074_step`, `c1076_step`, `c1081_step`, `c1104_step`, `c1110_step`, `c1117_step`; `puts_run`: all of them.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegRun (Fr cellAddr)
open ProverX64V3Clmul.Execute.WalkMem (pageRegs)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Parameters (E)

public section

/-! ## The leaves' writes -/

/-- The edges, the frame alone written, off the `Mem`. -/
theorem ok_puts :
    (edgeOk2 [] c1074 c1076 12 wk1074.S1 (lim0 ++ []) = true ∧ writesWithin wk1074.S1 (limF ++ []) = true) ∧
    (edgeOk2 [(163, .load 12 0 8)] c1076 c1081 12 wk1076.S1 (lim0 ++ []) = true ∧
      writesWithin wk1076.S1 (limF ++ []) = true) ∧
    (edgeOk2 [(164, .load 3 24 8), (165, .load 3 32 8), (166, .load 3 40 8)] c1104 c1110 12 wk1104.S0 (lim0 ++ []) =
      true ∧ writesWithin wk1104.S0 (limF ++ []) = true) ∧
    (edgeOk2 [(167, .load 12 0 8)] c1110 c1117 12 wk1110.S1 (lim0 ++ []) = true ∧
      writesWithin wk1110.S1 (limF ++ []) = true) := by
  decide +kernel

/-- The leaves that write a cell: its word and its state. -/
theorem ok_cell :
    (edgeOk2 [] c1081 c1104 12 wk1081.S0 (lim0 ++ [(12, 0, 24), (12, 28, 29)]) = true ∧
      writesWithin wk1081.S0 (limF ++ [(12, 0, 24), (12, 28, 29)]) = true) ∧
    (edgeOk2 [] c1117 c1137 12 wk1117.S0 (lim0 ++ [(12, 32, 56), (12, 60, 61)]) = true ∧
      writesWithin wk1117.S0 (limF ++ [(12, 32, 56), (12, 60, 61)]) = true) := by
  decide +kernel

theorem mem_c1081 :
    (∀ i < 8, findWrite 12 (0 + i) wk1081.S0.mem = some (.load 3 0 8, i)) ∧
    (∀ i < 8, findWrite 12 (8 + i) wk1081.S0.mem = some (.load 3 8 8, i)) ∧
    (∀ i < 8, findWrite 12 (16 + i) wk1081.S0.mem = some (.load 3 16 8, i)) ∧
    (∀ i < 1, findWrite 12 (28 + i) wk1081.S0.mem = some (.lit 2, i)) := by
  decide +kernel

theorem mem_c1117 :
    (∀ i < 8, findWrite 12 (32 + i) wk1117.S0.mem = some (.load 3 24 8, i)) ∧
    (∀ i < 8, findWrite 12 (40 + i) wk1117.S0.mem = some (.load 3 32 8, i)) ∧
    (∀ i < 8, findWrite 12 (48 + i) wk1117.S0.mem = some (.load 3 40 8, i)) ∧
    (∀ i < 1, findWrite 12 (60 + i) wk1117.S0.mem = some (.lit 2, i)) := by
  decide +kernel

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st st' : MachineState} {u : Nat} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64}
  {n used : Nat} {cells : Nat → Cell}

omit [Host] in
theorem no_win {Ev : Env} {a : BitVec 64} : ¬ InLim Ev [] a := fun ⟨_, hq, _⟩ ↦ by cases hq

/-- **An edge whose leaf writes the frame alone, off the `Mem`.** -/
theorem keep_edge (he : Entry c) {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0) (hbA : A.bounds = frameAl)
    (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (53 ≤ q.1 ∧ q.1 ≠ 156)) = true)
    {S : SState} (hk : edgeOk2 σ A B 12 S (lim0 ++ []) = true ∧ writesWithin S (limF ++ []) = true)
    (hM : HeldM c bl M) (hA : AtD k c D A (PMem c g0 bl M u h pt pg n used cells) g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hfr : ∀ σ', c.fr.RtNow σ' (memBlk pt pg n h u ++ bl) st'.data →
      Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtD k c D B (PMem c g0 bl M u h pt pg n used cells) (gOf σ (A.envAt k g st.data)) st' := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hMb : HeldM c (memBlk pt pg n h u ++ bl) M := hM.mono fun X hX ↦ List.mem_append_right _ hX
  obtain ⟨h1, h2, h3⟩ := mem_edge (wl := []) he hrsA hrsB hdA hdB hbA hbB hσ hk.1 hk.2 hA hP.toPAft hm hpc
    (fun q hq ↦ by cases hq) (fun hs ↦ hMb _ _ (fun a ha ↦ hs a ha no_win) hP.mem) hfr hal
  exact { h1 with p := hP.same h1.p h2 fun X hX a ha ↦ h3 a (.inl ⟨X, List.mem_append_left _ hX, ha⟩) no_win }

/-- **A window on the function's block `X`** is new at the cut `B`. -/
theorem fresh_at (he : Entry c) (hl : EoLabs c) {A B : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hlb : A.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {w sz : Nat}
    (hrsB : B.rs = rs2 ++ [(w, sz)]) (hborn : B.born = [12]) {g' : Nat → BitVec 64} (hg : ∀ q ∈ rs2, g' q.1 = g q.1)
    (hsz : 0 < sz) {σ' : RtState} {bl' : List Region} {d : MachineData} (hrt : c.fr.RtNow σ' bl' d) {X : Region}
    (hX : X ∈ bl') (hle : sz ≤ X.2) (hw : g' w = X.1) : Fresh2 c.m0 d c.fr.Out B g' 12 := by
  obtain ⟨h1, h2, h3, -⟩ := slot_heap hrt hX (o := 0) (n := sz) (by omega) hsz
  rw [show X.1 + BitVec.ofNat 64 0 = g' w from (BitVec.add_zero _).trans hw.symm] at h1 h2 h3
  exact fresh_blk he hl hrsA hlb hA hrsB hborn hg hsz h1 h2 h3

section
variable (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hM : HeldM c bl M)
include hp he hl hM

/-- **1074's step**: cell 0 is covered. -/
theorem c1074_step (hn : 0 < n) (hu : 2 ≤ used) (hu' : used < 2 ^ 64) (h170 : g 170 = pt.ptr)
    (hA : AtD k c D c1074 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧
      AtD k c D c1076 (PMem c g0 bl M u h pt pg n used cells) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hb0 : (c1074.envAt k g st.data).base 0 = c.fr.base :=
    Env.base_eq (region0 (more := [(52, 32), (156, 16)]) rfl hA)
  have hz : (SBool.cmp .eq .W64 (.load 0 2232 8) (.lit 0)).eval (c1074.envAt k g st.data) = decide (used = 0) :=
    eqS_eval (loadR hb0 hP.s.used) rfl hu' (by decide)
  refine At2.walk hp hA wk1074 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (of_decide_eq_true (hz.symm.trans hc.1)) (by omega), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      trivial⟩
  have hle := hP.s.pages.le
  exact .done _ ⟨_, fun _ ↦ rfl, keep_edge he (A := c1074) (B := c1076) (mA := []) (mB := [(170, 8)]) rfl rfl rfl rfl
    rfl rfl (σ := []) (by decide) ok_puts.1 hM hA hm hpc
    (fun σ' hrt ↦ fresh_at he hl (A := c1074) (B := c1076) (mA := []) rfl rfl hA (w := 170) (sz := 8) rfl rfl
      (fun _ _ ↦ rfl) (by decide) hrt (X := (pt.ptr, 8 * pt.cap.toNat)) (by
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
        rw [vec_block hn hle]
        exact List.mem_singleton_self _) (by show 8 ≤ 8 * pt.cap.toNat; omega) h170)
    (al_win (E := c1076.envAt k (gOf [] (c1074.envAt k g st.data)) st'.data) (w := 170) (n := 8) rfl)⟩

omit hp he hl hM in
/-- The slot of page 0 in the page table, loaded. -/
theorem page0_load {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hn : 0 < n)
    (hb : (A.envAt k g st.data).base 12 = pt.ptr) (_hA : AtD k c D A P g st)
    (hP : PMem c g0 bl M u h pt pg n used cells g st.data) :
    (Sym.load 12 0 8).eval (A.envAt k g st.data) = pg 0 := by
  have h1 := loadR (E := A.envAt k g st.data) hb (hP.s.pages.ptr 0 hn)
  rw [h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **1076's step**: to page 0. -/
theorem c1076_step (hn : 0 < n) (hn' : n < 2 ^ 64) (h170 : g 170 = pt.ptr)
    (hA : AtD k c D c1076 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, j ≠ 163 → g' j = g j) ∧ g' 163 = pg 0 ∧
      AtD k c D c1081 (PMem c g0 bl M u h pt pg n used cells) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hb0 : (c1076.envAt k g st.data).base 0 = c.fr.base :=
    Env.base_eq (region0 (more := [(52, 32), (156, 16), (170, 8)]) rfl hA)
  have hlen := hP.s.pages.len
  rw [show memA c + 16#64 = c.fr.base + BitVec.ofNat 64 1512 from addr_add _ 1496 16] at hlen
  have hz : (SBool.cmp .eq .W64 (.load 0 1512 8) (.lit 0)).eval (c1076.envAt k g st.data) = decide (n = 0) :=
    eqS_eval (loadR hb0 hlen) rfl hn' (by decide)
  have hpg : gOf [(163, .load 12 0 8)] (c1076.envAt k g st.data) 163 = pg 0 :=
    (gOf_at rfl).trans (page0_load hn
      ((Env.base_eq (show (c1076.envAt k g st.data).regions[12]? = some (g 170, 8) from rfl)).trans h170) hA hP)
  have hoff : ∀ j, j ≠ 163 → gOf [(163, .load 12 0 8)] (c1076.envAt k g st.data) j = g j := fun j hj ↦ gOf_off (by
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
    rfl)
  refine At2.walk hp hA wk1076 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (of_decide_eq_true (hz.symm.trans hc.1)) (by omega), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      trivial⟩
  exact .done _ ⟨_, hoff, hpg, keep_edge he (A := c1076) (B := c1081) (mA := [(170, 8)]) (mB := [(163, 64)]) rfl rfl rfl
    rfl rfl rfl (σ := [(163, .load 12 0 8)]) (by decide) ok_puts.2.1 hM hA hm hpc
    (fun σ' hrt ↦ fresh_at he hl (A := c1076) (B := c1081) (mA := [(170, 8)]) rfl rfl hA (w := 163) (sz := 64) rfl rfl
      (fun q hq ↦ hoff _ (by revert q; decide)) (by decide) hrt (X := (pg 0, 2097152))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_page hn))))
      (show 64 ≤ 2097152 by decide) hpg)
    (al_win (E := c1081.envAt k (gOf [(163, .load 12 0 8)] (c1076.envAt k g st.data)) st'.data) (w := 163) (n := 64)
      rfl)⟩

/-- **1110's step**: to page 0 again. -/
theorem c1110_step (hn : 0 < n) (hn' : n < 2 ^ 64) (h170 : g 170 = pt.ptr)
    (hA : AtD k c D c1110 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, j ≠ 167 → g' j = g j) ∧ g' 167 = pg 0 ∧
      AtD k c D c1117 (PMem c g0 bl M u h pt pg n used cells) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hb0 : (c1110.envAt k g st.data).base 0 = c.fr.base :=
    Env.base_eq (region0 (more := [(52, 32), (156, 16), (170, 8)]) rfl hA)
  have hlen := hP.s.pages.len
  rw [show memA c + 16#64 = c.fr.base + BitVec.ofNat 64 1512 from addr_add _ 1496 16] at hlen
  have hz : (SBool.cmp .eq .W64 (.load 0 1512 8) (.lit 0)).eval (c1110.envAt k g st.data) = decide (n = 0) :=
    eqS_eval (loadR hb0 hlen) rfl hn' (by decide)
  have hpg : gOf [(167, .load 12 0 8)] (c1110.envAt k g st.data) 167 = pg 0 :=
    (gOf_at rfl).trans (page0_load hn
      ((Env.base_eq (show (c1110.envAt k g st.data).regions[12]? = some (g 170, 8) from rfl)).trans h170) hA hP)
  have hoff : ∀ j, j ≠ 167 → gOf [(167, .load 12 0 8)] (c1110.envAt k g st.data) j = g j := fun j hj ↦ gOf_off (by
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
    rfl)
  refine At2.walk hp hA wk1110 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (of_decide_eq_true (hz.symm.trans hc.1)) (by omega), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      trivial⟩
  exact .done _ ⟨_, hoff, hpg, keep_edge he (A := c1110) (B := c1117) (mA := [(170, 8)]) (mB := [(167, 64)]) rfl rfl rfl
    rfl rfl rfl (σ := [(167, .load 12 0 8)]) (by decide) ok_puts.2.2.2 hM hA hm hpc
    (fun σ' hrt ↦ fresh_at he hl (A := c1110) (B := c1117) (mA := [(170, 8)]) rfl rfl hA (w := 167) (sz := 64) rfl rfl
      (fun q hq ↦ hoff _ (by revert q; decide)) (by decide) hrt (X := (pg 0, 2097152))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_page hn))))
      (show 64 ≤ 2097152 by decide) hpg)
    (al_win (E := c1117.envAt k (gOf [(167, .load 12 0 8)] (c1110.envAt k g st.data)) st'.data) (w := 167) (n := 64)
      rfl)⟩

/-- **1104's step**: cell 1 is covered; the second word of the public input. -/
theorem c1104_step (hn : 0 < n) (hu : 2 ≤ used) (hu' : used < 2 ^ 64) (h170 : g 170 = pt.ptr)
    (hA : AtD k c D c1104 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, j < 164 ∨ 166 < j → g' j = g j) ∧
      AtD k c D c1110 (PMem c g0 bl M u h pt pg n used cells) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hb0 : (c1104.envAt k g st.data).base 0 = c.fr.base :=
    Env.base_eq (region0 (more := [(52, 32), (156, 16)]) rfl hA)
  have hz : (leS (.load 0 2232 8) (.lit 1)).eval (c1104.envAt k g st.data) = decide (used ≤ 1) :=
    leS_eval (loadR hb0 hP.s.used) rfl hu' (by decide)
  have hoff : ∀ j, j < 164 ∨ 166 < j →
      gOf [(164, .load 3 24 8), (165, .load 3 32 8), (166, .load 3 40 8)] (c1104.envAt k g st.data) j = g j :=
    fun j hj ↦ gOf_off (by
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (by omega), List.lookup_cons, beq_eq_false_iff_ne.mpr (by omega),
        List.lookup_cons, beq_eq_false_iff_ne.mpr (by omega)]
      rfl)
  refine At2.walk hp hA wk1104 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (of_decide_eq_true (hz.symm.trans hc.1)) (by omega), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      trivial⟩
  have hle := hP.s.pages.le
  exact .done _ ⟨_, hoff, keep_edge he (A := c1104) (B := c1110) (mA := [])
    (mB := [(170, 8)]) rfl rfl rfl rfl
    rfl rfl (σ := [(164, .load 3 24 8), (165, .load 3 32 8), (166, .load 3 40 8)]) (by decide) ok_puts.2.2.1 hM hA hm
    hpc
    (fun σ' hrt ↦ fresh_at he hl (A := c1104) (B := c1110) (mA := []) rfl rfl hA (w := 170) (sz := 8) rfl rfl
      (fun q hq ↦ hoff _ (by revert q; decide)) (by decide) hrt (X := (pt.ptr, 8 * pt.cap.toNat)) (by
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
        rw [vec_block hn hle]
        exact List.mem_singleton_self _) (by show 8 ≤ 8 * pt.cap.toNat; omega) ((hoff 170 (by decide)).trans h170))
    (al_win (E := c1110.envAt k (gOf [(164, .load 3 24 8), (165, .load 3 32 8), (166, .load 3 40 8)]
      (c1104.envAt k g st.data)) st'.data) (w := 170) (n := 8) rfl)⟩

omit hp hl in
/-- **An edge whose leaf writes cell `i0`** through page 0's window (region 12, ghost `w`): the public input's three
words at offset `o`. -/
theorem putCell_edge {A B : Cut2} {w : Nat} (hrsA : A.rs = rs2 ++ [(w, 64)]) (hrsB : B.rs = rs2) (hdA : A.dirty = lim0)
    (hdB : B.dirty = lim0) (hbA : A.bounds = frameAl) (hbB : B.bounds = frameAl) (haB : B.aliases = [])
    {S : SState} {i0 o : Nat} (hi0 : i0 < 2)
    (hk : edgeOk2 [] A B 12 S (lim0 ++ [(12, 32 * i0, 32 * i0 + 24), (12, 32 * i0 + 28, 32 * i0 + 29)]) = true ∧
      writesWithin S (limF ++ [(12, 32 * i0, 32 * i0 + 24), (12, 32 * i0 + 28, 32 * i0 + 29)]) = true)
    (hwr : (∀ i < 8, findWrite 12 (32 * i0 + i) S.mem = some (.load 3 o 8, i)) ∧
      (∀ i < 8, findWrite 12 (32 * i0 + 8 + i) S.mem = some (.load 3 (o + 8) 8, i)) ∧
      (∀ i < 8, findWrite 12 (32 * i0 + 16 + i) S.mem = some (.load 3 (o + 16) 8, i)) ∧
      ∀ i < 1, findWrite 12 (32 * i0 + 28 + i) S.mem = some (.lit 2, i))
    (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) (hn : 0 < n) (hu : cells i0 = Cell.unwritten)
    {v : E} (hv : PubAt c v o) (ho : o + 24 ≤ 48) (hw : g w = pg 0)
    (hA : AtD k c D A (PMem c g0 bl M u h pt pg n used cells) g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) :
    AtD k c D B (PMem c g0 bl M u h pt pg n used (putC cells i0 v)) (gOf [] (A.envAt k g st.data)) st' := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hrs : A.rs = baseRs ++ [(52, 32), (156, 16), (w, 64)] := hrsA.trans (List.append_assoc _ _ _)
  have hreg : (A.envAt k g st.data).regions[12]? = some (pg 0, 64) := by
    show (A.regions g)[12]? = _
    rw [Cut.regions_get, hrsA, ← hw]
    rfl
  have hreg3 : (A.envAt k g st.data).base 3 = c.pub := by
    rw [Env.base_eq (show (A.envAt k g st.data).regions[3]? = some (g Reg64.r8.idx, 48) by
      show (A.regions g)[3]? = _
      rw [Cut.regions_get, hrsA]
      rfl)]
    exact hA.fixed.regs .r8
  have hmem0 : (pg 0, 2097152) ∈ memBlk pt pg n h u ++ bl :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_page hn)))
  obtain ⟨σ', hrt⟩ := hP.rt
  -- the windows
  have hlim : ∀ a, InLim (A.envAt k g st.data) [(12, 32 * i0, 32 * i0 + 24), (12, 32 * i0 + 28, 32 * i0 + 29)] a →
      InRange (pg 0 + BitVec.ofNat 64 (32 * i0)) 24 a ∨ InRange (pg 0 + BitVec.ofNat 64 (32 * i0 + 28)) 1 a :=
    fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      have hnw : (pg 0).toNat + 2097152 ≤ 2 ^ 64 := (hrt.handed _ hmem0).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb))
        dsimp only at h1 h2
        obtain ⟨j, hj, rfl⟩ := addr_of_range (b := pg 0) (a := a) (n := 64) (by omega) (by omega)
        rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
        first
        | left
          rw [show pg 0 + BitVec.ofNat 64 j = pg 0 + BitVec.ofNat 64 (32 * i0) + BitVec.ofNat 64 (j - 32 * i0) by
            rw [addr_add, show 32 * i0 + (j - 32 * i0) = j by omega]]
          exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
        | right
          rw [show pg 0 + BitVec.ofNat 64 j = pg 0 + BitVec.ofNat 64 (32 * i0 + 28) +
              BitVec.ofNat 64 (j - (32 * i0 + 28)) by
            rw [addr_add, show 32 * i0 + 28 + (j - (32 * i0 + 28)) = j by omega]]
          exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
  have hP0 : ∀ a, InLim (A.envAt k g st.data) [(12, 32 * i0, 32 * i0 + 24), (12, 32 * i0 + 28, 32 * i0 + 29)] a →
      InRange (pg 0) 2097152 a := fun a ha ↦ (hlim a ha).elim
    (fun h ↦ ProverX64V3Clmul.Hints.inRange_sub (by omega) h) fun h ↦ ProverX64V3Clmul.Hints.inRange_sub (by omega) h
  have hwl : WinIn (A.envAt k g st.data) (memBlk pt pg n h u ++ bl)
      [(12, 32 * i0, 32 * i0 + 24), (12, 32 * i0 + 28, 32 * i0 + 29)] := fun q hq b sz hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb))
      exact ⟨by dsimp only; omega, _, hmem0, 0, (BitVec.add_zero _).symm, show 0 + 64 ≤ 2097152 by decide⟩
  obtain ⟨h1, h2, h3⟩ := mem_edge he hrsA (hrsB.trans (List.append_nil _).symm) hdA hdB hbA hbB (σ := []) (by decide)
    hk.1 hk.2 hA hP.toPAft hm hpc hwl
    (fun hs ↦ hM _ _ (fun a ha ↦ hs a (ha.mono fun _ hX ↦ List.mem_append_right _ hX) fun hin ↦
      held_off_fresh hrt hmem0 (fun Y hY ↦ ⟨List.mem_append_right _ hY, fun e ↦ (List.nodup_append.mp hP.nd).2.2 _
        (List.mem_append_left _ (List.mem_append_right _ (mem_page hn))) Y hY e⟩) ha (hP0 a hin)) hP.mem)
    (fun _ _ ↦ fresh2_none (by rw [hrsB]; decide)) (fun q hq ↦ by rw [haB] at hq; cases hq)
  -- the words written
  have hpub : ∀ {o' x : Nat}, o' + 8 ≤ 48 → WordAt c.m0.dmem (c.pub + BitVec.ofNat 64 o') 8 x →
      (Sym.load 3 o' 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 x := fun {o' x} hle hx ↦
    loadR hreg3 (word_same hx fun i hi ↦ by
      rw [addr_add]
      exact area_sameD he hrs hdA hA he.pub (by omega) (hD _ _ he.pub _ (by omega)))
  have wr : ∀ {o' o1 x : Nat}, 32 * i0 + 24 ≤ 64 → o' + 8 ≤ 64 → o1 + 8 ≤ 48 →
      WordAt c.m0.dmem (c.pub + BitVec.ofNat 64 o1) 8 x →
      (∀ i < 8, findWrite 12 (o' + i) S.mem = some (.load 3 o1 8, i)) →
      WordAt st'.data.dmem (pg 0 + BitVec.ofNat 64 o') 8 x := fun {o' o1 x} _ h1 h2 hx hf ↦ by
    have hlt := word_lt hx
    have hb := wordAt_bytes (d := st'.data.dmem) (a := pg 0 + BitVec.ofNat 64 o')
      (x := (Sym.load 3 o1 8).eval (A.envAt k g st.data)) (n := 8) (BitVec.isLt _) fun j hj ↦ by
        rw [addr_add]
        exact write_var_byte hm hreg h1 hf hj
    rwa [hpub h2 hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hb
  have w28 : WordAt st'.data.dmem (pg 0 + BitVec.ofNat 64 (32 * i0 + 28)) 1 2 :=
    wordAt_bytes (d := st'.data.dmem) (a := pg 0 + BitVec.ofNat 64 (32 * i0 + 28))
      (x := (Sym.lit 2).eval (A.envAt k g st.data)) (n := 1) (by show (BitVec.ofNat 64 2).toNat < _; decide)
      fun j hj ↦ by
        rw [addr_add]
        exact write_var_byte hm hreg (by omega) hwr.2.2.2 hj
  have hQ := putCell_mem hP h1.p h2 hi0 hn hu
    (fun a ha hn1 hn2 ↦ h3 a ha fun hin ↦ (hlim a hin).elim hn1 hn2)
    (wr (by omega) (by omega) (by omega) hv.c0 hwr.1) (wr (by omega) (by omega) (by omega) hv.c1 hwr.2.1)
    (wr (by omega) (by omega) (by omega) hv.c2 hwr.2.2.1) w28
  exact { h1 with p := hQ }

omit hp he hl hM in
/-- The state byte of an unwritten cell of page 0, loaded. -/
theorem state_load {A : Cut2} {i0 : Nat} (hi0 : i0 < 2) (hb : (A.envAt k g st.data).base 12 = pg 0) (hn : 0 < n)
    (hu : cells i0 = Cell.unwritten) (hP : PMem c g0 bl M u h pt pg n used cells g st.data) :
    (Sym.load 12 (32 * i0 + 28) 1).eval (A.envAt k g st.data) = 0#64 := by
  have h1 := (hP.s.pages.cell i0 (by show i0 < 65536 * n; omega)).state
  have e1 : i0 / 65536 = 0 := by omega
  have e2 : i0 % 65536 = i0 := by omega
  rw [hu, show cellAddr pg i0 = pg 0 + BitVec.ofNat 64 (32 * i0) by
      show pg (i0 / 65536) + BitVec.ofNat 64 (32 * (i0 % 65536)) = _
      rw [e1, e2],
    show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, addr_add] at h1
  exact loadR (E := A.envAt k g st.data) hb h1

variable (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i))
include hD

omit hl in
/-- **1081's step**: cell 0 written. -/
theorem c1081_step (hn : 0 < n) (hu : cells 0 = Cell.unwritten) {v : E} (hv : PubAt c v 0) (h163 : g 163 = pg 0)
    (hA : AtD k c D c1081 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧
      AtD k c D c1104 (PMem c g0 bl M u h pt pg n used (putC cells 0 v)) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hb : (c1081.envAt k g st.data).base 12 = pg 0 :=
    (Env.base_eq (show (c1081.envAt k g st.data).regions[12]? = some (g 163, 64) from rfl)).trans h163
  have hl0 := state_load (A := c1081) (i0 := 0) (by decide) hb hn hu hP
  have n1 : (nwS 28).eval (c1081.envAt k g st.data) = true := nwS_eval hl0
  have n2 : (lkS 163 28).eval (c1081.envAt k g st.data) = false := lkS_eval hl0
  refine At2.walk hp hA wk1081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (n2.symm.trans hc.1) (by decide), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.2.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.2.2.1) (by decide), trivial⟩
  exact .done _ ⟨_, fun _ ↦ rfl, putCell_edge he hM (A := c1081) (B := c1104) (w := 163) rfl rfl rfl rfl rfl rfl
    rfl (i0 := 0) (o := 0) (by decide) ok_cell.1 mem_c1081 hD hn hu hv (by decide) h163 hA hm hpc⟩

omit hl in
/-- **1117's step**: cell 1 written. -/
theorem c1117_step (hn : 0 < n) (hu : cells 1 = Cell.unwritten) {v : E} (hv : PubAt c v 24) (h167 : g 167 = pg 0)
    (hA : AtD k c D c1117 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧
      AtD k c D c1137 (PMem c g0 bl M u h pt pg n used (putC cells 1 v)) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  have hb : (c1117.envAt k g st.data).base 12 = pg 0 :=
    (Env.base_eq (show (c1117.envAt k g st.data).regions[12]? = some (g 167, 64) from rfl)).trans h167
  have hl0 := state_load (A := c1117) (i0 := 1) (by decide) hb hn hu hP
  have n1 : (nwS 60).eval (c1117.envAt k g st.data) = true := nwS_eval hl0
  have n2 : (lkS 167 60).eval (c1117.envAt k g st.data) = false := lkS_eval hl0
  refine At2.walk hp hA wk1117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (n2.symm.trans hc.1) (by decide), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.2.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (n1.symm.trans hc.2.2.2.2.1) (by decide), trivial⟩
  exact .done _ ⟨_, fun _ ↦ rfl, putCell_edge he hM (A := c1117) (B := c1137) (w := 167) rfl rfl rfl rfl rfl rfl
    rfl (i0 := 1) (o := 24) (by decide) ok_cell.2 mem_c1117 hD hn hu hv (by decide) h167 hA hm hpc⟩

/-- **1074 to 1137**: the public input in cells 0 and 1. -/
theorem puts_run (hn : 0 < n) (hn' : n < 2 ^ 64) (hu : 2 ≤ used) (hu' : used < 2 ^ 64) (h170 : g 170 = pt.ptr)
    {v0 v1 : E} (hv0 : PubAt c v0 0) (hv1 : PubAt c v1 24)
    (hA : AtD k c D c1074 (PMem c g0 bl M u h pt pg n used fun _ ↦ Cell.unwritten) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j < 163, g' j = g j) ∧
      AtD k c D c1137 (PMem c g0 bl M u h pt pg n used (putC (putC (fun _ ↦ Cell.unwritten) 0 v0) 1 v1)) g' st')
      st := by
  refine (c1074_step hp he hl hM hn hu hu' h170 hA).bind fun s1 ⟨g1, k1, h1⟩ ↦ ?_
  refine (c1076_step hp he hl hM hn hn' ((k1 _).trans h170) h1).bind fun s2 ⟨g2, k2, p2, h2⟩ ↦ ?_
  refine (c1081_step hp he hM hD hn rfl hv0 p2 h2).bind fun s3 ⟨g3, k3, h3⟩ ↦ ?_
  have e3 : g3 170 = pt.ptr := (k3 _).trans ((k2 _ (by decide)).trans ((k1 _).trans h170))
  refine (c1104_step hp he hl hM hn hu hu' e3 h3).bind fun s4 ⟨g4, k4, h4⟩ ↦ ?_
  refine (c1110_step hp he hl hM hn hn' ((k4 _ (by decide)).trans e3) h4).bind fun s5 ⟨g5, k5, p5, h5⟩ ↦ ?_
  refine (c1117_step hp he hM hD hn rfl hv1 p5 h5).mono fun s6 ⟨g6, k6, h6⟩ ↦ ?_
  exact ⟨g6, fun j hj ↦ (k6 j).trans ((k5 j (by omega)).trans ((k4 j (by omega)).trans ((k3 j).trans
    ((k2 j (by omega)).trans (k1 j))))), h6⟩

#guard_axioms puts_run

end

end

end ProverX64V3Clmul.Execute.ExecOnce
