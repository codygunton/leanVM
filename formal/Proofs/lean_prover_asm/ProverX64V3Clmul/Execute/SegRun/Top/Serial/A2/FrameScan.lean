module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.FrameDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabCell
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the scan of the middle segments' first frames

- `Twin`: the scan's three cuts, with or without cursors;
- `F_step` (1782, 1826): a bound; `C_step` (1803, 1847): a cell; `P_step` (1810, 1854): its page; a touched cell frees
  the bounds' block and drops the prediction;
- `frames_walk`: the scan, to 1862 with every middle frame untouched, or to 1545 with one that is not.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell CellState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg low touched)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemHdrs)
open ProverX64V3Clmul.Execute.SegRun (cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (cond_used cond_state eq32_apply)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of off32 ult64)

/-- **The scan's cuts**, with cursors or without. -/
@[expose] public def Twin (F C P : Cut2) : Prop := F = fs ∧ C = fc ∧ P = fp ∨ F = fs' ∧ C = fc' ∧ P = fp'

public section

variable [Host] {X : Px a2Fx} {nb : List Region} {g : Nat → BitVec 64} {st st' : MachineState} {mm : Mem GPow}
  {hd : MemHdrs} {R : MachineState → Prop} {i c s n : Nat} {b : BitVec 64} {p : Prediction Arg} {d : DataMem}
  {A F C P : Cut2} {Q : (Nat → BitVec 64) → DataMem → Prop} {S : SState} {ws0 : List (Nat × Nat)}

/-! ## A bound done -/

/-- **To the scan's end** (1862), past the last middle bound. -/
theorem leaf_E (hX : X.Ok) (B : BdN X s n) (hA : X.At A nb Q g st) (hA0 : A.rs = baseRs ++ ws0)
    (hQ : FsQ b n s p mm hd i g st.data.dmem) (hi : i < s) (hdn : BdDone p mm n s (i + 1))
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hc : lbS.eval (A.envAt X.c.k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (X.c.k + 1862)) (hok : edgeOk2 [] A rs0 13 S [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A rs0) = true)
    (kE : BdDone p mm n s s → ∀ g' st', X.At rs0 nb (RsQ b n s p mm) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st' := by
  obtain ⟨hO, h299, -, -, -, h302⟩ := hQ
  have h := of_decide_eq_true ((last_bd (E := A.envAt X.c.k g st.data) h299 hO.2.1 hO.2.2.1 (by omega) B.lt
      hi).symm.trans hc)
  rw [h] at hdn
  exact kE hdn _ _ (Px.nextRo (B := rs0) (ws := []) (ro := []) (bd := []) hX hA hA0 rfl rfl
    (fun q hq ↦ absurd hq (Nat.not_lt_zero q)) (fun q hq ↦ absurd hq (Nat.not_lt_zero q)) rfl hm hpc (by decide) hok hcv
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    ⟨hO, h302⟩)

/-- **To the next middle bound.** -/
theorem leaf_N (hT : Twin F C P) (hX : X.Ok) (B : BdN X s n) (hnb : (b, 8 * (s + 1)) ∈ nb) (hA : X.At A nb Q g st)
    (hA0 : A.rs = baseRs ++ ws0) (hQ : FsQ b n s p mm hd i g st.data.dmem) (hi : i < s) (hdn : BdDone p mm n s (i + 1))
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hc : lbS.eval (A.envAt X.c.k g st.data) = false)
    (hpc : st'.pc = Host.addrOf (X.c.k + F.i)) (hok : edgeOk2 σFs1 A F 13 S [] = true)
    (hcv : (A.dirty ++ []).all (covered σFs1 [] A F) = true)
    (kN : i + 1 < s → ∀ g' st', X.At F nb (FrQ b n s p mm hd (i + 1)) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st' := by
  obtain ⟨-, -, ⟨σ, hS⟩, -⟩ := hA.p
  obtain ⟨hO, h299, h303, h300, h301, h302⟩ := hQ
  have h := of_decide_eq_false ((last_bd (E := A.envAt X.c.k g st.data) h299 hO.2.1 hO.2.2.1 (by omega) B.lt
      hi).symm.trans hc)
  have g299 : gOf σFs1 (A.envAt X.c.k g st.data) 299 = b + BitVec.ofNat 64 (8 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 299) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h299, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have hQ' : FrQ b n s p mm hd (i + 1) (gOf σFs1 (A.envAt X.c.k g st.data)) st.data.dmem :=
    ⟨⟨hO, g299, g299, h300, h301, h302⟩, hdn⟩
  have hW := (bl_win hX hS hnb (i := i + 1) (m := 1) (by decide) (by omega)).1
  refine kN (by omega) (gOf σFs1 (A.envAt X.c.k g st.data)) st' ?_
  rcases hT with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  all_goals
    refine Px.nextRo (ws := [(303, 8)]) (ro := [13]) (bd := []) hX hA hA0 rfl rfl (by decide) (by decide) rfl hm hpc
      (by decide) hok hcv (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) hQ'
    · obtain rfl := List.mem_singleton.mp hq
      show Win X.c st.data.dmem (gOf σFs1 (A.envAt X.c.k g st.data) 299) 8
      rw [g299]
      exact hW
    · obtain rfl := List.mem_singleton.mp hq
      rw [Env.base_eq (r := 13) (n := 8) (show (Cut.regions _ _)[13]? = _ from rfl)]
      exact (BitVec.add_zero _).symm

/-! ## A bound (1782, 1826) -/

/-- To a cell. -/
theorem to_C (hT : Twin F C P) (hX : X.Ok) (hA : X.At A nb Q g st) (hA0 : A.rs = baseRs ++ ws0)
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + C.i)) {σs : List (Nat × Sym)}
    (hσ : σFree a2Fx σs = true) (hok : edgeOk2 σs A C 13 S [] = true)
    (hcv : (A.dirty ++ []).all (covered σs [] A C) = true)
    (hQ : FcQ b n s p mm hd i c (gOf σs (A.envAt X.c.k g st.data)) st.data.dmem) :
    X.At C nb (FcQ b n s p mm hd i c) (gOf σs (A.envAt X.c.k g st.data)) st' := by
  rcases hT with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  all_goals
    exact Px.nextRo (ws := []) (ro := []) (bd := []) hX hA hA0 rfl rfl (fun q hq ↦ absurd hq (Nat.not_lt_zero q))
      (fun q hq ↦ absurd hq (Nat.not_lt_zero q)) rfl hm hpc hσ hok hcv (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) hQ

/-- **A middle bound** (1782, 1826): nothing of its frame at or above `LOW`, or its first cell. -/
theorem F_step (hT : Twin F C P) (hX : X.Ok) (N : FrN X p n) (B : BdN X s n) (hnb : (b, 8 * (s + 1)) ∈ nb) (hi : i < s)
    (hA : X.At F nb (FrQ b n s p mm hd i) g st)
    (kE : BdDone p mm n s s → ∀ g' st', X.At rs0 nb (RsQ b n s p mm) g' st' → Eventually (step1 Host.exe) R st')
    (kN : i + 1 < s → ∀ g' st', X.At F nb (FrQ b n s p mm hd (i + 1)) g' st' → Eventually (step1 Host.exe) R st')
    (kC : ∀ c g' st', X.At C nb (FcQ b n s p mm hd i c) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, hQ, hdn⟩ := hA.p
  have hrs : F.rs = baseRs ++ [(303, 8)] := by rcases hT with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl
  have hb : (F.envAt X.c.k g st.data).base 13 = g 303 := by
    rcases hT with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> exact Env.base_eq (n := 8) (show (Cut.regions _ _)[13]? = _ from rfl)
  have E := frE_of N B hgs hi hQ.1 hQ.2.2.1 (E := F.envAt X.c.k g st.data) rfl rfl hb
  have empty : (SBool.not (.cmp .ult .W32 mxS feS)).eval (F.envAt X.c.k g st.data) = true → BdDone p mm n s (i + 1) :=
    fun h ↦ hdn.succ fun c h1 h2 ↦ by
      have h' := E.none.symm.trans h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
      omega
  have cell : ∀ {U : SState} {st' : MachineState}, Match (F.envAt X.c.k g st.data) U st'.data →
      (SBool.not (.cmp .ult .W32 mxS feS)).eval (F.envAt X.c.k g st.data) = false → st'.pc = Host.addrOf (X.c.k + C.i) →
      edgeOk2 σFs2 F C 13 U [] = true → (F.dirty ++ []).all (covered σFs2 [] F C) = true →
      Eventually (step1 Host.exe) R st' := fun hm hc hpc hok hcv ↦ by
    have h' := E.none.symm.trans hc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h'
    exact kC _ _ _ (to_C hT hX hA hrs hm hpc (σs := σFs2) (by decide) hok hcv
      ⟨⟨hQ, hdn⟩, E.cell, E.left h', h', le_refl _, fun x h1 h2 ↦ absurd h2 (Nat.not_lt.mpr h1)⟩)
  rcases id hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact At2.walkB hX.placed hA wFs ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ leaf_E hX B hA hrs hQ hi (empty hc.2.1) hm hc.1 hpc ok_Fs.1 ok_Fs.2.1 kE,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_N hT hX B hnb hA hrs hQ hi (empty hc.2.1) hm hc.1 hpc ok_Fs.2.2.1 ok_Fs.2.2.2.1 kN,
        fun st' ⟨hm, hc, hpc⟩ ↦ cell hm hc.1 hpc ok_Fs.2.2.2.2.1 ok_Fs.2.2.2.2.2, trivial⟩
  · exact At2.walkB hX.placed hA wFs' ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ leaf_E hX B hA hrs hQ hi (empty hc.2.1) hm hc.1 hpc ok_Fs'.1 ok_Fs'.2.1 kE,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_N hT hX B hnb hA hrs hQ hi (empty hc.2.1) hm hc.1 hpc ok_Fs'.2.2.1 ok_Fs'.2.2.2.1 kN,
        fun st' ⟨hm, hc, hpc⟩ ↦ cell hm hc.1 hpc ok_Fs'.2.2.2.2.1 ok_Fs'.2.2.2.2.2, trivial⟩

/-! ## A cell (1803, 1847) -/

/-- **An untouched cell done**: the next cell, or the bound's end. -/
theorem cell_done (hQ : FcQ b n s p mm hd i c g d) (hc : touched (mm.cells c) = false)
    (h32 : (p.start (bd n s i)).fp + p.stride < 2 ^ 32) {E : Env} (hv : E.vars = g) {q : Bool}
    (hq : (SBool.cmp .eq .W32 (.bin .sub .W32 (.var 305) (.lit 1)) (.lit 0)).eval E = q) :
    (q = true → BdDone p mm n s (i + 1)) ∧ (q = false → FcQ b n s p mm hd i (c + 1) (gOf σFc2 E) d) := by
  obtain ⟨⟨hF, hdn⟩, h304, h305, hlt, hmx, hdone⟩ := hQ
  have e : (Sym.bin .sub .W32 (.var 305) (.lit 1)).eval E =
      BitVec.ofNat 64 ((p.start (bd n s i)).fp + p.stride - (c + 1)) := by
    show BinOp.apply .sub .W32 (E.vars 305) (BitVec.ofNat 64 1) = _
    rw [hv, h305, sub32_eq (by omega) (by omega)]
    rfl
  have hq' : (SBool.cmp .eq .W32 (.bin .sub .W32 (.var 305) (.lit 1)) (.lit 0)).eval E =
      decide ((p.start (bd n s i)).fp + p.stride - (c + 1) = 0) := by
    show CmpOp.apply .eq .W32 (Sym.eval E _) (BitVec.ofNat 64 0) = _
    rw [e, eq32_apply (by omega) (by norm_num)]
  have hall : ∀ x, max (p.start (bd n s i)).fp low ≤ x → x < c + 1 → touched (mm.cells x) = false := fun x h1 h2 ↦ by
    rcases Nat.lt_or_ge x c with h | h
    · exact hdone x h1 h
    · rw [show x = c by omega]
      exact hc
  constructor
  · intro h
    have h' := of_decide_eq_true (hq'.symm.trans (hq.trans h))
    exact hdn.succ fun x h1 h2 ↦ hall x h1 (by omega)
  · intro h
    have h' := of_decide_eq_false (hq'.symm.trans (hq.trans h))
    refine ⟨⟨?_, hdn⟩, ?_, e, by omega, by omega, hall⟩
    · subst hv
      exact hF
    · show BinOp.apply .add .W64 (E.vars 304) (BitVec.ofNat 64 1) = _
      rw [hv, h304, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]

omit [Host] in
/-- A cell's page. -/
theorem shr16_64 {a : Nat} (ha : a < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      pageCells]
  norm_num
  omega

/-- The cell's address in ghost 308, which 1803 and 1847 do not read. -/
theorem set308 (hT : Twin F C P) (hA : X.At C nb (FcQ b n s p mm hd i c) g st) (x : BitVec 64) :
    X.At C nb (fun g d ↦ FcQ b n s p mm hd i c g d ∧ g 308 = x) (setG g 308 x) st := by
  obtain ⟨hgs, hdf, hS, hQ⟩ := hA.p
  have hp : X.In nb (fun g d ↦ FcQ b n s p mm hd i c g d ∧ g 308 = x) (setG g 308 x) st.data :=
    ⟨fun j hj ↦ (setG_ne fun e ↦ by rw [e] at hj; exact absurd hj (by decide)).trans (hgs j hj), hdf, hS, hQ, setG_eq⟩
  rcases hT with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  all_goals
    exact { At2.vars (p := fun j ↦ j == 308) (g' := setG g 308 x) (P := fun _ _ ↦ True) { hA with p := trivial }
        (by decide +kernel) (by decide) (fun j hj ↦ setG_ne (by simpa using hj)) (by decide +kernel) rfl trivial with
      p := hp }

/-- **A cell of a middle bound's frame** (1803, 1847): untouched past the cells' count, or its page. -/
theorem C_step (hT : Twin F C P) (hX : X.Ok) (M : MemL X mm hd) (hcl : mm.Clean) (N : FrN X p n) (B : BdN X s n)
    (hnb : (b, 8 * (s + 1)) ∈ nb) (hi : i < s) (hA : X.At C nb (FcQ b n s p mm hd i c) g st)
    (kE : BdDone p mm n s s → ∀ g' st', X.At rs0 nb (RsQ b n s p mm) g' st' → Eventually (step1 Host.exe) R st')
    (kN : i + 1 < s → ∀ g' st', X.At F nb (FrQ b n s p mm hd (i + 1)) g' st' → Eventually (step1 Host.exe) R st')
    (kC : ∀ g' st', X.At C nb (FcQ b n s p mm hd i (c + 1)) g' st' → Eventually (step1 Host.exe) R st')
    (kP : ∀ g' st', X.At P nb (FpQ b n s p mm hd i c) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  replace hA := set308 hT hA (cellAddr hd.pg c)
  generalize setG g 308 (cellAddr hd.pg c) = g at hA
  obtain ⟨-, -, ⟨σ, hS⟩, hQ, h308⟩ := hA.p
  have hF := hQ.1.1
  obtain ⟨hO, -, -, h300, h301, h302⟩ := id hF
  obtain ⟨-, h304, -, hlt, -⟩ := id hQ
  have hfit : (p.start (bd n s i)).fp + p.stride < 2 ^ 32 := N.end32 B hi
  have hrs : C.rs = baseRs ++ [] := by rcases hT with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  have hu := Merge.wordAt8_lt M.used
  have used : ∀ {q : Bool}, (SBool.or (.cmp .ult .W64 (.var 300) (.var 304)) (.cmp .eq .W64 (.var 300) (.var 304))).eval
      (C.envAt X.c.k g st.data) = q → (mm.used ≤ c ↔ q = true) := fun h ↦
    cond_used (k := .var 304) (show (Sym.var 300).eval (C.envAt X.c.k g st.data) = _ from h300) h304 hu (by omega) h
  have past : (SBool.or (.cmp .ult .W64 (.var 300) (.var 304)) (.cmp .eq .W64 (.var 300) (.var 304))).eval
      (C.envAt X.c.k g st.data) = true → touched (mm.cells c) = false := fun h ↦ by
    rw [hcl c ((used h).mpr rfl)]
    rfl
  have below : (SBool.or (.cmp .ult .W64 (.var 300) (.var 304)) (.cmp .eq .W64 (.var 300) (.var 304))).eval
      (C.envAt X.c.k g st.data) = false → c < mm.used ∧ c / pageCells < mm.pages := fun h ↦ by
    have h1 : c < mm.used := Nat.lt_of_not_le fun h' ↦ absurd ((used h).mp h') (by decide)
    exact ⟨h1, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le h1 M.usedLe)⟩
  have hshr : (Sym.bin .shr .W64 (.var 304) (.lit 16)).eval (C.envAt X.c.k g st.data) = BitVec.ofNat 64 (c / pageCells) := by
    show BinOp.apply .shr .W64 (g 304) (BitVec.ofNat 64 16) = _
    rw [h304, shr16_64 (by omega)]
  have page : c / pageCells < mm.pages →
      (SBool.not (.cmp .ult .W64 (.bin .shr .W64 (.var 304) (.lit 16)) (.var 302))).eval (C.envAt X.c.k g st.data) = false :=
    fun h ↦ by
      show (!CmpOp.apply .ult .W64 (Sym.eval _ _) (g 302)) = _
      rw [hshr, h302, ult64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (Merge.wordAt8_lt M.pages.len),
          decide_eq_true h]
      rfl
  have done : ∀ {q : Bool}, touched (mm.cells c) = false → (SBool.cmp .eq .W32 (.bin .sub .W32 (.var 305) (.lit 1))
      (.lit 0)).eval (C.envAt X.c.k g st.data) = q → (q = true → BdDone p mm n s (i + 1)) ∧
        (q = false → FcQ b n s p mm hd i (c + 1) (gOf σFc2 (C.envAt X.c.k g st.data)) st.data.dmem) := fun h hq ↦
    cell_done (E := C.envAt X.c.k g st.data) hQ h hfit rfl hq
  have toP : ∀ {U : SState} {st' : MachineState}, Match (C.envAt X.c.k g st.data) U st'.data →
      (SBool.or (.cmp .ult .W64 (.var 300) (.var 304)) (.cmp .eq .W64 (.var 300) (.var 304))).eval
        (C.envAt X.c.k g st.data) = false → st'.pc = Host.addrOf (X.c.k + P.i) →
      edgeOk2 σFc4 C P 13 U [] = true → (C.dirty ++ []).all (covered σFc4 [] C P) = true →
      Eventually (step1 Host.exe) R st' := fun {U st'} hm hc hpc hok hcv ↦ by
    obtain ⟨hlt', hpg⟩ := below hc
    obtain ⟨hw, hwin⟩ := M.slot hX hS hpg
    obtain ⟨-, hcw⟩ := M.cell hX hS hlt'
    have hd' : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes hok))
    have g307 : gOf σFc4 (C.envAt X.c.k g st.data) 307 = hd.pt.ptr + BitVec.ofNat 64 (8 * (c / pageCells)) := by
      show BinOp.apply .add .W64 (g 301) (BinOp.apply .mul .W64
        ((Sym.bin .shr .W64 (.var 304) (.lit 16)).eval (C.envAt X.c.k g st.data)) (BitVec.ofNat 64 8)) = _
      rw [hshr, mul8_of rfl, ProverX64V3Clmul.Trace.add_apply, h301]
    have hQ' : FpQ b n s p mm hd i c (gOf σFc4 (C.envAt X.c.k g st.data)) st.data.dmem := ⟨hQ, hlt', h308⟩
    refine kP (gOf σFc4 (C.envAt X.c.k g st.data)) st' ?_
    rcases hT with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    all_goals
      refine Px.nextRo (ws := [(307, 8), (308, 32)]) (ro := [13, 14]) (bd := []) hX hA hrs rfl rfl (by decide) (by decide)
        rfl hm hpc (by decide) hok hcv (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) hQ'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · show Win X.c st.data.dmem (gOf σFc4 _ 307) 8
          rw [g307]
          exact hwin
        · show Win X.c st.data.dmem (g 308) 32
          rw [h308]
          exact hcw
      · change q ∈ [_, _] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [Env.base_eq (r := 13) (n := 8) (show (Cut.regions _ _)[13]? = _ from rfl)]
          exact (BitVec.add_zero _).symm
        · rw [Env.base_eq (r := 14) (n := 32) (show (Cut.regions _ _)[14]? = _ from rfl)]
          have hw' : WordAt st'.data.dmem (hd.pt.ptr + BitVec.ofNat 64 (8 * (c / pageCells)) + BitVec.ofNat 64 0) 8
              (hd.pg (c / pageCells)).toNat := by
            rw [hd', BitVec.add_zero]
            exact hw
          show BinOp.apply .add .W64 ((Sym.load 13 0 8).eval (Cut.envAt _ _ _ _))
            (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (g 304)) (BitVec.ofNat 64 5)) = g 308 + BitVec.ofInt 64 0
          rw [load_of ((Env.base_eq (r := 13) (n := 8) (show (Cut.regions _ _)[13]? = _ from rfl)).trans g307) hw',
              h304, off32,
            ProverX64V3Clmul.Trace.ofNat_toNat', ProverX64V3Clmul.Trace.add_apply, h308]
          exact (BitVec.add_zero _).symm
  rcases id hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact At2.walkC hX.placed hA (by decide +kernel) wFc
      ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun hc ↦ absurd (hc.1.symm.trans (page (below hc.2.1).2))
          (by decide),
        fun _ ↦ trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ leaf_E hX B hA hrs hF hi ((done (past hc.2.2.1) hc.2.1).1 rfl) hm hc.1 hpc ok_Fc.1
          ok_Fc.2.1 kE,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_N hT hX B hnb hA hrs hF hi ((done (past hc.2.2.1) hc.2.1).1 rfl) hm hc.1 hpc
          ok_Fc.2.2.1 ok_Fc.2.2.2.1 kN,
        fun st' ⟨hm, hc, hpc⟩ ↦ kC _ _ (to_C hT hX hA hrs hm hpc (σs := σFc2) (by decide) ok_Fc.2.2.2.2.1 ok_Fc.2.2.2.2.2.1
          ((done (past hc.2.1) hc.1).2 rfl)),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans (page (below hc.2.1).2)) (by decide),
        fun st' ⟨hm, hc, hpc⟩ ↦ toP hm hc.2.1 hpc ok_Fc.2.2.2.2.2.2.1 ok_Fc.2.2.2.2.2.2.2, trivial⟩
  · exact At2.walkC hX.placed hA (by decide +kernel) wFc'
      ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun hc ↦ absurd (hc.1.symm.trans (page (below hc.2.1).2))
          (by decide),
        fun _ ↦ trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ leaf_E hX B hA hrs hF hi ((done (past hc.2.2.1) hc.2.1).1 rfl) hm hc.1 hpc ok_Fc'.1
          ok_Fc'.2.1 kE,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_N hT hX B hnb hA hrs hF hi ((done (past hc.2.2.1) hc.2.1).1 rfl) hm hc.1 hpc
          ok_Fc'.2.2.1 ok_Fc'.2.2.2.1 kN,
        fun st' ⟨hm, hc, hpc⟩ ↦ kC _ _ (to_C hT hX hA hrs hm hpc (σs := σFc2) (by decide) ok_Fc'.2.2.2.2.1
          ok_Fc'.2.2.2.2.2.1 ((done (past hc.2.1) hc.1).2 rfl)),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans (page (below hc.2.1).2)) (by decide),
        fun st' ⟨hm, hc, hpc⟩ ↦ toP hm hc.2.1 hpc ok_Fc'.2.2.2.2.2.2.1 ok_Fc'.2.2.2.2.2.2.2, trivial⟩

/-! ## A cell's page (1810, 1854) -/

/-- **The cell** (1810, 1854): its state and count, both zero or a failure. -/
theorem P_step (hT : Twin F C P) (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (M : MemL X mm hd)
    (N : FrN X p n) (B : BdN X s n) (hi : i < s) (hi1 : 1 ≤ i)
    (hA : X.At P [(b, 8 * (s + 1))] (FpQ b n s p mm hd i c) g st)
    (kE : BdDone p mm n s s → ∀ g' st', X.At rs0 [(b, 8 * (s + 1))] (RsQ b n s p mm) g' st' →
      Eventually (step1 Host.exe) R st')
    (kN : i + 1 < s → ∀ g' st', X.At F [(b, 8 * (s + 1))] (FrQ b n s p mm hd (i + 1)) g' st' →
      Eventually (step1 Host.exe) R st')
    (kC : ∀ g' st', X.At C [(b, 8 * (s + 1))] (FcQ b n s p mm hd i (c + 1)) g' st' → Eventually (step1 Host.exe) R st')
    (kD : ¬ BdDone p mm n s s → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, hQ, hlt', h308⟩ := hA.p
  have hF := hQ.1.1
  obtain ⟨-, -, -, hlt, hmx, -⟩ := id hQ
  have hfit : (p.start (bd n s i)).fp + p.stride < 2 ^ 32 := N.end32 B hi
  have hnb : (b, 8 * (s + 1)) ∈ [(b, 8 * (s + 1))] := List.mem_singleton_self _
  have hrs : P.rs = baseRs ++ [(307, 8), (308, 32)] := by rcases hT with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  have hb14 : (P.envAt X.c.k g st.data).base 14 = cellAddr hd.pg c := by
    refine Eq.trans ?_ h308
    rcases hT with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact Env.base_eq (n := 32) (show (Cut.regions _ _)[14]? = _ from rfl)
  have hcell := (M.cell hX hS hlt').1
  have hcnt := Merge.wordAt4_lt hcell.count
  have e1 : (Sym.load 14 28 1).eval (P.envAt X.c.k g st.data) = BitVec.ofNat 64 (SegRun.stateCode (mm.cells c).state) :=
    load_of hb14 hcell.state
  have e2 : (Sym.load 14 24 4).eval (P.envAt X.c.k g st.data) = BitVec.ofNat 64 (mm.cells c).count :=
    load_of hb14 hcell.count
  have cs : ∀ {q : Bool}, (SBool.not (.cmp .eq .W8 (.load 14 28 1) (.lit 0))).eval (P.envAt X.c.k g st.data) = q →
      ((mm.cells c).state = .unwritten ↔ q = false) := fun {q} h ↦ by
    have h' := cond_state (a := .load 14 28 1) (k := .lit 0) (s' := CellState.unwritten) e1 rfl
      (b := (SBool.cmp .eq .W8 (.load 14 28 1) (.lit 0)).eval (P.envAt X.c.k g st.data)) rfl
    rw [h', ← h]
    show _ ↔ (!SBool.eval _ _) = false
    rw [Bool.not_eq_false']
  have cc : (SBool.cmp .eq .W32 (.load 14 24 4) (.lit 0)).eval (P.envAt X.c.k g st.data) =
      decide ((mm.cells c).count = 0) := by
    show CmpOp.apply .eq .W32 (Sym.eval _ _) (BitVec.ofNat 64 0) = _
    rw [e2, eq32_apply hcnt (by norm_num)]
  have clean : ∀ {q q' : Bool}, q = false → q' = true →
      (SBool.not (.cmp .eq .W8 (.load 14 28 1) (.lit 0))).eval (P.envAt X.c.k g st.data) = q →
      (SBool.cmp .eq .W32 (.load 14 24 4) (.lit 0)).eval (P.envAt X.c.k g st.data) = q' →
      touched (mm.cells c) = false := fun h1 h2 h3 h4 ↦
    untouched_of ((cs h3).mpr h1) (of_decide_eq_true (cc.symm.trans (h4.trans h2)))
  have done : ∀ {q : Bool}, touched (mm.cells c) = false → (SBool.cmp .eq .W32 (.bin .sub .W32 (.var 305) (.lit 1))
      (.lit 0)).eval (P.envAt X.c.k g st.data) = q → (q = true → BdDone p mm n s (i + 1)) ∧
        (q = false → FcQ b n s p mm hd i (c + 1) (gOf σFc2 (P.envAt X.c.k g st.data)) st.data.dmem) := fun h hq ↦
    cell_done (E := P.envAt X.c.k g st.data) hQ h hfit rfl hq
  have fail : ∀ {U : SState} {st' : MachineState}, touched (mm.cells c) ≠ false →
      Match (P.envAt X.c.k g st.data) U st'.data → st'.pc = Host.addrOf (X.c.k + 1541) →
      edgeOk2 σFp0 P d184 13 U [] = true → (P.dirty ++ []).all (covered σFp0 [] P d184) = true →
      Eventually (step1 Host.exe) R st' := fun hne hm hpc hok hcv ↦
    d184_walk hX hfree (B := (b, 8 * (s + 1))) (Px.next0 (B := d184) (bd := []) hX hA hrs rfl rfl rfl rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc (by decide) hok hcv
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ hF.1.2.1)
      (kD fun h ↦ hne (h i hi1 hi c hmx hlt))
  have ne1 : (SBool.not (.cmp .eq .W8 (.load 14 28 1) (.lit 0))).eval (P.envAt X.c.k g st.data) = true →
      touched (mm.cells c) ≠ false := fun h h' ↦ by
    refine absurd ((cs h).mp ?_) (by decide)
    unfold touched at h'
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h'
    exact h'.1
  have ne2 : (SBool.cmp .eq .W32 (.load 14 24 4) (.lit 0)).eval (P.envAt X.c.k g st.data) = false →
      touched (mm.cells c) ≠ false := fun h h' ↦ by
    refine of_decide_eq_false (cc.symm.trans h) ?_
    unfold touched at h'
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h'
    exact h'.2
  rcases id hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact At2.walkB hX.placed hA wFp ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ fail (ne1 hc.1) hm hpc ok_Fp.1 ok_Fp.2.1,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_E hX B hA hrs hF hi ((done (clean rfl rfl hc.2.2.2.1 hc.2.2.1) hc.2.1).1 rfl)
          hm hc.1 hpc ok_Fp.2.2.1 ok_Fp.2.2.2.1 kE,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_N hT hX B hnb hA hrs hF hi ((done (clean rfl rfl hc.2.2.2.1 hc.2.2.1) hc.2.1).1
          rfl) hm hc.1 hpc ok_Fp.2.2.2.2.1 ok_Fp.2.2.2.2.2.1 kN,
        fun st' ⟨hm, hc, hpc⟩ ↦ kC _ _ (to_C hT hX hA hrs hm hpc (σs := σFc2) (by decide) ok_Fp.2.2.2.2.2.2.1
          ok_Fp.2.2.2.2.2.2.2.1 ((done (clean rfl rfl hc.2.2.1 hc.2.1) hc.1).2 rfl)),
        fun st' ⟨hm, hc, hpc⟩ ↦ fail (ne2 hc.1) hm hpc ok_Fp.2.2.2.2.2.2.2.2.1 ok_Fp.2.2.2.2.2.2.2.2.2, trivial⟩
  · exact At2.walkB hX.placed hA wFp' ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ fail (ne1 hc.1) hm hpc ok_Fp'.1 ok_Fp'.2.1,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_E hX B hA hrs hF hi ((done (clean rfl rfl hc.2.2.2.1 hc.2.2.1) hc.2.1).1 rfl)
          hm hc.1 hpc ok_Fp'.2.2.1 ok_Fp'.2.2.2.1 kE,
        fun st' ⟨hm, hc, hpc⟩ ↦ leaf_N hT hX B hnb hA hrs hF hi ((done (clean rfl rfl hc.2.2.2.1 hc.2.2.1) hc.2.1).1
          rfl) hm hc.1 hpc ok_Fp'.2.2.2.2.1 ok_Fp'.2.2.2.2.2.1 kN,
        fun st' ⟨hm, hc, hpc⟩ ↦ kC _ _ (to_C hT hX hA hrs hm hpc (σs := σFc2) (by decide) ok_Fp'.2.2.2.2.2.2.1
          ok_Fp'.2.2.2.2.2.2.2.1 ((done (clean rfl rfl hc.2.2.1 hc.2.1) hc.1).2 rfl)),
        fun st' ⟨hm, hc, hpc⟩ ↦ fail (ne2 hc.1) hm hpc ok_Fp'.2.2.2.2.2.2.2.2.1 ok_Fp'.2.2.2.2.2.2.2.2.2, trivial⟩

/-! ## The scan -/

/-- **The scan of the middle frames** (1782 or 1826) to 1862, or to 1545 with a touched cell. -/
theorem frames_walk (hT : Twin F C P) (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (M : MemL X mm hd)
    (hcl : mm.Clean) (N : FrN X p n) (B : BdN X s n) (hA : X.At F [(b, 8 * (s + 1))] (FsQ b n s p mm hd 1) g st)
    (kE : BdDone p mm n s s → ∀ g' st', X.At rs0 [(b, 8 * (s + 1))] (RsQ b n s p mm) g' st' →
      Eventually (step1 Host.exe) R st')
    (kD : ¬ BdDone p mm n s s → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hnb : (b, 8 * (s + 1)) ∈ [(b, 8 * (s + 1))] := List.mem_singleton_self _
  have key : ∀ (K i : Nat) (g : Nat → BitVec 64) (st : MachineState), s ≤ i + K → 1 ≤ i → i < s →
      X.At F [(b, 8 * (s + 1))] (FrQ b n s p mm hd i) g st → Eventually (step1 Host.exe) R st := by
    intro K
    induction K with
    | zero => intro i g st h1 _ h3; omega
    | succ K ih =>
      intro i g st h1 h2 h3 hA
      have kN : i + 1 < s → ∀ g' st', X.At F [(b, 8 * (s + 1))] (FrQ b n s p mm hd (i + 1)) g' st' →
          Eventually (step1 Host.exe) R st' := fun h g' st' h' ↦ ih (i + 1) g' st' (by omega) (by omega) h h'
      have cells : ∀ (L c : Nat) (g : Nat → BitVec 64) (st : MachineState), (p.start (bd n s i)).fp + p.stride ≤ c + L →
          X.At C [(b, 8 * (s + 1))] (FcQ b n s p mm hd i c) g st → Eventually (step1 Host.exe) R st := by
        intro L
        induction L with
        | zero =>
          intro c g st hL hA
          have h := hA.p.2.2.2.2.2.2.1
          omega
        | succ L ihL =>
          intro c g st hL hA
          have kC : ∀ g' st', X.At C [(b, 8 * (s + 1))] (FcQ b n s p mm hd i (c + 1)) g' st' →
              Eventually (step1 Host.exe) R st' := fun g' st' h ↦ ihL (c + 1) g' st' (by omega) h
          exact C_step hT hX M hcl N B hnb h3 hA kE kN kC fun g' st' h ↦ P_step hT hX hfree M N B h3 h2 h kE kN kC kD
      exact F_step hT hX N B hnb h3 hA kE kN fun c g' st' h ↦ cells _ c g' st' (Nat.le_add_left _ _) h
  have h2 := B.two
  exact key s 1 g st (by omega) (le_refl _) (by omega) { hA with
    p := ⟨hA.p.1, hA.p.2.1, hA.p.2.2.1, hA.p.2.2.2, fun j h1 h2 ↦ absurd h2 (Nat.not_lt.mpr h1)⟩ }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
