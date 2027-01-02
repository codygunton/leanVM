module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.ExecOnce.MemPut
public import ProverX64V3Clmul.Execute.ExecOnce.Steps4
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.One
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksZ
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksZ

/-!
# `segments::run`'s serial part (x86-64): `frame1`'s cells

`frame1` is the cells from iteration 1's frame on, as many as the frame grew since the mark, copied to a block of their
own (339 to 360). `frame1_walk`: from the loop's head to 360, every cell in the block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off inRange_off0)
open ProverX64V3Clmul.Trace (add_ofNat_apply mul_apply eval_load)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt)
open ProverX64V3Clmul.Execute.ExecOnce (cell_zero write_load_byte write_var_byte CellAt.same)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (regions_of sub_apply64 eq32_apply)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (ev_hi32 base_13 base_14 cell2)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (off32 eq64)
open ProverAsm.Commit.X64 (not_inRange_of_apart')

@[expose] public section

/-! ## The edges' ghosts and ranges -/

/-- The next cell's ghosts. -/
def σnx : List (Nat × Sym) :=
  [(94, .bin .add .W64 (.var 94) (.lit 1)), (95, .bin .sub .W64 (.var 95) (.lit 1)),
    (96, .bin .add .W64 (.lit 32) (.var 96)), (100, .bin .add .W64 (.lit 32) (.var 96))]

/-- The ghosts at the end: the flag, the length. -/
def σnz : List (Nat × Sym) :=
  [(101, .ite (.or (.cmp .ult .W32 (.var 189) (hi32 61)) (.cmp .eq .W32 (.var 189) (hi32 61))) (.lit 1) (.lit 0)),
    (102, .var 89)]

/-- The page's slot. -/
def slotS : Sym :=
  .bin .add .W64 (.var 92) (.bin .mul .W64 (.bin .shr .W64 (.var 94) (.lit 16)) (.lit 8))

def σnp : List (Nat × Sym) := [(98, slotS)]
def σnc : List (Nat × Sym) := [(97, .load 13 0 8), (99, .bin .add .W64 (.load 13 0 8) (cellOff (.var 94)))]

/-- A cell's leaf writes the frame at body `1024`, the stop and the flag. -/
def limT : List (Nat × Nat × Nat) := [(0, 1032, 1064)]
def limE : List (Nat × Nat × Nat) := [(0, 1032, 1064), (0, 15, 16)]

/-- The loop's head, its panic's call returning to 4951. -/
def f1hR : Cut2 := f1h.withRet 4951

/-- The ghosts that no step of the cells' loop changes. -/
def f1Fx (j : Nat) : Bool := decide (j < 94)

/-! ## The loop's facts -/

/-- **What the loop has at its start**: iteration 1's frame, `L` cells from there, the `Mem` at `hm`. -/
structure F1Ctx [Host] (X : Px f1Fx) (t : WalkState GPow) (L : Nat) (hm : MemHdrs) : Prop where
  fp : (X.g0 61).toNat / 2 ^ 32 = t.2.1.fp
  lt : t.2.1.fp + L < 2 ^ 32
  len : X.g0 89 = BitVec.ofNat 64 L
  used : (X.g0 91).toNat = t.1.used
  pt : X.g0 92 = hm.pt.ptr
  pages : (X.g0 93).toNat = t.1.pages
  mem : MemFullAt X.d0 X.c.ma hm t.1
  blk : ∀ b ∈ hm.blocks t.1, b ∈ X.bl
  clean : t.1.Clean

/-- **The blocks**: `frame1`'s, iteration 1's cursors'. -/
abbrev f1B [Host] (X : Px f1Fx) (L N : Nat) : List Region := [(X.g0 90, 32 * L), (X.g0 65, 8 * N)]

/-- **The cells copied**: iteration 1's cursors, the first `j` cells of `frame1`. -/
def F1D [Host] (c : Ctx) (t : WalkState GPow) (N j : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Fill (g 65) (curs c t) N d ∧ ∀ i < j, CellAt d (g 90 + BitVec.ofNat 64 (32 * i)) (t.1.cells (t.2.1.fp + i))

/-- **The loop's ghosts** at cell `j`. -/
structure F1G (t : WalkState GPow) (L j : Nat) (g : Nat → BitVec 64) : Prop where
  cell : g 94 = BitVec.ofNat 64 (t.2.1.fp + j)
  left : g 95 = BitVec.ofNat 64 (L - j)
  dst : g 96 = g 90 + BitVec.ofNat 64 (32 * j)
  win : g 100 = g 90 + BitVec.ofNat 64 (32 * j)
  stop : g 189 = BitVec.ofNat 64 (t.2.1.fp + L)

/-- **At 360**, `frame1` not empty: its flag is `0`, its length `L`. -/
def F1Z [Host] (c : Ctx) (t : WalkState GPow) (N L : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ((g 101).toNat % 256 = 0 ∧ g 102 = BitVec.ofNat 64 L) ∧ F1D c t N L g d

end

public section

/-! ## The leaves -/

theorem f1_edges : (edgeOk2 σnx f1hR f1h 13 wZh.S1 (limT ++ [(13, 0, 32)]) = true ∧
      (f1hR.dirty ++ limT).all (covered σnx [] f1hR f1h) = true) ∧
    (edgeOk2 σnz f1hR zc 13 wZh.S0 (limE ++ [(13, 0, 32)]) = true ∧
      (f1hR.dirty ++ limE).all (covered σnz [] f1hR zc) = true) ∧
    (edgeOk2 σnp f1hR f1p 13 wZh.S3 [] = true ∧ (f1hR.dirty ++ []).all (covered σnp [] f1hR f1p) = true) ∧
    (edgeOk2 σnc f1p f1c 13 wZp.S0 [] = true ∧ (f1p.dirty ++ []).all (covered σnc [] f1p f1c) = true) ∧
    (edgeOk2 σnx f1c f1h 13 wZc.S1 (limT ++ [(14, 0, 32)]) = true ∧
      (f1c.dirty ++ limT).all (covered σnx [] f1c f1h) = true) ∧
    (edgeOk2 σnz f1c zc 13 wZc.S0 (limE ++ [(14, 0, 32)]) = true ∧
      (f1c.dirty ++ limE).all (covered σnz [] f1c zc) = true) := by
  decide +kernel

theorem f1h_ret : stFree none f1h.S = true := by decide +kernel

theorem f1_free : σFree f1Fx σnx = true ∧ σFree f1Fx σnz = true ∧ σFree f1Fx σnp = true ∧ σFree f1Fx σnc = true ∧
    FrLim limT ∧ FrLim limE := by
  decide

/-- The unwritten cell's leaves write zeros. -/
theorem f1_zero : ∀ T ∈ [wZh.S0, wZh.S1], ∀ m < 4, ∀ i < 8, findWrite 13 (8 * m + i) T.mem = some (.lit 0, i) := by
  decide +kernel

/-- The others copy the cell. -/
theorem f1_copy : ∀ T ∈ [wZc.S0, wZc.S1], ∀ m < 4, ∀ i < 8,
    findWrite 14 (8 * m + i) T.mem = some (.load 13 (8 * m) 8, i) := by
  decide +kernel

/-! ## Values -/

section
variable [Host] {E : Env} {x y : Sym} {a b : Nat} {r : Bool}

/-- `≤` in 32 bits. -/
theorem le32 (hx : x.eval E = BitVec.ofNat 64 a) (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : (SBool.or (.cmp .ult .W32 x y) (.cmp .eq .W32 x y)).eval E = r) : a ≤ b ↔ r = true := by
  subst h
  show _ ↔ (CmpOp.apply .ult .W32 (x.eval E) (y.eval E) || CmpOp.apply .eq .W32 (x.eval E) (y.eval E)) = true
  have hu : CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq]
    omega
  rw [hx, hy, eq32_apply ha hb, Bool.or_eq_true, decide_eq_true_eq, hu]
  omega

/-- `≤` in 64 bits. -/
theorem le64 (hx : (x.eval E).toNat = a) (hy : (y.eval E).toNat = b)
    (h : (SBool.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)).eval E = r) : a ≤ b ↔ r = true := by
  subst h
  show _ ↔ (CmpOp.apply .ult .W64 (x.eval E) (y.eval E) || CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) = true
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, hx, hy]
  omega

/-- `≥` in 64 bits. -/
theorem ge64 (hx : (x.eval E).toNat = a) (hy : (y.eval E).toNat = b)
    (h : (SBool.not (.cmp .ult .W64 x y)).eval E = r) : b ≤ a ↔ r = true := by
  subst h
  show _ ↔ (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E)) = true
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, hx, hy]
  omega

/-- The last cell. -/
theorem last64 {j : Nat} (hx : E.vars j = BitVec.ofNat 64 a) (h1 : 1 ≤ a) (ha : a < 2 ^ 64)
    (h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var j) (.lit 1)) (.lit 0)).eval E = r) : a = 1 ↔ r = true := by
  subst h
  show _ ↔ CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.vars j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true
  rw [sub_val hx ha h1 rfl, eq64 (by omega) (by decide), decide_eq_true_eq]
  omega

/-- A cell's page. -/
theorem page64 (hx : x.eval E = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    (Sym.bin .shr .W64 x (.lit 16)).eval E = BitVec.ofNat 64 (a / pageCells) := by
  show BinOp.apply .shr .W64 (x.eval E) (BitVec.ofNat 64 16) = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat, pageCells]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

end

/-! ## The blocks across a leaf -/

section
variable {b : BitVec 64} {N o n x : Nat} {E : Env} {r s : Nat}

/-- A block's byte off a window of it. -/
theorem off_win (hnw : NoWrap b N) (hr : E.regions[r]? = some (b + BitVec.ofNat 64 o, s)) (hn : 0 < n) (ho : o + n ≤ N)
    (hx : x < N) (h : x < o ∨ o + n ≤ x) : ¬ InLim E [(r, 0, n)] (b + BitVec.ofNat 64 x) := by
  rintro ⟨q, hq, b', s', hb, h1, h2⟩
  obtain rfl := List.mem_singleton.mp hq
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
  dsimp only at h1 h2
  rw [off_toNat hnw hx, off_toNat hnw (by omega)] at h1 h2
  omega

/-- A window's byte is in its block. -/
theorem win_in {p : BitVec 64} (hnw : NoWrap b N) (hr : E.regions[r]? = some (b + BitVec.ofNat 64 o, s)) (hn : 0 < n)
    (ho : o + n ≤ N) (h : InLim E [(r, 0, n)] p) : InRange b N p := by
  obtain ⟨q, hq, b', s', hb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
  dsimp only at h1 h2
  rw [off_toNat hnw (by omega)] at h1 h2
  exact (ProverX64V3Clmul.Runtime.inRange_iff hnw).2 (by omega)

end

section
variable [Host] {fx : Nat → Bool} {X : Px fx} {xb : List Region} {Q : (Nat → BitVec 64) → DataMem → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {A : Cut2} {d' : DataMem}

/-- **A taken block's byte across a leaf** that writes the frame (`limF`) and windows (`limW`). -/
theorem Px.At.keep (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    {limF limW : List (Nat × Nat × Nat)} (hF : FrLim limF)
    (hso : SameOutside st.data.dmem d' (InLim (A.envAt X.c.k g st.data) (limF ++ limW))) {q : BitVec 64}
    (hq : InRegions xb q) (hw : ¬ InLim (A.envAt X.c.k g st.data) limW q) : d'.get? q = st.data.dmem.get? q := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, -⟩ := hA.p
  have h0 : (A.envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) :=
    (base_get (hgs.base hX) hA0 (by decide)).trans rfl
  refine hso q fun ⟨r, hr, h⟩ ↦ (List.mem_append.mp hr).elim (fun hr ↦ ?_) fun hr ↦ hw ⟨r, hr, h⟩
  obtain ⟨b, hb, hin⟩ := hq
  exact (hS.sofar.live_safe (hS.live hb) hin).2 (scratchRet_of_scratch (Merge.frameLim_scratch hS.sofar h0
    (fun q hq ↦ ⟨(hF q hq).1, by have := (hF q hq).2; omega⟩) ⟨r, hr, h⟩))

end

/-! ## The loop -/

section
variable [Host] {X : Px f1Fx} {t : WalkState GPow} {L N j : Nat} {hm : MemHdrs} {g : Nat → BitVec 64} {st : MachineState}
  {A : Cut2} {Q : (Nat → BitVec 64) → DataMem → Prop} {R : MachineState → Prop} {d' : DataMem}

/-- **One more cell**: the leaf wrote cell `j`'s window, now holding the cell. -/
theorem F1D.next (hX : X.Ok) (hA : X.At A (f1B X L N) Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    (h : F1D X.c t N j g st.data.dmem) (hj : j < L) {limF : List (Nat × Nat × Nat)} (hF : FrLim limF) {r s : Nat}
    (hr : (A.envAt X.c.k g st.data).regions[r]? = some (g 90 + BitVec.ofNat 64 (32 * j), s))
    (hso : SameOutside st.data.dmem d' (InLim (A.envAt X.c.k g st.data) (limF ++ [(r, 0, 32)])))
    (hc : CellAt d' (g 90 + BitVec.ofNat 64 (32 * j)) (t.1.cells (t.2.1.fp + j))) : F1D X.c t N (j + 1) g d' := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, -⟩ := hA.p
  have e90 : g 90 = X.g0 90 := hgs 90 rfl
  have e65 : g 65 = X.g0 65 := hgs 65 rfl
  have m90 : (g 90, 32 * L) ∈ f1B X L N := by rw [e90]; exact List.mem_cons_self
  have m65 : (g 65, 8 * N) ∈ f1B X L N := by rw [e65]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have n90 : NoWrap (g 90) (32 * L) := (hS.sofar.apart.2.2 _ (hS.live m90)).2.1
  have n65 : NoWrap (g 65) (8 * N) := (hS.sofar.apart.2.2 _ (hS.live m65)).2.1
  have hne : (g 90, 32 * L) ≠ (g 65, 8 * N) := by
    rw [e90, e65]
    exact (List.nodup_cons.mp hS.nodup).1 ∘ fun e ↦ e ▸ List.mem_cons_self
  have hap := ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hS.sofar.apart.2.1 (hS.live m90) (hS.live m65) hne
  refine ⟨h.1.keep fun q hq ↦ hA.keep hX hA0 hF hso ⟨_, m65, hq⟩ fun hw ↦
    not_inRange_of_apart' hap n90 n65 (win_in n90 hr (by decide) (by omega) hw) hq, fun i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · refine ExecOnce.CellAt.same (h.2 i hi) fun x hx ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hA.keep hX hA0 hF hso ⟨_, m90, inRange_off0 (by omega)⟩ (off_win n90 hr (by decide) (by omega) (by omega)
      (.inl (by omega)))
  · exact hc

/-- The window of cell `j` of `frame1`. -/
theorem f1_win (hX : X.Ok) {σ : RtState} {d : DataMem}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 (f1B X L N) σ d) (hj : j < L) :
    Win X.c d (X.g0 90 + BitVec.ofNat 64 (32 * j)) 32 ∧
      ∀ r ∈ Top.baseRegions X.c, Apart (X.g0 90 + BitVec.ofNat 64 (32 * j)) 32 r.1 r.2 :=
  live_win hX.layout hS.sofar (List.mem_append_left _ List.mem_cons_self) (by decide) (by omega)

/-- The next cell's ghosts. -/
theorem F1G.next {E : Env} (h : F1G t L j E.vars) (hj : j + 1 < L) (hL : L < 2 ^ 32) :
    F1G t L (j + 1) (gOf σnx E) := by
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.vars 96) = E.vars 90 + BitVec.ofNat 64 (32 * (j + 1)) := by
    rw [h.dst, off_add]
    exact congrArg (E.vars 90 + BitVec.ofNat 64 ·) (by omega)
  refine ⟨?_, ?_, e, e, h.stop⟩
  · show BinOp.apply .add .W64 (E.vars 94) (BitVec.ofNat 64 1) = _
    rw [h.cell, add_ofNat_apply, Nat.add_assoc]
  · show BinOp.apply .sub .W64 (E.vars 95) (BitVec.ofNat 64 1) = _
    rw [sub_val h.left (by omega) (by omega) rfl]
    exact congrArg _ (by omega)

variable (hX : X.Ok) (C : F1Ctx X t L hm)
include hX C

/-- **To the next cell** or to 360, from a leaf that wrote cell `j`. -/
theorem f1_to (hA : X.At A (f1B X L N) Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    (hG : F1G t L j g) (hD : F1D X.c t N j g st.data.dmem) (hj : j < L) {r : Nat} {S : SState} {st' : MachineState}
    (hm' : Match (A.envAt X.c.k g st.data) S st'.data)
    (hr : (A.envAt X.c.k g st.data).regions[r]? = some (g 90 + BitVec.ofNat 64 (32 * j), 32))
    (hc : CellAt st'.data.dmem (g 90 + BitVec.ofNat 64 (32 * j)) (t.1.cells (t.2.1.fp + j))) :
    (j + 1 < L → st'.pc = Host.addrOf (X.c.k + 339) → edgeOk2 σnx A f1h 13 S (limT ++ [(r, 0, 32)]) = true →
      (A.dirty ++ limT).all (covered σnx [] A f1h) = true →
      ∃ g', X.At f1h (f1B X L N) (fun g d ↦ F1G t L (j + 1) g ∧ F1D X.c t N (j + 1) g d) g' st') ∧
    (j + 1 = L → st'.pc = Host.addrOf (X.c.k + 360) → edgeOk2 σnz A zc 13 S (limE ++ [(r, 0, 32)]) = true →
      (A.dirty ++ limE).all (covered σnz [] A zc) = true → ∃ g', X.At zc (f1B X L N) (F1Z X.c t N L) g' st') := by
  have hgs := hA.p.1
  have hg := hgs.base hX
  have e90 : g 90 = X.g0 90 := hgs 90 rfl
  have hlim : ∀ {limF : List (Nat × Nat × Nat)}, ∀ q ∈ limF ++ [(r, 0, 32)], q ∈ limF ∨
      ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions (f1B X L N) p := fun q hq ↦
    (List.mem_append.mp hq).imp_right fun hq p hp ↦ by
      rw [List.mem_singleton.mp hq] at hp
      obtain ⟨σ, hS⟩ := hA.p.2.2.1
      rw [e90] at hr
      exact ⟨_, List.mem_cons_self, win_in (hS.sofar.apart.2.2 _ (hS.live List.mem_cons_self)).2.1 hr (by decide)
        (by omega) hp⟩
  constructor
  · intro hj' hpc hok hcv
    have hG' := hG.next (E := A.envAt X.c.k g st.data) hj' (by have := C.lt; omega)
    refine ⟨_, Px.next hX hA hA0 (B := f1h) (ws := [(100, 32)]) rfl (ro := []) rfl (by decide) (bd := []) rfl hm' hpc
      f1_free.1 hok hcv f1_free.2.2.2.2.1 hlim (fun σ hS _ ↦ ?_) fun σ hS _ hso ↦
        ⟨hG', by
          have h := hD.next (g := g) hX hA hA0 hj f1_free.2.2.2.2.1 hr hso hc
          exact h⟩⟩
    have W := f1_win hX hS hj'
    have hg' : BaseG X.c X.it (gOf σnx (A.envAt X.c.k g st.data)) :=
      (gSame_gOf (E := A.envAt X.c.k g st.data) hgs f1_free.1 fun _ ↦ rfl).base hX
    have e100 : gOf σnx (A.envAt X.c.k g st.data) 100 = X.g0 90 + BitVec.ofNat 64 (32 * (j + 1)) := by
      rw [← e90]
      exact hG'.win
    refine ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩
    · show Wins X.c st'.data.dmem f1h.ro [(_, 32)]
      rw [e100]
      exact Wins.one W.1 fun _ ↦ W.2
    · obtain rfl := List.mem_singleton.mp hq
      rw [base_13 hg' (A := f1h) (r := []) rfl]
      exact (hG'.dst.trans hG'.win.symm).trans (BitVec.add_zero _).symm
  · intro hj' hpc hok hcv
    refine ⟨_, Px.next0 hX hA hA0 (B := zc) rfl rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm' hpc
      f1_free.2.1 hok hcv f1_free.2.2.2.2.2 hlim fun σ hS _ hso ↦
        ⟨⟨?_, (hgs 89 rfl).trans C.len⟩, by
          have h := hD.next (g := g) hX hA hA0 hj f1_free.2.2.2.2.2 hr hso hc
          rw [hj'] at h
          exact h⟩⟩
    have hfp : (hi32 61).eval (A.envAt X.c.k g st.data) = BitVec.ofNat 64 t.2.1.fp :=
      ev_hi32 (E := A.envAt X.c.k g st.data) (by
        show (g 61).toNat / 2 ^ 32 = _
        rw [hgs 61 rfl]
        exact C.fp)
    have hlt := C.lt
    have h := mt (le32 (E := A.envAt X.c.k g st.data) (x := .var 189) (y := hi32 61) (a := t.2.1.fp + L) (b := t.2.1.fp)
      hG.stop hfp hlt (by omega) rfl).2 (by omega)
    show (if (SBool.or (.cmp .ult .W32 (.var 189) (hi32 61)) (.cmp .eq .W32 (.var 189) (hi32 61))).eval
      (A.envAt X.c.k g st.data) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0).toNat % 256 = 0
    rw [ite_eq_right h]
    rfl

/-- **A cell** (339): the next one, or 360 after the last. -/
theorem f1_step (hA0 : X.At f1h (f1B X L N) (fun g d ↦ F1G t L j g ∧ F1D X.c t N j g d) g st) (hj : j < L)
    (kN : j + 1 < L → ∀ g' st', X.At f1h (f1B X L N) (fun g d ↦ F1G t L (j + 1) g ∧ F1D X.c t N (j + 1) g d) g' st' →
      Eventually (step1 Host.exe) R st')
    (kZ : ∀ g' st', X.At zc (f1B X L N) (F1Z X.c t N L) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA : X.At f1hR _ _ g st := At2.withRet hA0 f1h_ret 4951
  obtain ⟨hgs, -, ⟨σ, hS⟩, hG, hD⟩ := hA.p
  have hg := hgs.base hX
  have hlt := C.lt
  have e90 : g 90 = X.g0 90 := hgs 90 rfl
  have h94 : ((Sym.var 94).eval (f1hR.envAt X.c.k g st.data)).toNat = t.2.1.fp + j := by
    show (g 94).toNat = _
    rw [hG.cell, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h91 : ((Sym.var 91).eval (f1hR.envAt X.c.k g st.data)).toNat = t.1.used := by
    show (g 91).toNat = _
    rw [hgs 91 rfl]
    exact C.used
  have hr : (f1hR.envAt X.c.k g st.data).regions[13]? = some (g 90 + BitVec.ofNat 64 (32 * j), 32) := by
    show (f1hR.regions g)[13]? = _
    rw [regions_of hg (rest := [(100, 32)]) rfl, ← hG.win]
    rfl
  have hlast := fun {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 95) (.lit 1)) (.lit 0)).eval
      (f1hR.envAt X.c.k g st.data) = b) ↦ last64 (E := f1hR.envAt X.c.k g st.data) hG.left (by omega) (by omega) h
  -- the unwritten cell
  have hz : ∀ {T : SState} {st' : MachineState}, T ∈ [wZh.S0, wZh.S1] → Match (f1hR.envAt X.c.k g st.data) T st'.data →
      t.1.used ≤ t.2.1.fp + j → CellAt st'.data.dmem (g 90 + BitVec.ofNat 64 (32 * j)) (t.1.cells (t.2.1.fp + j)) :=
    fun {T st'} hT hm' hu ↦ by
      rw [C.clean _ hu]
      refine cell_zero fun i hi ↦ ?_
      have h := write_var_byte hm' hr (o := 8 * (i / 8)) (n := 8) (by omega) (f1_zero T hT (i / 8) (by omega))
        (Nat.mod_lt i (by decide))
      rw [Nat.div_add_mod] at h
      rw [h]
      have : ∀ m < 8, Sym.byteOf ((Sym.lit 0).eval (f1hR.envAt X.c.k g st.data)) m = 0 := fun m hm ↦ by
        show Sym.byteOf (0#64) m = 0
        interval_cases m <;> rfl
      rw [this _ (Nat.mod_lt i (by decide))]
  refine At2.walkRetB hX.placed hA0 f1h_ret wZh 4951
    ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩
    ⟨fun st' ⟨hm', hc, hpc⟩ ↦ ?_, fun st' ⟨hm', hc, hpc⟩ ↦ ?_, fun st' ⟨hm', hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · have hu := (le64 h91 h94 hc.2.1).2 rfl
    obtain ⟨g', h'⟩ := (f1_to hX C hA (ws0 := [(100, 32)]) rfl hG hD hj hm' hr (hz List.mem_cons_self hm' hu)).2
      (by have := (hlast hc.1).2 rfl; omega) hpc f1_edges.2.1.1 f1_edges.2.1.2
    exact kZ g' st' h'
  · have hu := (le64 h91 h94 hc.2.1).2 rfl
    have hl := mt (hlast hc.1).1 (by decide)
    obtain ⟨g', h'⟩ := (f1_to hX C hA (ws0 := [(100, 32)]) rfl hG hD hj hm' hr
      (hz (List.mem_cons_of_mem _ List.mem_cons_self) hm' hu)).1 (by omega) hpc f1_edges.1.1 f1_edges.1.2
    exact kN (by omega) g' st' h'
  · -- the page is in the table
    have hu := mt (le64 h91 h94 hc.2.1).1 (by decide)
    have hp := (cell2 C.blk C.mem (Nat.lt_of_not_le hu)).1
    have h93 : ((Sym.var 93).eval (f1hR.envAt X.c.k g st.data)).toNat = t.1.pages := by
      show (g 93).toNat = _
      rw [hgs 93 rfl]
      exact C.pages
    have hpg := page64 (E := f1hR.envAt X.c.k g st.data) (x := .var 94) hG.cell (by omega)
    have := (ge64 (E := f1hR.envAt X.c.k g st.data) (a := (t.2.1.fp + j) / pageCells) (by
      rw [hpg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]) h93 hc.1).2 rfl
    omega
  · -- the cell's page
    have hu := mt (le64 h91 h94 hc.2.1).1 (by decide)
    obtain ⟨-, c2, c3, c4, c5, c6, c7⟩ := cell2 C.blk C.mem (Nat.lt_of_not_le hu)
    have hsl : slotS.eval (f1hR.envAt X.c.k g st.data) =
        hm.pt.ptr + BitVec.ofNat 64 (8 * ((t.2.1.fp + j) / pageCells)) := by
      show BinOp.apply .add .W64 (g 92) (BinOp.apply .mul .W64 ((Sym.bin .shr .W64 (.var 94) (.lit 16)).eval
        (f1hR.envAt X.c.k g st.data)) (BitVec.ofNat 64 8)) = _
      rw [page64 (E := f1hR.envAt X.c.k g st.data) (x := .var 94) hG.cell (by omega), off_word, hgs 92 rfl, C.pt]
    have hgs1 := gSame_gOf (E := f1hR.envAt X.c.k g st.data) hgs f1_free.2.2.1 fun _ ↦ rfl
    have hg1 := hgs1.base hX
    have hA1 : X.At f1p (f1B X L N) (fun g d ↦ F1G t L j g ∧ F1D X.c t N j g d)
        (gOf σnp (f1hR.envAt X.c.k g st.data)) st' := by
      refine Px.next hX hA (ws0 := [(100, 32)]) rfl (B := f1p) (ws := [(98, 8), (100, 32)]) rfl (ro := [13]) rfl
        (by decide) (bd := []) rfl hm' hpc f1_free.2.2.1 f1_edges.2.2.1.1 f1_edges.2.2.1.2
        (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun σ hS' _ ↦ ?_)
        fun σ hS' _ hso ↦ ⟨⟨hG.cell, hG.left, hG.dst, hG.win, hG.stop⟩, hD.1.keep fun q _ ↦
          hso q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, fun i hi ↦ ExecOnce.CellAt.same (hD.2 i hi) fun x _ ↦
          hso _ fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil⟩
      have W := f1_win hX hS' hj
      have V := live_win hX.layout hS'.sofar (List.mem_append_right _ (List.mem_append_left _ c2)) (n := 8)
        (x := 8 * ((t.2.1.fp + j) / pageCells)) (by decide) c3
      have e100 : gOf σnp (f1hR.envAt X.c.k g st.data) 100 = X.g0 90 + BitVec.ofNat 64 (32 * j) := by
        rw [← e90]
        exact hG.win
      refine ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩
      · show Wins X.c st'.data.dmem f1p.ro [(slotS.eval _, 8), (_, 32)]
        rw [hsl, e100]
        have hlp : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ X.σ0.live := hX.sofar.live_of_lv (List.mem_append_left _ c2)
        exact Wins.two V.1 W.1 (fun h ↦ absurd (by decide) h) (fun _ ↦ W.2) (win_apart hS'.sofar
          (hS'.step.live _ hlp) (hS'.live List.mem_cons_self)
          (fun e ↦ hS'.new _ List.mem_cons_self (e ▸ hlp)) (by decide) (by decide) c3 (by omega))
      · simp only [f1p, sc, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [base_13 hg1 (A := f1p) (r := [(100, 32)]) rfl]
          exact (BitVec.add_zero _).symm
        · rw [base_14 hg1 (A := f1p) (r := []) rfl]
          exact (hG.dst.trans hG.win.symm).trans (BitVec.add_zero _).symm
    clear hc hpc hm'
    generalize gOf σnp (f1hR.envAt X.c.k g st.data) = g1 at hA1 hgs1 hg1
    have e98 : g1 98 = hm.pt.ptr + BitVec.ofNat 64 (8 * ((t.2.1.fp + j) / pageCells)) := by
      have hal := hA1.m.aliases slotS 13 0 rfl
      rw [base_13 hg1 (A := f1p) (r := [(100, 32)]) rfl] at hal
      refine (BitVec.add_zero _).symm.trans (hal.symm.trans ?_)
      show BinOp.apply .add .W64 (g1 92) (BinOp.apply .mul .W64 ((Sym.bin .shr .W64 (.var 94) (.lit 16)).eval
        (f1p.envAt X.c.k g1 st'.data)) (BitVec.ofNat 64 8)) = _
      rw [page64 (E := f1p.envAt X.c.k g1 st'.data) (x := .var 94) hA1.p.2.2.2.1.cell (by omega), off_word, hgs1 92 rfl,
        C.pt]
    -- the page's address
    obtain ⟨-, -, ⟨σ1, hS1⟩, hG1, hD1⟩ := hA1.p
    have f90 : g1 90 = X.g0 90 := hgs1 90 rfl
    refine At2.walkB hX.placed hA1 wZp ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    have hld : (f1p.envAt X.c.k g1 st'.data).load 13 0 8 = hm.pg ((t.2.1.fp + j) / pageCells) := by
      have hw := hS1.word hX.sofar c4 fun i hi ↦ ⟨_, List.mem_append_left _ c2, by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_off0 (by omega)⟩
      rw [eval_load (v := (hm.pg ((t.2.1.fp + j) / pageCells)).toNat) (by
        rw [base_13 hg1 (A := f1p) (r := [(100, 32)]) rfl, e98, BitVec.add_zero]
        exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hoff : ∀ {F : Env}, F.vars 94 = BitVec.ofNat 64 (t.2.1.fp + j) → (cellOff (.var 94)).eval F =
        BitVec.ofNat 64 (cellBytes * ((t.2.1.fp + j) % pageCells)) := fun {F} hF ↦ by
      show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (F.vars 94)) (BitVec.ofNat 64 5) = _
      rw [hF, off32]
    have h99 : gOf σnc (f1p.envAt X.c.k g1 st'.data) 99 = cellAddr hm.pg (t.2.1.fp + j) := by
      show BinOp.apply .add .W64 ((f1p.envAt X.c.k g1 st'.data).load 13 0 8) ((cellOff (.var 94)).eval _) = _
      rw [hld, hoff hG1.cell, ProverX64V3Clmul.Trace.add_apply]
      rfl
    have hgs2 := gSame_gOf (E := f1p.envAt X.c.k g1 st'.data) hgs1 f1_free.2.2.2.1 fun _ ↦ rfl
    have hg2 := hgs2.base hX
    have hA2 : X.At f1c (f1B X L N) (fun g d ↦ (F1G t L j g ∧ F1D X.c t N j g d) ∧ g 99 = cellAddr hm.pg (t.2.1.fp + j))
        (gOf σnc (f1p.envAt X.c.k g1 st'.data)) st2 := by
      refine Px.next hX hA1 (ws0 := [(98, 8), (100, 32)]) rfl (B := f1c) (ws := [(99, 32), (100, 32)]) rfl (ro := [13]) rfl
        (by decide) (bd := []) rfl hm2 hpc2 f1_free.2.2.2.1 f1_edges.2.2.2.1.1 f1_edges.2.2.2.1.2
        (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun σ hS' _ ↦ ?_)
        fun σ hS' _ hso ↦ ⟨⟨⟨hG1.cell, hG1.left, hG1.dst, hG1.win, hG1.stop⟩, hD1.1.keep fun q _ ↦
          hso q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, fun i hi ↦ ExecOnce.CellAt.same (hD1.2 i hi) fun x _ ↦
          hso _ fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil⟩, h99⟩
      have W := f1_win hX hS' hj
      have V := live_win hX.layout hS'.sofar (List.mem_append_right _ (List.mem_append_left _ c5)) (n := 32)
        (x := cellBytes * ((t.2.1.fp + j) % pageCells)) (by decide) c6
      have e100 : gOf σnc (f1p.envAt X.c.k g1 st'.data) 100 = X.g0 90 + BitVec.ofNat 64 (32 * j) := by
        rw [← f90]
        exact hG1.win
      refine ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩
      · show Wins X.c st2.data.dmem f1c.ro [(gOf σnc _ 99, 32), (_, 32)]
        rw [h99, e100]
        have hlp := hX.sofar.live_of_lv (List.mem_append_left X.own c5)
        exact Wins.two V.1 W.1 (fun h ↦ absurd (by decide) h) (fun _ ↦ W.2) (win_apart hS'.sofar
          (hS'.step.live _ hlp) (hS'.live List.mem_cons_self)
          (fun e ↦ hS'.new _ List.mem_cons_self (e ▸ hlp)) (by decide) (by decide) c6 (by omega))
      · simp only [f1c, sc, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [base_13 hg2 (A := f1c) (r := [(100, 32)]) rfl]
          refine Eq.trans ?_ (BitVec.add_zero _).symm
          rw [h99]
          show BinOp.apply .add .W64 ((f1p.envAt X.c.k g1 st'.data).load 13 0 8) ((cellOff (.var 94)).eval _) = _
          rw [hld, hoff hG1.cell, ProverX64V3Clmul.Trace.add_apply]
          rfl
        · rw [base_14 hg2 (A := f1c) (r := []) rfl]
          exact (hG1.dst.trans hG1.win.symm).trans (BitVec.add_zero _).symm
    clear hpc2 hm2
    generalize gOf σnc (f1p.envAt X.c.k g1 st'.data) = g2 at hA2 hgs2 hg2
    -- the copy
    obtain ⟨-, -, ⟨σ2, hS2⟩, ⟨hG2, hD2⟩, e99⟩ := hA2.p
    have hR := regions_of hg2 (C := f1c) (rest := [(99, 32), (100, 32)]) rfl
    have hr2 : (f1c.envAt X.c.k g2 st2.data).regions[14]? = some (g2 90 + BitVec.ofNat 64 (32 * j), 32) := by
      show (f1c.regions g2)[14]? = _
      rw [hR, ← hG2.win]
      rfl
    have hsrc : CellAt st2.data.dmem (cellAddr hm.pg (t.2.1.fp + j)) (t.1.cells (t.2.1.fp + j)) := by
      refine ExecOnce.CellAt.same c7 fun i hi ↦ hS2.eq (lv_safe hX.sofar ⟨_, List.mem_append_left _ c5, ?_⟩)
      unfold cellAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)
    have hb13 : (f1c.envAt X.c.k g2 st2.data).base 13 = cellAddr hm.pg (t.2.1.fp + j) :=
      (base_13 hg2 (A := f1c) (r := [(100, 32)]) rfl _).trans e99
    have hw13 : (f1c.regions g2)[13]? = some (g2 99, 32) := by rw [hR]; rfl
    have hcp : ∀ {T : SState} {st' : MachineState}, T ∈ [wZc.S0, wZc.S1] → Match (f1c.envAt X.c.k g2 st2.data) T st'.data →
        CellAt st'.data.dmem (g2 90 + BitVec.ofNat 64 (32 * j)) (t.1.cells (t.2.1.fp + j)) := fun {T st'} hT hm' ↦ by
      have key : ∀ i < 32, st'.data.dmem.get? (g2 90 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 i) =
          st2.data.dmem.get? (cellAddr hm.pg (t.2.1.fp + j) + BitVec.ofNat 64 i) := fun i hi ↦ by
        have h := write_load_byte hm' hr2 (o := 8 * (i / 8)) (n := 8) (by omega) (by decide)
          (f1_copy T hT (i / 8) (by omega)) (Nat.mod_lt i (by decide)) (by
            rw [Nat.div_add_mod, hb13, ← e99]
            exact hA2.wf.mapped 13 _ _ hw13 i hi)
        rw [Nat.div_add_mod, hb13] at h
        exact h
      have k0 := fun {o n v : Nat} (ho : o + n ≤ 32) ↦ WalkMem.wordAt_copy (d := st2.data.dmem) (d' := st'.data.dmem)
        (a := cellAddr hm.pg (t.2.1.fp + j)) (a' := g2 90 + BitVec.ofNat 64 (32 * j)) (o := o) (n := n) (v := v)
        fun i hi ↦ key _ (by omega)
      refine ⟨?_, k0 (o := 8) (by decide) hsrc.c1, k0 (o := 16) (by decide) hsrc.c2, k0 (o := 24) (by decide) hsrc.count,
        k0 (o := 28) (by decide) hsrc.state⟩
      have := k0 (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact hsrc.c0)
      rwa [BitVec.add_zero] at this
    have hlast2 := fun {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 95) (.lit 1)) (.lit 0)).eval
        (f1c.envAt X.c.k g2 st2.data) = b) ↦ last64 (E := f1c.envAt X.c.k g2 st2.data) hG2.left (by omega) (by omega) h
    refine At2.walkB hX.placed hA2 wZc ⟨trivial, trivial, trivial⟩
      ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
    · obtain ⟨g', h'⟩ := (f1_to hX C hA2 (ws0 := [(99, 32), (100, 32)]) rfl hG2 hD2 hj hm3 hr2
        (hcp List.mem_cons_self hm3)).2 (by have := (hlast2 hc3.1).2 rfl; omega) hpc3 f1_edges.2.2.2.2.2.1
        f1_edges.2.2.2.2.2.2
      exact kZ g' st3 h'
    · have hl := mt (hlast2 hc3.1).1 (by decide)
      obtain ⟨g', h'⟩ := (f1_to hX C hA2 (ws0 := [(99, 32), (100, 32)]) rfl hG2 hD2 hj hm3 hr2
        (hcp (List.mem_cons_of_mem _ List.mem_cons_self) hm3)).1 (by omega) hpc3 f1_edges.2.2.2.2.1.1
        f1_edges.2.2.2.2.1.2
      exact kN (by omega) g' st3 h'

/-- **`frame1`'s cells** from cell `j` on (339 to 360). -/
theorem frame1_walk (kZ : ∀ g' st', X.At zc (f1B X L N) (F1Z X.c t N L) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (m j : Nat) (g : Nat → BitVec 64) (st : MachineState), j + (m + 1) = L →
      X.At f1h (f1B X L N) (fun g d ↦ F1G t L j g ∧ F1D X.c t N j g d) g st → Eventually (step1 Host.exe) R st := by
  intro m
  induction m with
  | zero => exact fun j g st hj hA ↦ f1_step hX C hA (by omega) (fun h ↦ absurd h (by omega)) kZ
  | succ m ih => exact fun j g st hj hA ↦ f1_step hX C hA (by omega) (fun _ g' st' ↦ ih (j + 1) g' st' (by omega)) kZ

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
