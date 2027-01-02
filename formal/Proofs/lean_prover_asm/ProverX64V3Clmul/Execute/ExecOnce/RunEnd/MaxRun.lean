module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Kit
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Links
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.MaxVals
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.DecideFast
public meta import Elf.X64.Sym.Cfg.DecideFast
public meta import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.MaxVals
public meta import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Kit
public meta import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Links
public meta import all

/-!
# `execute_once` (x86-64): the largest execution count (1320 to 2854)

The code takes the first count, then the others by 32 (2805), by 4 (2833) and one by one (2846). Each loop reads a window
of the counts, `bytecode_count`'s buffer (ghost 183).

- `CtH`: the counts `bc` of the `n` instructions in the ghosts and in the memory `d1`;
- `KRun`: the bytes that stay until the result is written: the `Run` and the `Mem` in the frame, the `Vec`, those of `R`;
- `win_edge`: an edge to a cut with a window at an index; `rd_win`: what the window holds;
- `max_run`: from 1320 to 2854, the ghost 275 the largest count.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (cmp_eq_nat)

@[expose] public section

/-- **The counts**: `n` of them at the ghost 183, in a block of the function's. -/
structure CtH (g0 : Nat → BitVec 64) (d1 : DataMem) (bl : List Region) (n : Nat) (bc : Nat → Nat) : Prop where
  g184 : g0 184 = BitVec.ofNat 64 n
  lt : n < 2 ^ 61
  cnt : ∀ i < n, WordAt d1 (g0 183 + BitVec.ofNat 64 (4 * i)) 4 (bc i)
  blk : 0 < n → ∃ cap, n ≤ cap ∧ (g0 183, 4 * cap) ∈ bl

/-- **The bytes that stay until the result is written.** -/
def KRun (c : Call) (R : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  (∃ j, 808 ≤ j ∧ j < 2264 ∧ a = c.fr.base + BitVec.ofNat 64 j) ∨ InRange c.vec 24 a ∨ R a

/-- A window's base at the index `e`: the count after it. -/
def winS (e : Sym) : Sym := .bin .add .W64 (.bin .add .W64 (.var 183) (.bin .mul .W64 e (.lit 4))) (.lit 4)

/-- Lanes from ghost `b` on. -/
def lanesE (b k : Nat) (f : Nat → Sym) : List (Nat × Sym) := (List.range k).map fun j ↦ (b + j, f j)

/-- The number of counts less one: as `bzhiq` gives it, and with bit 62 added. -/
def e241 : Sym := .bin .add .W64 (.var 184) (.lit 4611686018427387903)
def e240 : Sym := .bin .bzhi .W64 e241 (.bin .merge .W8 (.reg .rdx) (.lit 62))
def e242 : Sym := .bin .and .W64 (.lit 4611686018427387872) e241
def e261 (e : Sym) : Sym := .bin .and .W64 e (.lit 4611686018427387900)

/-- The first count. -/
def ct0 : Sym := .load 12 0 4

/-- The larger of the largest so far and the count read. -/
def cmovS : Sym :=
  .ite (.and (.not (.cmp .ult .W32 (loS (.var 267)) ct0)) (.not (.cmp .eq .W32 (loS (.var 267)) ct0))) (loS (.var 267)) ct0

def nx32 : Sym := .bin .add .W64 (.lit 32) (.var 243)
def nx4 : Sym := .bin .add .W64 (.lit 4) (.var 262)
def nx1 : Sym := .bin .add .W64 (.var 266) (.lit 1)

/-- The edges' ghosts. -/
def σA1 : List (Nat × Sym) :=
  [(240, e240), (241, e241), (242, e242), (243, .lit 0), (260, winS (.lit 0))] ++ lanesE 244 16 fun _ ↦ bcS ct0
def σA2 : List (Nat × Sym) :=
  [(240, e240), (261, e261 e241), (262, .lit 0), (263, bcS ct0), (264, bcS ct0), (265, winS (.lit 0))]
def σA3 : List (Nat × Sym) := [(240, e240), (266, .lit 0), (267, ct0), (268, winS (.lit 0))]
def lane32 (j : Nat) : Sym := pmaxS (.var (244 + j)) (.load 12 (8 * j) 8)
def σB : List (Nat × Sym) := [(243, nx32), (260, winS nx32)] ++ lanesE 244 16 lane32
def σB' : List (Nat × Sym) := lanesE 244 16 lane32
def σC : List (Nat × Sym) := lanesE 269 4 fun j ↦
  pmaxS (pmaxS (.var (244 + j)) (.var (248 + j))) (pmaxS (.var (252 + j)) (.var (256 + j)))
def σD : List (Nat × Sym) := [(273, pmaxS (.var 269) (.var 271)), (274, pmaxS (.var 270) (.var 272))]
def redD : Sym := redS (.var 273) (.var 274)
def σE2 : List (Nat × Sym) := [(266, .var 242), (267, redD), (268, winS (.var 242))]
def σE3 : List (Nat × Sym) :=
  [(261, e261 (.var 241)), (262, .var 242), (263, bcS redD), (264, bcS redD), (265, winS (.var 242))]
def σF : List (Nat × Sym) :=
  [(262, nx4), (263, pmaxS (.var 263) (.load 12 0 8)), (264, pmaxS (.var 264) (.load 12 8 8)), (265, winS nx4)]
def σF' : List (Nat × Sym) := [(263, pmaxS (.var 263) (.load 12 0 8)), (264, pmaxS (.var 264) (.load 12 8 8))]
def redG : Sym := redS (.var 263) (.var 264)
def σG2 : List (Nat × Sym) := [(266, .var 261), (267, redG), (268, winS (.var 261))]
def σHd : List (Nat × Sym) := [(266, nx1), (267, cmovS), (268, winS nx1)]

/-- The frame's ranges that 1320's leaves write. -/
def lim1320 : List (Nat × Nat × Nat) := [(0, 176, 592), (0, 2456, 2648)]

end

public section

/-! ## The edges -/

theorem mx_edges1 :
    edgeOk2 [(275, .lit 0)] c1320 c2854 12 wv1320.S0 limE = true ∧
    edgeOk2 [] c1320 (born12 c2767) 12 wv1320.S1 limE = true ∧
    edgeOk2 [(275, ct0)] (born12 c2767) c2854 12 wv2767.S0 limE = true ∧
    edgeOk2 σA1 (born12 c2767) (born12 c2805) 12 wv2767.S1 limE = true ∧
    edgeOk2 σA2 (born12 c2767) (born12 c2833) 12 wv2767.S2 limE = true ∧
    edgeOk2 σA3 (born12 c2767) (born12 c2846) 12 wv2767.S3 limE = true := by
  heavy_decide

theorem mx_edges2 :
    edgeOk2 σB (born12 c2805) (born12 c2805) 12 wv2805.S0 limE = true ∧
    edgeOk2 σB' (born12 c2805) c2813 12 wv2805.S0 limE = true ∧
    edgeOk2 σC c2813 c2816 12 wv2813.S0 limE = true ∧ edgeOk2 σD c2816 c2818 12 wv2816.S0 limE = true := by
  heavy_decide

theorem mx_edges3 :
    edgeOk2 [(275, redD)] c2818 c2854 12 wv2818.S0 limE = true ∧
    edgeOk2 σE2 c2818 (born12 c2846) 12 wv2818.S1 limE = true ∧
    edgeOk2 σE3 c2818 (born12 c2833) 12 wv2818.S2 limE = true ∧
    edgeOk2 σF (born12 c2833) (born12 c2833) 12 wv2833.S0 limE = true ∧
    edgeOk2 σF' (born12 c2833) c2838 12 wv2833.S0 limE = true ∧
    edgeOk2 [(275, redG)] c2838 c2854 12 wv2838.S0 limE = true ∧
    edgeOk2 σG2 c2838 (born12 c2846) 12 wv2838.S0 limE = true ∧
    edgeOk2 σHd (born12 c2846) (born12 c2846) 12 wv2846.S0 limE = true ∧
    edgeOk2 [(275, cmovS)] (born12 c2846) c2854 12 wv2846.S0 limE = true := by
  heavy_decide

theorem mx_writes :
    writesWithin wv1320.S0 lim1320 = true ∧ writesWithin wv1320.S1 lim1320 = true ∧
    writesWithin wv2767.S0 [] = true ∧ writesWithin wv2767.S1 [] = true ∧ writesWithin wv2767.S2 [] = true ∧
    writesWithin wv2767.S3 [] = true ∧ writesWithin wv2805.S0 [] = true ∧ writesWithin wv2813.S0 [] = true ∧
    writesWithin wv2816.S0 [] = true ∧ writesWithin wv2818.S0 [] = true ∧ writesWithin wv2818.S1 [] = true ∧
    writesWithin wv2818.S2 [] = true ∧ writesWithin wv2833.S0 [] = true ∧ writesWithin wv2838.S0 [] = true ∧
    writesWithin wv2846.S0 [] = true := by
  heavy_decide

/-- The new lanes, one at a time. -/
theorem mx_lanes : (∀ j < 16, sv σA1 (244 + j) = bcS ct0) ∧ (∀ j < 16, sv σB (244 + j) = lane32 j) ∧
    (∀ j < 16, sv σB' (244 + j) = lane32 j) ∧ ∀ j < 4, sv σC (269 + j) =
      pmaxS (pmaxS (.var (244 + j)) (.var (248 + j))) (pmaxS (.var (252 + j)) (.var (256 + j))) := by
  heavy_decide

theorem cutX_mx : CutX c1320 [] ∧ CutX (born12 c2767) [(183, 4)] ∧ CutX (born12 c2805) [(260, 128)] ∧ CutX c2813 [] ∧
    CutX c2816 [] ∧ CutX c2818 [] ∧ CutX (born12 c2833) [(265, 16)] ∧ CutX c2838 [] ∧
    CutX (born12 c2846) [(268, 4)] ∧ CutX c2854 [] :=
  ⟨⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩⟩

/-! ## The bytes that stay -/

section
variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop}

/-- **Writes to the frame off the `Run` and the `Mem`, or to the result, leave `KRun`'s bytes.** -/
theorem krun_lim (he : Entry c) (hX : XOff c X R) {A : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : AtX k c X A P g st)
    {L : List (Nat × Nat × Nat)} (hL : (L.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 2904) &&
      (decide (q.2.2 ≤ 808) || decide (2264 ≤ q.2.1))) || (q.1 == 1 && decide (q.2.2 ≤ 296))) = true)
    (a : BitVec 64) (h : InLim (A.envAt k g st.data) L a) :
    (scratchRet c.m0 (c.S + frameSize) a ∨ InRange c.res 296 a) ∧ ¬KRun c R a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq := List.all_eq_true.mp hL q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hT.rs.trans (List.append_assoc _ _ _)
  have hF : frameSize = 2896 := rfl
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  have hrn : NoWrap c.res 296 := (he.ok.clean_of_area he.res).1
  have apart_in : ∀ {x y : BitVec 64} {m n : Nat}, Apart x m y n → NoWrap x m → NoWrap y n → ∀ {p}, InRange x m p →
      ¬InRange y n p := fun hap hx hy p h1 h2 ↦ by
    unfold NoWrap at hx hy
    unfold Apart at hap
    rw [inRange_iff hx] at h1
    rw [inRange_iff hy] at h2
    omega
  have hvn : NoWrap c.vec 24 := (he.ok.clean_of_area he.vec).1
  have h17 : g 17 = c.fr.base := hA.fixed.base_eq.trans rfl
  have hin : InRange c.fr.base (frameSize + 8) a ∧ (∀ j, 808 ≤ j → j < 2264 → a ≠ c.fr.base + BitVec.ofNat 64 j) ∨
      InRange c.res 296 a := by
    rcases hq with ⟨⟨e, h3⟩, h4⟩ | ⟨e, h3⟩
    · rw [e] at hb
      rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq, h17] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hfn' := hfn
      unfold NoWrap at hfn'
      refine .inl ⟨by rw [inRange_iff hfn]; omega, fun j j1 j2 e ↦ ?_⟩
      rw [e, toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    · rw [e] at hb
      have hb' : (A.regions g)[1]? = some (b, sz) := hb
      rw [Cut.regions_get, hrs, List.getElem?_append_left (by decide)] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      rw [show g Reg64.rdi.idx = c.res from hA.fixed.regs .rdi] at h1 h2
      exact .inr ((inRange_iff hrn).mpr (by omega))
  rcases hin with ⟨h1, h2⟩ | h1
  · have hs := he.ok.frame_scratch h1
    refine ⟨.inl hs, fun hk ↦ ?_⟩
    rcases hk with ⟨j, j1, j2, e⟩ | hk | hk
    · exact h2 j j1 j2 e
    · exact apart_in (he.ok.area_frame he.vec) hfn hvn h1 hk
    · exact (hX.read a hk).2.1 hs
  · refine ⟨.inr h1, fun hk ↦ ?_⟩
    rcases hk with ⟨j, j1, j2, e⟩ | hk | hk
    · exact apart_in (Apart.symm' (he.ok.area_frame he.res)) hrn hfn h1 (by
        rw [e]; exact ProverX64V3Clmul.Hints.inRange_off0 (show j < frameSize + 8 by omega))
    · exact apart_in he.args.2.2.1 hrn hvn h1 hk
    · exact hX.readRes a hk h1

end

/-! ## Windows -/

section
variable [Kraken.Labels] {E : Env} {e : Sym} {i : Nat}

/-- A window's base. -/
theorem winS_eval (h : e.eval E = BitVec.ofNat 64 i) :
    (winS e).eval E = E.vars 183 + BitVec.ofNat 64 (4 * (i + 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.vars 183) (BinOp.apply .mul .W64 (e.eval E) (BitVec.ofNat 64 4)))
    (BitVec.ofNat 64 4) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [h, ← BitVec.ofNat_mul, addr_add, show i * 4 + 4 = 4 * (i + 1) by ring]

/-- The code's addresses in a window: 4 bytes below its base. -/
theorem winAt_eval {j : Nat} {w : BitVec 64} (hj : E.vars j = BitVec.ofNat 64 i)
    (hw : w = E.vars 183 + BitVec.ofNat 64 (4 * (i + 1))) (hr : E.base 12 = w) :
    ∀ q ∈ winAt j, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h1 : BinOp.apply .mul .W64 (E.vars j) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (4 * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hj, ← BitVec.ofNat_mul, Nat.mul_comm]
  have h2 : E.vars 183 + BitVec.ofNat 64 (4 * i) = w + BitVec.ofInt 64 (-4) := by
    rw [hw, show 4 * (i + 1) = 4 * i + 4 by ring, ← addr_add, BitVec.add_assoc,
      show BitVec.ofNat 64 4 + BitVec.ofInt 64 (-4) = 0#64 by decide, BitVec.add_zero]
  intro q hq
  simp only [winAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (E.vars 183) (BinOp.apply .mul .W64 (E.vars j) (BitVec.ofNat 64 4)) = E.base 12 + _
    rw [h1, hr, ← h2]
    simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars j) (BitVec.ofNat 64 4)) (E.vars 183) = E.base 12 + _
    rw [h1, hr, ← h2]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _

end

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {bl : List Region} {g0 g : Nat → BitVec 64}
  {d1 : MachineData} {K : BitVec 64 → Prop} {n : Nat} {bc : Nat → Nat} {st st' : MachineState}

/-- **The bytes of the counts after the index `i`**: in the function's block, not wrapping. -/
theorem CtH.win (hC : CtH g0 d1.dmem bl n bc) {σ' : RtState} {d : MachineData} (hrt : RtX c X Lr σ' bl d) {s t : Nat}
    (ht : 0 < t) (h : s + t ≤ n) : ∃ Y ∈ bl, NoWrap (g0 183 + BitVec.ofNat 64 (4 * s)) (4 * t) ∧
      ∀ u < 4 * t, InRange Y.1 Y.2 (g0 183 + BitVec.ofNat 64 (4 * s) + BitVec.ofNat 64 u) := by
  obtain ⟨cap, h1, h2⟩ := hC.blk (by omega)
  obtain ⟨-, hnw, -⟩ := hrt.at'.2.1.2.2 _ ((hrt.live _).mpr (.inl h2))
  have hnw' : (g0 183).toNat + 4 * cap ≤ 2 ^ 64 := hnw
  refine ⟨_, h2, ?_, fun u hu ↦ ?_⟩
  · unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [addr_add]
    exact ProverX64V3Clmul.Hints.inRange_off0 (show 4 * s + u < 4 * cap by omega)

/-- **An edge to a cut with a window** at the counts after the index `i` (ghost `j`), `t` counts (ghost `w`). -/
theorem win_edge (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hC : CtH g0 d1.dmem bl n bc) {A B : Cut2}
    {mA : List (Nat × Nat)} (hT : CutX A mA) {w j t i : Nat} (hN : CutX B [(w, 4 * t)]) (hborn : B.born = [12])
    (haB : B.aliases = winAt j) (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (233 ≤ q.1)) = true) (hA : AtX k c X A (PG c X Lr K g0 d1 bl) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B 12 S limE = true) (hW : writesWithin S [] = true) (ht : 0 < t) (hi : i + 1 + t ≤ n)
    (hj : gOf σ (A.envAt k g st.data) j = BitVec.ofNat 64 i)
    (hw : gOf σ (A.envAt k g st.data) w = g 183 + BitVec.ofNat 64 (4 * (i + 1))) :
    AtX k c X B (PG c X Lr K g0 d1 bl) (gOf σ (A.envAt k g st.data)) st' := by
  have hP : PG c X Lr K g0 d1 bl g st.data := hA.p
  have h183 : g 183 = g0 183 := hP.ghosts 183 (by decide)
  have hb12 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 12 = gOf σ (A.envAt k g st.data) w := by
    refine Env.base_eq (n := 4 * t) ?_
    show (B.regions _)[12]? = _
    rw [Cut.regions_get, hN.rs]
    rfl
  refine edge_X he hX hT hN hσ hA hm hpc hok hW (fun a h ↦ (no_lim h).elim) (fun σ' hrt ↦ ?_) ?_
    fun q hq ↦ .inl (hbB ▸ hq)
  · obtain ⟨Y, hY, h1, h2⟩ := hC.win hrt ht hi
    exact fresh_X he hl hT hA hN.rs hborn (fun j hj ↦ new_ghosts hσ _ hj) (by omega) hrt hY
      (by rw [hw, h183]; exact h1) (by rw [hw, h183]; exact h2)
  · rw [haB]
    exact winAt_eval hj (hw.trans (congrArg (· + BitVec.ofNat 64 (4 * (i + 1)))
      (new_ghosts hσ (A.envAt k g st.data) (show 183 < 233 by decide)).symm)) hb12

/-- **An edge without a window.** -/
theorem flat_edge (he : Entry c) (hX : XOff c X R) {A B : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA)
    (hN : CutX B []) (haB : B.aliases = []) (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (233 ≤ q.1)) = true) (hA : AtX k c X A (PG c X Lr K g0 d1 bl) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B 12 S limE = true) {L : List (Nat × Nat × Nat)} (hW : writesWithin S L = true)
    (hL : ∀ a, InLim (A.envAt k g st.data) L a → (scratchRet c.m0 (c.S + frameSize) a ∨ InRange c.res 296 a) ∧ ¬K a) :
    AtX k c X B (PG c X Lr K g0 d1 bl) (gOf σ (A.envAt k g st.data)) st' :=
  edge_X he hX hT hN hσ hA hm hpc hok hW hL
    (fun _ _ ↦ fresh2_none (by rw [hN.rs]; decide)) (fun q hq ↦ by rw [haB] at hq; cases hq)
    fun q hq ↦ .inl (hbB ▸ hq)

/-- **What a window holds.** -/
theorem rd_win (hC : CtH g0 d1.dmem bl n bc) {d : MachineData} (hP : PG c X Lr K g0 d1 bl g d) {s t : Nat}
    (h : s + t < n) : WordAt d.dmem (g 183 + BitVec.ofNat 64 (4 * s) + BitVec.ofNat 64 (4 * t)) 4 (bc (s + t)) := by
  obtain ⟨σ', hrt⟩ := hP.rt
  obtain ⟨Y, hY, -, h2⟩ := hC.win hrt (s := s + t) (t := 1) (by decide) (by omega)
  rw [hP.ghosts 183 (by decide), addr_add, show 4 * s + 4 * t = 4 * (s + t) by ring]
  exact (hC.cnt _ h).of_agree fun u hu ↦ hP.same _ (.inr ⟨Y, hY, h2 u (by omega)⟩)

/-- A lane of a window: two counts. -/
theorem rd_lane (hC : CtH g0 d1.dmem bl n bc) {B : Cut2} {w sz : Nat} (hrs : B.rs = rs2 ++ [(w, sz)])
    (hP : PG c X Lr K g0 d1 bl g st.data) {s o : Nat} (hw : g w = g 183 + BitVec.ofNat 64 (4 * s))
    (h : s + 2 * o + 1 < n) :
    mx ((B.envAt k g st.data).load 12 (8 * o) 8) = max (bc (s + 2 * o)) (bc (s + (2 * o + 1))) := by
  have hb12 : (B.envAt k g st.data).base 12 = g w := by
    refine Env.base_eq (n := sz) ?_
    show (B.regions g)[12]? = _
    rw [Cut.regions_get, hrs]
    rfl
  refine mx_load ?_ ?_ <;> rw [hb12, hw]
  · have := rd_win hC hP (s := s) (t := 2 * o) (by omega)
    rw [show 4 * (2 * o) = 8 * o by ring] at this
    exact this
  · have := rd_win hC hP (s := s) (t := 2 * o + 1) (by omega)
    rw [show 4 * (2 * o + 1) = 8 * o + 4 by ring] at this
    exact this

/-- One count of a window. -/
theorem rd_one (hC : CtH g0 d1.dmem bl n bc) {B : Cut2} {w sz : Nat} (hrs : B.rs = rs2 ++ [(w, sz)])
    (hP : PG c X Lr K g0 d1 bl g st.data) {s : Nat} (hw : g w = g 183 + BitVec.ofNat 64 (4 * s)) (h : s < n) :
    (ct0.eval (B.envAt k g st.data)).toNat = bc s ∧ bc s < 2 ^ 32 := by
  have hb12 : (B.envAt k g st.data).base 12 = g w := by
    refine Env.base_eq (n := sz) ?_
    show (B.regions g)[12]? = _
    rw [Cut.regions_get, hrs]
    rfl
  refine load4 ?_
  rw [hb12, hw]
  exact rd_win hC hP (s := s) (t := 0) h

/-! ## The loops -/

/-- **The largest count found**, at 2854. -/
@[expose] def MaxDone (k : Nat) (c : Call) (X K : BitVec 64 → Prop) (Lr : Others) (bl : List Region) (g0 : Nat → BitVec 64) (d1 : MachineData)
    (n : Nat) (bc : Nat → Nat) (st : MachineState) : Prop :=
  ∃ g, AtX k c X c2854 (PG c X Lr K g0 d1 bl) g st ∧ (g 275).toNat = pm bc n

omit [Host] in
/-- One index more, on 64 bits. -/
theorem idx_add {x y : Nat} {a b : BitVec 64} (ha : a = BitVec.ofNat 64 x) (hb : b = BitVec.ofNat 64 y) :
    BinOp.apply .add .W64 a b = BitVec.ofNat 64 (x + y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, hb, BitVec.ofNat_add]

/-- `cmp`/`jne` on two indices. -/
theorem ne_eval [Kraken.Labels] {E : Env} {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x)
    (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  show CmpOp.apply .eq .W64 (a.eval E) (b.eval E) = _
  rw [ha, hb, cmp_eq_nat hx hy]

omit [Host] in
theorem not_eval [Kraken.Labels] {E : Env} {b : SBool} {p : Prop} [Decidable p] (h : b.eval E = decide p) :
    (SBool.not b).eval E = !decide p := by
  show (!b.eval E) = _
  rw [h]

/-- **One count at a time** (2846), from the index `i`. -/
theorem loop1 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hC : CtH g0 d1.dmem bl n bc) :
    ∀ fuel i g st, n - 1 - i ≤ fuel → i + 1 < n → g 240 = BitVec.ofNat 64 (n - 1) → g 266 = BitVec.ofNat 64 i →
      (g 267).toNat = pm bc (i + 1) → g 268 = g 183 + BitVec.ofNat 64 (4 * (i + 1)) →
      AtX k c X (born12 c2846) (PG c X Lr K g0 d1 bl) g st →
      Eventually (step1 Host.exe) (MaxDone k c X K Lr bl g0 d1 n bc) st := by
  obtain ⟨-, -, -, -, -, -, -, o1, o2⟩ := mx_edges3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w⟩ := mx_writes
  obtain ⟨-, -, -, -, -, -, -, -, x1, x2⟩ := cutX_mx
  have hlt := hC.lt
  intro fuel
  induction fuel with
  | zero => intro i g st hf hi; omega
  | succ fuel ih =>
  intro i g st hf hi h240 h266 h267 h268 hA
  have hP : PG c X Lr K g0 d1 bl g st.data := hA.p
  obtain ⟨r1, r2⟩ := rd_one (k := k) (st := st) hC (B := born12 c2846) (w := 268) (sz := 4) rfl hP h268 hi
  have l1 : ((loS (.var 267)).eval ((born12 c2846).envAt k g st.data)).toNat = pm bc (i + 1) := by
    rw [loS_nat, show ((Sym.var 267).eval ((born12 c2846).envAt k g st.data)) = g 267 from rfl, ← h267]
    refine Nat.mod_eq_of_lt ?_
    rw [h267]
    exact pm_lt (by decide) fun u hu ↦ by
      have h := rd_win hC hP (s := u) (t := 0) (by omega)
      have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt st.data.dmem
        (g 183 + BitVec.ofNat 64 (4 * u) + BitVec.ofNat 64 (4 * 0)) 4
      rw [h.2] at this
      exact this
  have l2 : pm bc (i + 1) < 2 ^ 32 := by
    rw [← l1, loS_nat]
    exact Nat.mod_lt _ (by decide)
  have hv : (cmovS.eval ((born12 c2846).envAt k g st.data)).toNat = pm bc (i + 2) := by
    unfold cmovS
    rw [cmovS_nat (by rw [l1]; exact l2) (by rw [r1]; exact r2), l1, r1]
    rfl
  have hn1 : nx1.eval ((born12 c2846).envAt k g st.data) = BitVec.ofNat 64 (i + 1) := idx_add h266 rfl
  have hc := not_eval (ne_eval (E := (born12 c2846).envAt k g st.data) (a := .var 240) (b := nx1) h240 hn1 (by omega) (by omega))
  refine At2.walk hp hA wv2846 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
    trivial⟩
  · have h1 := hc.symm.trans hc'.1
    have h1 : n - 1 ≠ i + 1 := fun h ↦ by rw [decide_eq_true h] at h1; exact absurd h1 (by decide)
    have g68 : gOf σHd ((born12 c2846).envAt k g st.data) 268 = g 183 + BitVec.ofNat 64 (4 * (i + 1 + 1)) := winS_eval hn1
    have hB := win_edge he hl hX hC x1 (j := 266) (t := 1) (i := i + 1) x1 rfl rfl rfl (σ := σHd) (by decide) hA hm' hpc o1 w
      (by decide) (by omega) hn1 g68
    exact ih (i + 1) (gOf σHd ((born12 c2846).envAt k g st.data)) st' (by omega) (by omega) h240 hn1 hv g68 hB
  · have h1 := hc.symm.trans hc'.1
    have h1 : n - 1 = i + 1 := Classical.byContradiction fun h ↦ by rw [decide_eq_false h] at h1; exact absurd h1 (by decide)
    refine .done _ ⟨_, flat_edge he hX x1 x2 rfl rfl (σ := [(275, cmovS)]) (by decide) hA hm' hpc o2 w
      (fun a h ↦ (no_lim h).elim), ?_⟩
    show (cmovS.eval ((born12 c2846).envAt k g st.data)).toNat = _
    rw [hv, show n = i + 2 by omega]

/-- **Four counts at a time** (2833, 2838), from the index `i` to `(n - 1) / 4 * 4`. -/
theorem loop4 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hC : CtH g0 d1.dmem bl n bc) :
    ∀ fuel i g st, n - 1 - i ≤ fuel → i % 4 = 0 → i + 4 ≤ (n - 1) / 4 * 4 → g 240 = BitVec.ofNat 64 (n - 1) →
      g 261 = BitVec.ofNat 64 ((n - 1) / 4 * 4) → g 262 = BitVec.ofNat 64 i →
      max (mx (g 263)) (mx (g 264)) = pm bc (i + 1) → g 265 = g 183 + BitVec.ofNat 64 (4 * (i + 1)) →
      AtX k c X (born12 c2833) (PG c X Lr K g0 d1 bl) g st →
      Eventually (step1 Host.exe) (MaxDone k c X K Lr bl g0 d1 n bc) st := by
  obtain ⟨-, -, -, o1, o2, o3, o4, -⟩ := mx_edges3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w1, w2, -⟩ := mx_writes
  obtain ⟨-, -, -, -, -, -, x1, x2, x3, x4⟩ := cutX_mx
  have hlt := hC.lt
  intro fuel
  induction fuel with
  | zero => intro i g st hf hi4 hi; omega
  | succ fuel ih =>
  intro i g st hf hi4 hi h240 h261 h262 hmax h265 hA
  have hP : PG c X Lr K g0 d1 bl g st.data := hA.p
  have q0 := rd_lane (k := k) (st := st) hC (B := born12 c2833) (w := 265) (sz := 16) rfl hP (s := i + 1) (o := 0) h265 (by omega)
  have q1 := rd_lane (k := k) (st := st) hC (B := born12 c2833) (w := 265) (sz := 16) rfl hP (s := i + 1) (o := 1) h265 (by omega)
  have hv : max (mx ((pmaxS (.var 263) (.load 12 0 8)).eval ((born12 c2833).envAt k g st.data)))
      (mx ((pmaxS (.var 264) (.load 12 8 8)).eval ((born12 c2833).envAt k g st.data))) = pm bc (i + 4 + 1) := by
    rw [mx_pmaxS, mx_pmaxS]
    have e0 : mx ((Sym.load 12 0 8).eval ((born12 c2833).envAt k g st.data)) = _ := q0
    have e1 : mx ((Sym.load 12 8 8).eval ((born12 c2833).envAt k g st.data)) = _ := q1
    rw [e0, e1, show i + 4 + 1 = (i + 1 + 2) + 2 by ring, pm_two, pm_two, ← hmax]
    show max (max (mx (g 263)) (max (bc (i + 1 + 2 * 0)) (bc (i + 1 + (2 * 0 + 1)))))
      (max (mx (g 264)) (max (bc (i + 1 + 2 * 1)) (bc (i + 1 + (2 * 1 + 1))))) = _
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd]
    omega
  have hn1 : nx4.eval ((born12 c2833).envAt k g st.data) = BitVec.ofNat 64 (i + 4) := by
    rw [Nat.add_comm]; exact idx_add rfl h262
  have hc := not_eval (ne_eval (E := (born12 c2833).envAt k g st.data) (a := .var 261) (b := nx4) h261 hn1 (by omega) (by omega))
  refine At2.walk hp hA wv2833 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
    trivial⟩
  · have h1 := hc.symm.trans hc'.1
    have h1 : (n - 1) / 4 * 4 ≠ i + 4 := fun h ↦ by rw [decide_eq_true h] at h1; exact absurd h1 (by decide)
    have g65 : gOf σF ((born12 c2833).envAt k g st.data) 265 = g 183 + BitVec.ofNat 64 (4 * (i + 4 + 1)) := winS_eval hn1
    have hB := win_edge he hl hX hC x1 (j := 262) (t := 4) (i := i + 4) x1 rfl rfl rfl (σ := σF) (by decide) hA hm' hpc o1 w1
      (by decide) (by omega) hn1 g65
    exact ih (i + 4) (gOf σF ((born12 c2833).envAt k g st.data)) st' (by omega) (by omega) (by omega) h240 h261 hn1 hv g65 hB
  · have h1 := hc.symm.trans hc'.1
    have h1 : (n - 1) / 4 * 4 = i + 4 := Classical.byContradiction fun h ↦ by
      rw [decide_eq_false h] at h1; exact absurd h1 (by decide)
    have hB := flat_edge he hX x1 x2 rfl rfl (σ := σF') (by decide) hA hm' hpc o2 w1 (fun a h ↦ (no_lim h).elim)
    generalize hg' : gOf σF' ((born12 c2833).envAt k g st.data) = g' at hB
    have h240' : g' 240 = BitVec.ofNat 64 (n - 1) := by rw [← hg']; exact h240
    have h261' : g' 261 = BitVec.ofNat 64 (i + 4) := by rw [← hg', ← h1]; exact h261
    have hred : (redG.eval (c2838.envAt k g' st'.data)).toNat = pm bc (i + 4 + 1) := by
      unfold redG
      rw [redS_nat, ← hv, ← hg']
      rfl
    have hc2 := ne_eval (E := c2838.envAt k g' st'.data) (a := .var 240) (b := .var 261) h240' h261' (by omega) (by omega)
    refine At2.walk hp hB wv2838 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨hm2, hc3, hpc2⟩ ↦ ?_, fun s ⟨hm2, hc3, hpc2⟩ ↦ ?_,
      trivial⟩
    · have h2 := of_decide_eq_true (hc2.symm.trans hc3.1)
      refine .done _ ⟨_, flat_edge he hX x2 x4 rfl rfl (σ := [(275, redG)]) (by decide) hB hm2 hpc2 o3 w2
        (fun a h ↦ (no_lim h).elim), ?_⟩
      show (redG.eval (c2838.envAt k g' st'.data)).toNat = _
      rw [hred, show n = i + 4 + 1 by omega]
    · have h2 := of_decide_eq_false (hc2.symm.trans hc3.1)
      have g68 : gOf σG2 (c2838.envAt k g' st'.data) 268 = g' 183 + BitVec.ofNat 64 (4 * (i + 4 + 1)) := winS_eval h261'
      have hB2 := win_edge he hl hX hC x2 (B := born12 c2846) (j := 266) (t := 1) (i := i + 4) x3 rfl rfl rfl (σ := σG2)
        (by decide) hB hm2 hpc2 o4 w2 (by decide) (by omega) h261' g68
      exact loop1 hp he hl hX hC _ (i + 4) (gOf σG2 (c2838.envAt k g' st'.data)) s (Nat.le_refl _) (by omega) h240' h261' hred g68 hB2

/-- **32 counts at a time** (2805 to 2818), from the index `i` to `(n - 1) / 32 * 32`. -/
theorem loop32 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hC : CtH g0 d1.dmem bl n bc) :
    ∀ fuel i g st, n - 1 - i ≤ fuel → i % 32 = 0 → i + 32 ≤ (n - 1) / 32 * 32 → g 240 = BitVec.ofNat 64 (n - 1) →
      g 241 = BitVec.ofNat 64 (n - 1 + 2 ^ 62) → g 242 = BitVec.ofNat 64 ((n - 1) / 32 * 32) → g 243 = BitVec.ofNat 64 i →
      pm (fun j ↦ mx (g (244 + j))) 16 = pm bc (i + 1) → g 260 = g 183 + BitVec.ofNat 64 (4 * (i + 1)) →
      AtX k c X (born12 c2805) (PG c X Lr K g0 d1 bl) g st →
      Eventually (step1 Host.exe) (MaxDone k c X K Lr bl g0 d1 n bc) st := by
  obtain ⟨o1, o2, o3, o4⟩ := mx_edges2
  obtain ⟨o5, o6, o7, -⟩ := mx_edges3
  obtain ⟨-, -, -, -, -, -, w1, w2, w3, w4, w5, w6, -⟩ := mx_writes
  obtain ⟨-, -, x1, x2, x3, x4, x5, -, x6, x7⟩ := cutX_mx
  obtain ⟨-, hs1, hs2, hs3⟩ := mx_lanes
  have hlt := hC.lt
  intro fuel
  induction fuel with
  | zero => intro i g st hf hi4 hi; omega
  | succ fuel ih =>
  intro i g st hf hi32 hi h240 h241 h242 h243 hmax h260 hA
  have hP : PG c X Lr K g0 d1 bl g st.data := hA.p
  have hv : pm (fun j ↦ mx ((lane32 j).eval ((born12 c2805).envAt k g st.data))) 16 = pm bc (i + 32 + 1) := by
    have e : pm (fun j ↦ mx ((lane32 j).eval ((born12 c2805).envAt k g st.data))) 16 =
        pm (fun j ↦ max (mx (g (244 + j))) (max (bc (i + 1 + 2 * j)) (bc (i + 1 + (2 * j + 1))))) 16 :=
      pm_congr fun j hj ↦ by
        unfold lane32
        rw [mx_pmaxS]
        exact congrArg (max (mx (g (244 + j)))) (rd_lane (k := k) (st := st) hC (B := born12 c2805) (w := 260) (sz := 128)
          rfl hP (s := i + 1) (o := j) h260 (by omega))
    rw [e, pm_max, hmax, pm_pairs (fun u ↦ bc (i + 1 + u)) 16, ← pm_add, show i + 1 + 2 * 16 = i + 32 + 1 by ring]
  have hn1 : nx32.eval ((born12 c2805).envAt k g st.data) = BitVec.ofNat 64 (i + 32) := by
    rw [Nat.add_comm]; exact idx_add rfl h243
  have hc := not_eval (ne_eval (E := (born12 c2805).envAt k g st.data) (a := .var 242) (b := nx32) h242 hn1 (by omega) (by omega))
  refine At2.walk hp hA wv2805 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
    trivial⟩
  · have h1 := hc.symm.trans hc'.1
    have h1 : (n - 1) / 32 * 32 ≠ i + 32 := fun h ↦ by rw [decide_eq_true h] at h1; exact absurd h1 (by decide)
    have g60 : gOf σB ((born12 c2805).envAt k g st.data) 260 = g 183 + BitVec.ofNat 64 (4 * (i + 32 + 1)) := winS_eval hn1
    have hB := win_edge he hl hX hC x1 (j := 243) (t := 32) (i := i + 32) x1 rfl rfl rfl (σ := σB) (by decide) hA hm' hpc o1
      w1 (by decide) (by omega) hn1 g60
    refine ih (i + 32) (gOf σB ((born12 c2805).envAt k g st.data)) st' (by omega) (by omega) (by omega) h240 h241 h242 hn1 ?_ g60 hB
    rw [← hv]
    exact pm_congr fun j hj ↦ by unfold gOf; rw [hs1 j hj]
  · have h1 := hc.symm.trans hc'.1
    have h1 : (n - 1) / 32 * 32 = i + 32 := Classical.byContradiction fun h ↦ by
      rw [decide_eq_false h] at h1; exact absurd h1 (by decide)
    have hB := flat_edge he hX x1 x2 rfl rfl (σ := σB') (by decide) hA hm' hpc o2 w1 (fun a h ↦ (no_lim h).elim)
    generalize hg' : gOf σB' ((born12 c2805).envAt k g st.data) = g1 at hB
    have a240 : g1 240 = BitVec.ofNat 64 (n - 1) := by rw [← hg']; exact h240
    have a241 : g1 241 = BitVec.ofNat 64 (n - 1 + 2 ^ 62) := by rw [← hg']; exact h241
    have a242 : g1 242 = BitVec.ofNat 64 (i + 32) := by rw [← hg', ← h1]; exact h242
    have a244 : pm (fun j ↦ mx (g1 (244 + j))) 16 = pm bc (i + 32 + 1) := by
      rw [← hv, ← hg']
      exact pm_congr fun j hj ↦ by unfold gOf; rw [hs2 j hj]
    -- the four vectors
    refine At2.walk hp hB wv2813 ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
    have hB1 := flat_edge he hX x2 x3 rfl rfl (σ := σC) (by decide) hB hm1 hpc1 o3 w2 (fun a h ↦ (no_lim h).elim)
    generalize hg2 : gOf σC (c2813.envAt k g1 st'.data) = g2 at hB1
    have b240 : g2 240 = BitVec.ofNat 64 (n - 1) := by rw [← hg2]; exact a240
    have b241 : g2 241 = BitVec.ofNat 64 (n - 1 + 2 ^ 62) := by rw [← hg2]; exact a241
    have b242 : g2 242 = BitVec.ofNat 64 (i + 32) := by rw [← hg2]; exact a242
    have b269 : pm (fun j ↦ mx (g2 (269 + j))) 4 = pm bc (i + 32 + 1) := by
      have e : pm (fun j ↦ mx (g2 (269 + j))) 4 =
          pm (fun j ↦ max (max (mx (g1 (244 + j))) (mx (g1 (248 + j)))) (max (mx (g1 (252 + j))) (mx (g1 (256 + j))))) 4 :=
        pm_congr fun j hj ↦ by
          rw [← hg2]
          unfold gOf
          rw [hs3 j hj, mx_pmaxS, mx_pmaxS, mx_pmaxS]
          rfl
      rw [e, pm_max, pm_max, pm_max, ← a244, show (16 : Nat) = 4 + 4 + 4 + 4 from rfl, pm_add _ (4 + 4 + 4), pm_add _ (4 + 4),
        pm_add _ 4]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      omega
    -- the two halves
    refine At2.walk hp hB1 wv2816 ⟨trivial, trivial⟩ ⟨fun s2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    have hB2 := flat_edge he hX x3 x4 rfl rfl (σ := σD) (by decide) hB1 hm2 hpc2 o4 w3 (fun a h ↦ (no_lim h).elim)
    have b273 : max (mx (gOf σD (c2816.envAt k g2 s1.data) 273)) (mx (gOf σD (c2816.envAt k g2 s1.data) 274)) =
        pm bc (i + 32 + 1) := by
      have e3 : mx (gOf σD (c2816.envAt k g2 s1.data) 273) = max (mx (g2 269)) (mx (g2 271)) := mx_pmaxS _ _
      have e4 : mx (gOf σD (c2816.envAt k g2 s1.data) 274) = max (mx (g2 270)) (mx (g2 272)) := mx_pmaxS _ _
      have e5 : pm (fun j ↦ mx (g2 (269 + j))) 4 =
        max (max (max (max 0 (mx (g2 269))) (mx (g2 270))) (mx (g2 271))) (mx (g2 272)) := rfl
      rw [e3, e4, ← b269, e5]
      omega
    generalize hg3 : gOf σD (c2816.envAt k g2 s1.data) = g3 at hB2 b273
    have c240 : g3 240 = BitVec.ofNat 64 (n - 1) := by rw [← hg3]; exact b240
    have c241 : g3 241 = BitVec.ofNat 64 (n - 1 + 2 ^ 62) := by rw [← hg3]; exact b241
    have c242 : g3 242 = BitVec.ofNat 64 (i + 32) := by rw [← hg3]; exact b242
    have hred : (redD.eval (c2818.envAt k g3 s2.data)).toNat = pm bc (i + 32 + 1) := by
      unfold redD
      rw [redS_nat, ← b273]
      rfl
    have hred32 : (redD.eval (c2818.envAt k g3 s2.data)).toNat < 2 ^ 32 := by
      unfold redD redS
      rw [loS_nat]
      exact Nat.mod_lt _ (by decide)
    have hc2 := ne_eval (E := c2818.envAt k g3 s2.data) (a := .var 240) (b := .var 242) c240 c242 (by omega) (by omega)
    refine At2.walk hp hB2 wv2818 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun s ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun s ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
    · have h2 := of_decide_eq_true (hc2.symm.trans hc3.1)
      refine .done _ ⟨_, flat_edge he hX x4 x7 rfl rfl (σ := [(275, redD)]) (by decide) hB2 hm3 hpc3 o5 w4
        (fun a h ↦ (no_lim h).elim), ?_⟩
      show (redD.eval (c2818.envAt k g3 s2.data)).toNat = _
      rw [hred, show n = i + 32 + 1 by omega]
    · have h2 := of_decide_eq_false (hc2.symm.trans hc3.2.1)
      have g68 : gOf σE2 (c2818.envAt k g3 s2.data) 268 = g3 183 + BitVec.ofNat 64 (4 * (i + 32 + 1)) := winS_eval c242
      have hB3 := win_edge he hl hX hC x4 (B := born12 c2846) (j := 266) (t := 1) (i := i + 32) x6 rfl rfl rfl (σ := σE2)
        (by decide) hB2 hm3 hpc3 o6 w5 (by decide) (by omega) c242 g68
      exact loop1 hp he hl hX hC _ (i + 32) (gOf σE2 (c2818.envAt k g3 s2.data)) s (Nat.le_refl _) (by omega) c240 c242 hred g68 hB3
    · have h2 := of_decide_eq_false (hc2.symm.trans hc3.2.1)
      -- four more counts at least
      have h28 : (i + 32) + 4 ≤ (n - 1) / 4 * 4 := by
        refine Classical.byContradiction fun hno ↦ ?_
        have hr : (n - 1) % 32 < 4 := by omega
        have ht : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 241) (.lit 28)) (.lit 0)).eval (c2818.envAt k g3 s2.data) = true := by
          show (low .W8 (ext .W8 (low .W8 (g3 241) &&& low .W8 (BitVec.ofNat 64 28))) == low .W8 (BitVec.ofNat 64 0)) = true
          rw [low_ext, beq_iff_eq]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, toNat_low, toNat_low, toNat_low, c241]
          have := and28 hr
          simp only [show Width.W8.bits = 8 from rfl, BitVec.toNat_ofNat]
          rw [show (n - 1 + 2 ^ 62) % 2 ^ 64 % 2 ^ 8 = (n - 1) % 256 by omega]
          exact this
        exact absurd (ht.symm.trans hc3.1) (by decide)
      have g61 : gOf σE3 (c2818.envAt k g3 s2.data) 261 = BitVec.ofNat 64 ((n - 1) / 4 * 4) := by
        show BinOp.apply .and .W64 (g3 241) (BitVec.ofNat 64 4611686018427387900) = _
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.toNat_and, c241, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n - 1 + 2 ^ 62 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 4611686018427387900 < 2 ^ 64),
          show 4611686018427387900 = 2 ^ 62 - 2 ^ 2 by decide, and_mask (by omega) (by decide), Nat.mod_eq_of_lt (by omega)]
        rfl
      have g65 : gOf σE3 (c2818.envAt k g3 s2.data) 265 = g3 183 + BitVec.ofNat 64 (4 * (i + 32 + 1)) := winS_eval c242
      have hB3 := win_edge he hl hX hC x4 (B := born12 c2833) (j := 262) (t := 4) (i := i + 32) x5 rfl rfl rfl (σ := σE3)
        (by decide) hB2 hm3 hpc3 o7 w6 (by decide) (by omega) c242 g65
      refine loop4 hp he hl hX hC _ (i + 32) (gOf σE3 (c2818.envAt k g3 s2.data)) s (Nat.le_refl _) (by omega) h28 c240 g61 c242 ?_ g65 hB3
      have e : mx ((bcS redD).eval (c2818.envAt k g3 s2.data)) = pm bc (i + 32 + 1) := (mx_bcS hred32).trans hred
      show max (mx ((bcS redD).eval (c2818.envAt k g3 s2.data))) (mx ((bcS redD).eval (c2818.envAt k g3 s2.data))) = _
      rw [e, Nat.max_self]

/-- **The largest count** (1320 to 2854): `run.prof` is `None` (ghost 185). -/
theorem max_run (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hC : CtH g0 d1.dmem bl n bc)
    (h185 : g0 185 = BitVec.ofNat 64 18446744073709551615)
    (hA : AtX k c X c1320 (PG c X Lr (KRun c R) g0 d1 bl) g st) :
    Eventually (step1 Host.exe) (MaxDone k c X (KRun c R) Lr bl g0 d1 n bc) st := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := mx_edges1
  obtain ⟨w1, w2, w3, w4, w5, w6, -⟩ := mx_writes
  obtain ⟨x0, x1, x2, -, -, -, x3, -, x4, x5⟩ := cutX_mx
  have hlt := hC.lt
  have hP := hA.p
  have h84 : g 184 = BitVec.ofNat 64 n := (hP.ghosts 184 (by decide)).trans hC.g184
  have h85 : profNone.eval (c1320.envAt k g st.data) = true := by
    show CmpOp.apply .eq .W64 (g 185) (BitVec.ofNat 64 18446744073709551615) = true
    rw [hP.ghosts 185 (by decide), h185]
    decide
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 184) (.var 184)) (.lit 0)).eval (c1320.envAt k g st.data) =
      decide (n = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 184) (g 184)) (BitVec.ofNat 64 0) = _
    rw [MemDrop.and_self_eq0, h84, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlim := krun_lim he hX x0 hA (L := lim1320) (by decide)
  refine At2.walk hp hA wv1320 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
    fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st' ⟨_, hc', _⟩ ↦ absurd (h85.symm.trans hc'.1) (by decide), trivial⟩
  · have h0 := of_decide_eq_true (hz.symm.trans hc'.1)
    refine .done _ ⟨_, flat_edge he hX x0 x5 rfl rfl (σ := [(275, .lit 0)]) (by decide) hA hm' hpc o1 w1 hlim, ?_⟩
    rw [h0]
    rfl
  have h0 := of_decide_eq_false (hz.symm.trans hc'.1)
  have h183 : g 183 = g0 183 := hP.ghosts 183 (by decide)
  have hB : AtX k c X (born12 c2767) (PG c X Lr (KRun c R) g0 d1 bl) g st' := by
    refine edge_X he hX x0 x1 (σ := []) rfl hA hm' hpc o2 w2 hlim (fun σ' hrt ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ .inl hq
    · obtain ⟨Y, hY, h1, h2⟩ := hC.win hrt (s := 0) (t := 1) (by decide) (by omega)
      rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at h1 h2
      exact fresh_X he hl x0 hA (w := 183) (n := 4) rfl rfl (fun j hj ↦ rfl) (by decide) hrt hY
        (by show NoWrap (g 183) 4; rw [h183]; exact h1)
        (by show ∀ u < 4, InRange _ _ (g 183 + BitVec.ofNat 64 u); rw [h183]; exact h2)
    · obtain rfl := List.mem_singleton.mp hq
      rw [Env.base_eq (show ((born12 c2767).envAt k (gOf [] (c1320.envAt k g st.data)) st'.data).regions[12]? =
        some (g 183, 4) from rfl)]
      exact (BitVec.add_zero _).symm
  have hP' : PG c X Lr (KRun c R) g0 d1 bl g st'.data := hB.p
  obtain ⟨r1, r2⟩ := rd_one (k := k) (st := st') hC (B := born12 c2767) (w := 183) (sz := 4) rfl hP' (s := 0)
    (BitVec.add_zero _).symm (by omega)
  have hpm : pm bc 1 = bc 0 := Nat.max_eq_right (Nat.zero_le _)
  have hbc : mx ((bcS ct0).eval ((born12 c2767).envAt k g st'.data)) = bc 0 := (mx_bcS (by rw [r1]; exact r2)).trans r1
  have v241 : e241.eval ((born12 c2767).envAt k g st'.data) = BitVec.ofNat 64 (n - 1 + 2 ^ 62) := by
    rw [show n - 1 + 2 ^ 62 = n + 4611686018427387903 by omega]
    exact idx_add h84 rfl
  have t241 : (e241.eval ((born12 c2767).envAt k g st'.data)).toNat = n - 1 + 2 ^ 62 := by
    rw [v241, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have v240 : e240.eval ((born12 c2767).envAt k g st'.data) = BitVec.ofNat 64 (n - 1) := bzhi62 (by omega) t241
  have hult : ∀ b, b < 2 ^ 64 → (SBool.not (.cmp .ult .W64 e240 (.lit b))).eval ((born12 c2767).envAt k g st'.data) =
      !decide (n - 1 < b) := fun b hb ↦ not_eval (by
    show CmpOp.apply .ult .W64 (e240.eval _) (BitVec.ofNat 64 b) = _
    rw [v240, ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb])
  have h1c := ne_eval (E := (born12 c2767).envAt k g st'.data) (a := .var 184) (b := .lit 1) h84 rfl (by omega) (by decide)
  have mask : ∀ t ≤ 62, (BitVec.ofNat 64 (n - 1 + 2 ^ 62)).toNat &&& (2 ^ 62 - 2 ^ t) = (n - 1) / 2 ^ t * 2 ^ t := fun t ht ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), and_mask (by omega) ht]
  refine At2.walk hp hB wv2767 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun s ⟨hm2, hc2, hpc2⟩ ↦ ?_,
    fun s ⟨hm2, hc2, hpc2⟩ ↦ ?_, fun s ⟨hm2, hc2, hpc2⟩ ↦ ?_, fun s ⟨hm2, hc2, hpc2⟩ ↦ ?_, trivial⟩
  · have h1 := of_decide_eq_true (h1c.symm.trans hc2.1)
    refine .done _ ⟨_, flat_edge he hX x1 x5 rfl rfl (σ := [(275, ct0)]) (by decide) hB hm2 hpc2 o3 w3
      (fun a h ↦ (no_lim h).elim), ?_⟩
    show (ct0.eval ((born12 c2767).envAt k g st'.data)).toNat = _
    rw [r1, h1, hpm]
  · have h32 : 32 ≤ n - 1 := Classical.byContradiction fun h ↦ by
      have h' := (hult 32 (by decide)).symm.trans hc2.1
      rw [decide_eq_true (by omega : n - 1 < 32)] at h'
      exact absurd h' (by decide)
    have g60 : gOf σA1 ((born12 c2767).envAt k g st'.data) 260 = g 183 + BitVec.ofNat 64 (4 * (0 + 1)) := winS_eval rfl
    have g42 : gOf σA1 ((born12 c2767).envAt k g st'.data) 242 = BitVec.ofNat 64 ((n - 1) / 32 * 32) := by
      show BinOp.apply .and .W64 (BitVec.ofNat 64 4611686018427387872) (e241.eval _) = _
      rw [v241]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.toNat_and, Nat.and_comm, BitVec.toNat_ofNat (x := 4611686018427387872),
        Nat.mod_eq_of_lt (by decide : 4611686018427387872 < 2 ^ 64), show 4611686018427387872 = 2 ^ 62 - 2 ^ 5 by decide,
        mask 5 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    have hB2 := win_edge he hl hX hC x1 (B := born12 c2805) (j := 243) (t := 32) (i := 0) x2 rfl rfl rfl (σ := σA1)
      (by decide) hB hm2 hpc2 o4 w4 (by decide) (by omega) rfl g60
    refine loop32 hp he hl hX hC _ 0 (gOf σA1 ((born12 c2767).envAt k g st'.data)) s (Nat.le_refl _) rfl (by omega) v240 v241 g42 rfl ?_ g60 hB2
    rw [hpm, ← pm_const (bc 0) 15]
    exact pm_congr fun j hj ↦ by
      unfold gOf
      rw [mx_lanes.1 j hj]
      exact hbc
  · have h4 : 4 ≤ n - 1 := Classical.byContradiction fun h ↦ by
      have h' := (hult 4 (by decide)).symm.trans hc2.2.1
      rw [decide_eq_true (by omega : n - 1 < 4)] at h'
      exact absurd h' (by decide)
    have g65 : gOf σA2 ((born12 c2767).envAt k g st'.data) 265 = g 183 + BitVec.ofNat 64 (4 * (0 + 1)) := winS_eval rfl
    have g61 : gOf σA2 ((born12 c2767).envAt k g st'.data) 261 = BitVec.ofNat 64 ((n - 1) / 4 * 4) := by
      show BinOp.apply .and .W64 (e241.eval _) (BitVec.ofNat 64 4611686018427387900) = _
      rw [v241]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat (x := 4611686018427387900),
        Nat.mod_eq_of_lt (by decide : 4611686018427387900 < 2 ^ 64), show 4611686018427387900 = 2 ^ 62 - 2 ^ 2 by decide,
        mask 2 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    have hB2 := win_edge he hl hX hC x1 (B := born12 c2833) (j := 262) (t := 4) (i := 0) x3 rfl rfl rfl (σ := σA2)
      (by decide) hB hm2 hpc2 o5 w5 (by decide) (by omega) rfl g65
    refine loop4 hp he hl hX hC _ 0 (gOf σA2 ((born12 c2767).envAt k g st'.data)) s (Nat.le_refl _) rfl (by omega) v240 g61 rfl ?_ g65 hB2
    show max (mx ((bcS ct0).eval ((born12 c2767).envAt k g st'.data)))
      (mx ((bcS ct0).eval ((born12 c2767).envAt k g st'.data))) = _
    rw [hbc, Nat.max_self, hpm]
  · have h1 := of_decide_eq_false (h1c.symm.trans hc2.2.1)
    have g68 : gOf σA3 ((born12 c2767).envAt k g st'.data) 268 = g 183 + BitVec.ofNat 64 (4 * (0 + 1)) := winS_eval rfl
    have hB2 := win_edge he hl hX hC x1 (B := born12 c2846) (j := 266) (t := 1) (i := 0) x4 rfl rfl rfl (σ := σA3)
      (by decide) hB hm2 hpc2 o6 w6 (by decide) (by omega) rfl g68
    exact loop1 hp he hl hX hC _ 0 (gOf σA3 ((born12 c2767).envAt k g st'.data)) s (Nat.le_refl _) (by omega) v240 rfl (r1.trans hpm.symm) g68 hB2

#guard_axioms max_run

end

end ProverX64V3Clmul.Execute.ExecOnce
