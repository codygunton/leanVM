module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.AllocA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Mid
public import ProverX64V3Clmul.Execute.SegRun.CursorVal

/-!
# `merge`'s head in `segments::run` (x86-64): `end.cursors`, the values and the invariant

The copy loops (`wVecA`, eight entries a leaf; `wOneA`, one) write
`A[i] = at2.cursors[i] + dcur[i] (b - 2)` modulo `2 ^ 64`, `b = bounds[j + 1]`
(`segments.rs:372`, `pred.start(b)`):

- `laneA_eval`, `oneA_eval`: a store's value (the 32-bit halves' product is the product:
  `SegRun.lane_mul`);
- `lane_val`, `start_cursor`, `cursor_fit`, `two_le_bnd`: it is `start(b).cursors[i]`, which fits
  its word (`StartsFit`), `b ≥ 2` (`firstIter = 5`);
- `AFill`: `A`'s first `m` entries hold `start(b)`'s cursors; `AFill.keep`, `AFill.push`,
  `AFill.ext`; at `nn` with `A` at the frame's word `128`, `AEnd` (`aEnd_of_fill`);
- `LoopA`: the loops' invariant (`VecAP` at `cVecA`, `OneAP` at `cOneA`): `HeadA` at `cAllocA`'s
  memory `d0` with `end`'s block `[(A, 8 nn)]`, memory since changed only in `A` and the frame's
  word `128` (which holds `A`), `A`'s first entries filled, the windows (ghosts `46`, `47`, `48`)
  at `dcur`, `at2.cursors` and `A` plus the byte offset.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount bounds bound firstIter)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-! ## The stores' values -/

section
variable [Kraken.Labels]

/-- **A lane of `wVecA`'s store**: `at2.cursors[i] + dcur[i] (b - 2)` over the windows. -/
theorem laneA_eval (E : Env) (o : Nat) :
    (laneA o).eval E = E.load 15 o 8 + E.load 14 o 8 * (E.vars 50 + 18446744073709551614#64) := by
  have h32 : (BitVec.toNat (low Width.W8 32#64) &&& shiftMask Width.W64) = 32 := by decide
  simp only [laneA, lo32, b2, b2hi, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount, h32]
  have hs : ∀ x : BitVec 64, x.ushiftRight 32 = x >>> 32 := fun _ ↦ rfl
  simp only [hs]
  rw [lane_mul, BitVec.add_comm]

/-- **`wOneA`'s store.** -/
theorem oneA_eval (E : Env) :
    oneA.eval E = E.load 15 0 8 + E.load 14 0 8 * (E.vars 50 + 18446744073709551614#64) := by
  simp only [oneA, b2, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

/-- **The store's value is `start(b)`'s cursor's**, `b ≥ 2`. -/
theorem lane_val {cur d b : Nat} (hb : 2 ≤ b) :
    BitVec.ofNat 64 cur + BitVec.ofNat 64 d * (BitVec.ofNat 64 b + 18446744073709551614#64) =
      BitVec.ofNat 64 (cur + (b - 2) * d) := by
  rw [sub2_val hb, cur_val]

/-- `start(b)`'s cursor `i`, below both lengths. -/
theorem start_cursor {p : Prediction Arg} {b i : Nat} (h1 : i < p.at2.cursors.length)
    (h2 : i < p.dcur.length) :
    (p.start b).cursors.getD i 0 = p.at2.cursors.getD i 0 + (b - 2) * p.dcur.getD i 0 := by
  have h : i < (p.start b).cursors.length := by
    simp only [Prediction.start, List.length_zipWith]
    omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some]
  simp only [Prediction.start, List.getElem_zipWith]

/-- `bounds[j + 1]` is one of the bounds. -/
theorem bnd_mem {n threads j : Nat} (hj : j < segmentCount n threads) :
    bnd n threads j ∈ Pass.bs n threads := by
  have hl : j + 1 < (Pass.bs n threads).length := by
    simp only [Pass.bs, bounds, List.length_map, List.length_range]
    omega
  simp only [bnd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem hl

/-- **`bounds[j + 1]` is at least `2`**: every bound is at least `firstIter = 5`. -/
theorem two_le_bnd {n threads j : Nat} (hj : j < segmentCount n threads) : 2 ≤ bnd n threads j := by
  obtain ⟨i, -, hi⟩ := List.mem_map.mp (bnd_mem hj)
  rw [← hi]
  unfold bound firstIter
  exact Nat.le_add_right_of_le (by decide)

/-- **`start(b)`'s cursors fit their words**, `b` a bound (`StartsFit`). -/
theorem cursor_fit {p : Prediction Arg} {bs : List Nat} (hf : StartsFit p bs) {b : Nat}
    (hb : b ∈ bs) {i : Nat} (hi : i < (p.start b).cursors.length) :
    (p.start b).cursors.getD i 0 < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact (hf b hb).2.2 _ (List.getElem_mem hi)

/-- **Entry `i`'s word**, the store's value `start(b)`'s cursor (`lane_val`, `start_cursor`), which
fits (`cursor_fit`). -/
theorem entry_word {d : DataMem} {a v : BitVec 64} {p : Prediction Arg} {b i : Nat}
    (hw : WordAt d a 8 v.toNat) (h1 : i < p.at2.cursors.length) (h2 : i < p.dcur.length)
    (hb : 2 ≤ b) (hfit : (p.start b).cursors.getD i 0 < 2 ^ 64)
    (hv : v = BitVec.ofNat 64 (p.at2.cursors.getD i 0) + BitVec.ofNat 64 (p.dcur.getD i 0) *
      (BitVec.ofNat 64 b + 18446744073709551614#64)) :
    WordAt d a 8 ((p.start b).cursors.getD i 0) := by
  rw [hv, lane_val hb, ← start_cursor h1 h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit] at hw
  exact hw

/-! ## `end`'s block filled -/

/-- **`A`'s first `m` entries hold `start(b)`'s cursors.** -/
def AFill (p : Prediction Arg) (b : Nat) (a : BitVec 64) (d : DataMem) (m : Nat) : Prop :=
  ∀ i < m, WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 ((p.start b).cursors.getD i 0)

theorem AFill.zero {p : Prediction Arg} {b : Nat} {a : BitVec 64} {d : DataMem} :
    AFill p b a d 0 := fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- **The entries keep** under writes off their bytes. -/
theorem AFill.keep {p : Prediction Arg} {b : Nat} {a : BitVec 64} {d d' : DataMem} {m : Nat}
    (h : AFill p b a d m)
    (hs : ∀ i < 8 * m, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    AFill p b a d' m := fun i hi ↦
  WordAt.of_agree (h i hi) fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs (8 * i + t) (by omega)

/-- `m` entries and `k` more are `m + k`. -/
theorem AFill.ext {p : Prediction Arg} {b : Nat} {a : BitVec 64} {d : DataMem} {m k : Nat}
    (h : AFill p b a d m)
    (hk : ∀ t < k, WordAt d (a + BitVec.ofNat 64 (8 * (m + t))) 8
      ((p.start b).cursors.getD (m + t) 0)) : AFill p b a d (m + k) := fun i hi ↦ by
  by_cases him : i < m
  · exact h i him
  · have := hk (i - m) (by omega)
    rwa [show m + (i - m) = i by omega] at this

/-- **`AEnd` from the filled block**: `A` at the frame's word `128`, all `nn` entries filled. -/
theorem aEnd_of_fill [Kraken.Labels] {c : Ctx} {p : Prediction Arg} {b : Nat} {a : BitVec 64}
    {d : DataMem} {ab : List Region} (h128 : WordAt d (c.R + 128#64) 8 a.toNat)
    (h0 : min p.at2.cursors.length p.dcur.length = 0 → ab = [])
    (hpos : 0 < min p.at2.cursors.length p.dcur.length →
      ab = [(a, 8 * min p.at2.cursors.length p.dcur.length)])
    (hf : AFill p b a d (min p.at2.cursors.length p.dcur.length)) : AEnd c p b ab d :=
  ⟨a, h128, h0, hpos, hf⟩

/-! ## The loops' invariant -/

/-- **The copy loops' invariant** at byte offset `x` of the windows: `HeadA` at `cAllocA`'s memory
`d0` with `end`'s block `[(A, 8 nn)]`, `A ≠ 0`, the workers' lines off the blocks, `A`'s bytes
read by neither environment nor the kit (`XbOff`); memory since kept and changed only in
`AWrites` (so `HeadA.keep` gives `HeadA` now); `A` at the frame's word `128`; `A`'s first `x / 8` entries
`start(b)`'s cursors (`b = bounds[j + 1]`, ghost `50`); the windows (ghosts `46`, `47`, `48`) at
`dcur`, `at2.cursors` (the frame's words `256`, `480`) and `A` plus `x`; output `j`'s address
(ghost `45`) at the frame's word `176`. -/
@[expose] def LoopA [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) (x : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  let nn := min p.at2.cursors.length p.dcur.length
  ∃ (σ' : RtState) (a : BitVec 64) (d0 : DataMem), a ≠ 0 ∧
    HeadA c s t yp p n j es' bl own [(a, 8 * nn)] σ' tb d0 ∧
    LinesOffLv c.threads lines ([(a, 8 * nn)] ++ (bl ++ own)) ∧
    (∀ q, InRange a (8 * nn) q → XbOff c tb q) ∧
    Kept d0 m.dmem ∧ SameOutside d0 m.dmem (AWrites c a nn) ∧
    WordAt m.dmem (c.R + 128#64) 8 a.toNat ∧
    g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧
    x % 8 = 0 ∧ x ≤ 8 * nn ∧ AFill p (bnd n c.threads j) a m.dmem (x / 8) ∧
    ∃ wd wc : BitVec 64, WordAt d0 (c.R + 256#64) 8 wd.toNat ∧ WordAt d0 (c.R + 480#64) 8 wc.toNat ∧
      WordAt d0 (c.R + 176#64) 8 (g 45).toNat ∧
      g 46 = wd + BitVec.ofNat 64 x ∧ g 47 = wc + BitVec.ofNat 64 x ∧ g 48 = a + BitVec.ofNat 64 x

/-- **At `cVecA`** (`2275`): `LoopA` at the byte offset (ghost `71`), a multiple of `64` below
the vector loop's end `64 ⌊nn / 8⌋`, `nn ≥ 8`; the direction flag clear. -/
@[expose] def VecAP [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  LoopA c s t yp p n j es' bl own tb lines (g 71).toNat g m ∧
    8 ≤ min p.at2.cursors.length p.dcur.length ∧ (g 71).toNat % 64 = 0 ∧
    (g 71).toNat + 64 ≤ 64 * (min p.at2.cursors.length p.dcur.length / 8) ∧ m.df = false

/-- **The loops' end** (`x / 8 = nn`, `0 < nn`): `HeadA` at the machine's memory (`HeadA.keep`),
`end`'s block `[(A, 8 nn)]` holding `start(b)`'s cursors with `A` at the frame's word `128`
(`AEnd`), the workers' lines off the blocks. -/
theorem LoopA.aEnd [Host] {c : Ctx} (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg}
    {n j : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {tb : Option GPowHdr} {lines : Nat → BitVec 64 × Nat} {x : Nat} {g : Nat → BitVec 64}
    {m : MachineData} (h : LoopA c s t yp p n j es' bl own tb lines x g m)
    (hx : x / 8 = min p.at2.cursors.length p.dcur.length)
    (hpos : 0 < min p.at2.cursors.length p.dcur.length) :
    ∃ (σ' : RtState) (a : BitVec 64),
      HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ' tb
        m.dmem ∧
      AEnd c p (bnd n c.threads j) [(a, 8 * min p.at2.cursors.length p.dcur.length)] m.dmem ∧
      LinesOffLv c.threads lines ([(a, 8 * min p.at2.cursors.length p.dcur.length)] ++ (bl ++ own)) := by
  obtain ⟨σ', a, d0, -, hH, hlo, hoff, hk, hso, h128, -, -, -, hf, -⟩ := h
  exact ⟨σ', a, hH.keep hL hoff hk hso, aEnd_of_fill h128
    (fun h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp hpos)) (fun _ ↦ rfl) (by rw [← hx]; exact hf), hlo⟩

/-- **At `cOneA`** (`2306`): `LoopA` at entry `i` (ghost `72`), `i < nn`; the direction flag
clear. -/
@[expose] def OneAP [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  LoopA c s t yp p n j es' bl own tb lines (8 * (g 72).toNat) g m ∧
    (g 72).toNat < min p.at2.cursors.length p.dcur.length ∧ m.df = false

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
