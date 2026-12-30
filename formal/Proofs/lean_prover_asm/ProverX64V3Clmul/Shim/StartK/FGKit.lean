module

public import ProverX64V3Clmul.Shim.StartK.FGInv
public import ProverX64V3Clmul.Shim.StartK.FGModel
public import ProverX64V3Clmul.Shim.StartK.Steps
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `start`'s phases F and G: what the leaves share

- `dmem_nil`: a leaf that writes nothing keeps data memory;
- `nameOpBlocks_eq`: the names' and instructions' blocks read ghosts `30`, `31`, `33`, `34` only;
- `gOf_low`: an edge's ghost below `60` that its substitution leaves;
- `status_alloc`, `bytesOf04`: `ALLOC_FAILED`'s status bytes, read as the low half of a word;
- `MapRoom.tableOk`: the hint map's table well formed.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)

@[expose] public section

/-- A leaf that writes nothing (its range list empty) keeps data memory. -/
theorem dmem_nil [Kraken.Labels] {env : Env} {d d' : MachineData}
    (hsame : ∀ a, ¬ InLim env [] a → d'.dmem.get? a = d.dmem.get? a) : d'.dmem = d.dmem :=
  Std.ExtHashMap.ext_getElem? fun a ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact hsame a not_inLim_nil

theorem nameOpBlocks_eq {g g' : Nat → BitVec 64} (h30 : g' 30 = g 30) (h31 : g' 31 = g 31)
    (h33 : g' 33 = g 33) (h34 : g' 34 = g 34) : nameOpBlocks g' = nameOpBlocks g := by
  unfold nameOpBlocks
  rw [h30, h31, h33, h34]

/-- An edge's ghost `j < 60` that its substitution leaves: the ghost below `60` before it. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64}
    (henv : env.vars = g) {j : Nat} (hσ : σ.lookup j = none) (hj : j < 60) :
    gOf σ env j = lo g j := by
  rw [gOf_none hσ, henv, lo_lt hj]

/-- The names' and instructions' blocks after an edge that leaves ghosts `30` to `34`. -/
theorem nameOpBlocks_gOf [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64}
    (henv : env.vars = g) (h30 : σ.lookup 30 = none) (h31 : σ.lookup 31 = none)
    (h33 : σ.lookup 33 = none) (h34 : σ.lookup 34 = none) :
    nameOpBlocks (gOf σ env) = nameOpBlocks (lo g) :=
  nameOpBlocks_eq (gOf_low henv h30 (by decide)) (gOf_low henv h31 (by decide))
    (gOf_low henv h33 (by decide)) (gOf_low henv h34 (by decide))

/-- `ALLOC_FAILED`'s status bytes `4, 0, 0, 0`: the low half of the word there. -/
theorem status_alloc {d : DataMem} {a : BitVec 64} (h : BytesAt d a [4, 0, 0, 0]) :
    ProverAsm.Runtime.wordOf d a 8 % 2 ^ 32 = 4 := by
  have h0 : d.get? (a + BitVec.ofNat 64 0) = some 4 := h 0 (by decide)
  have h1 : d.get? (a + BitVec.ofNat 64 1) = some 0 := h 1 (by decide)
  have h2 : d.get? (a + BitVec.ofNat 64 2) = some 0 := h 2 (by decide)
  have h3 : d.get? (a + BitVec.ofNat 64 3) = some 0 := h 3 (by decide)
  have e4 : (4 : UInt8).toNat = 4 := rfl
  have e0 : (0 : UInt8).toNat = 0 := rfl
  unfold ProverAsm.Runtime.wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, h0, h1, h2, h3, Option.getD_some,
    e4, e0]
  have b4 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 4)).getD 0)
  have b5 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 5)).getD 0)
  have b6 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 6)).getD 0)
  have b7 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 7)).getD 0)
  simp only [Nat.reducePow] at b4 b5 b6 b7 ⊢
  omega

/-- The low four bytes of a word, as a value. -/
theorem bytesOf04 (x : BitVec 64) : (Sym.bytesOf x 0 4).toNat = x.toNat % 2 ^ 32 := by
  unfold Sym.bytesOf
  rw [BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide))
    (Nat.pow_lt_pow_right (by decide) (by decide)))

/-- A leaf's condition that two values are equal. -/
theorem cond_eqT [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 a b).eval env = true) : a.eval env = b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

/-- A leaf's condition that two values differ. -/
theorem cond_neF [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 a b).eval env = false) : a.eval env ≠ b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

/-- The hint map's table well formed, from `MapRoom`. -/
theorem MapRoom.tableOk [Kraken.Labels] {c : SC} {d : DataMem} {a : BitVec 64} {m : List (Nat × List RHint)}
    {k : Nat} (h : MapRoom c d a m k) : HintsTableOk d a := by
  obtain ⟨⟨_, _, _, _, _, hok, _⟩, _⟩ := h
  exact hok

/-! ## Ghosts -/

/-- **An edge's ghosts below `60`**, its substitution of ghosts from `60` or of a ghost by itself. -/
theorem gOf_lo' [Kraken.Labels] {σ : List (Nat × Sym)}
    (hσ : σ.all (fun q ↦ decide (60 ≤ q.1) || decide (q.2 = .var q.1)) = true)
    {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g) : lo (gOf σ env) = lo g := by
  refine lo_congr fun j hj ↦ ?_
  show (sv σ j).eval env = g j
  unfold sv
  cases hl : σ.lookup j with
  | none => rw [← henv]; rfl
  | some x =>
    have hq := List.all_eq_true.mp hσ _ (lookup_mem hl)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with h1 | h1
    · exact absurd h1 (by omega)
    · subst h1
      rw [← henv]
      rfl

/-- **`FCore` over other ghosts** that agree from `30` to `43`. -/
theorem FCore.congr [Kraken.Labels] {c : SC} {g g' : Nat → BitVec 64} {d : MachineData} {names : List String}
    {prog : List Op} {m : List (Nat × List RHint)} {lists : Nat} {arms : List Nat}
    {more : List HeapBlock} (h : ∀ j, 30 ≤ j → j < 44 → g' j = g j)
    (hF : FCore c g d names prog m lists arms more) : FCore c g' d names prog m lists arms more := by
  obtain ⟨hb, hn, ho, hs, hm, ha⟩ := hF
  refine ⟨?_, ?_, ?_, ?_, hm, ?_⟩
  · rw [nameOpBlocks_eq (h 30 (by decide) (by decide)) (h 31 (by decide) (by decide))
      (h 33 (by decide) (by decide)) (h 34 (by decide) (by decide))]
    exact hb
  · unfold NamesVec at hn ⊢
    rw [h 30 (by decide) (by decide), h 31 (by decide) (by decide), h 32 (by decide) (by decide)]
    exact hn
  · unfold OpsVec at ho ⊢
    rw [h 33 (by decide) (by decide), h 34 (by decide) (by decide), h 35 (by decide) (by decide)]
    exact ho
  · unfold StreamsW at hs ⊢
    rw [h 36 (by decide) (by decide), h 37 (by decide) (by decide), h 38 (by decide) (by decide),
      h 39 (by decide) (by decide), h 40 (by decide) (by decide), h 41 (by decide) (by decide)]
    exact hs
  · unfold ArmsAt at ha ⊢
    rw [h 42 (by decide) (by decide), h 43 (by decide) (by decide)]
    exact ha

/-- A ghost tested against `0` through `x & x`. -/
theorem and_self_eq0 [Kraken.Labels] {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b) :
    env.vars j = BitVec.ofNat 64 0 ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq]

theorem and_self_ne0 [Kraken.Labels] {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).not.eval env = b) :
    env.vars j = BitVec.ofNat 64 0 ↔ b = false := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq, Bool.not_eq_false']

/-- A call leaf's writes are within its ranges. -/
theorem callOk2_ww {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {S : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S lim clim cp = true) : writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-! ## The empty hint map -/

theorem raw_fields {d : DataMem} {a ctrl : BitVec 64} {t : RawTable UInt32 VecWords}
    (hraw : RawTableAtBy 32 hintE d a ctrl t) :
    BitVec.ofNat 64 (fieldOf d a 0) = ctrl ∧ fieldOf d a 0 = ctrl.toNat ∧ fieldOf d a 1 = t.mask ∧
      fieldOf d a 2 = t.growth ∧ fieldOf d a 3 = t.items := by
  have hc0 : fieldOf d a 0 = ctrl.toNat := by
    have := hraw.ptr.2; rw [← this]; unfold fieldOf; simp
  exact ⟨by rw [hc0]; simp, hc0, hraw.mask.2, hraw.growth.2, hraw.items.2⟩

theorem pow2_isPow (n : Nat) : (2 ^ n).isPowerOfTwo := by
  induction n with
  | zero => exact Nat.isPowerOfTwo_one
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo ih

/-- A table that holds the empty map has no full bucket. -/
theorem no_full {t : RawTable UInt32 VecWords} {hash : UInt32 → Nat}
    (hrep : t.Rep hash (fun _ ↦ none)) {i : Nat} (hi : i ≤ t.mask) : ¬ t.Full i := fun hf ↦ by
  have := hrep.full i hi hf
  cases this

theorem items_zero {t : RawTable UInt32 VecWords} {hash : UInt32 → Nat}
    (hrep : t.Rep hash (fun _ ↦ none)) : t.items = 0 := by
  rw [hrep.items]
  unfold RawTable.count
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i hi
  show ¬ (decide (t.Full i) = true)
  rw [decide_eq_true_eq]
  exact no_full hrep (by simp at hi; omega)

/-- **The empty map's blocks**: its table's. -/
theorem hintsBlocks_empty {d : DataMem} {a ctrl : BitVec 64} {t : RawTable UInt32 VecWords}
    (hraw : RawTableAtBy 32 hintE d a ctrl t) (h0 : t.items = 0) :
    ProverAsm.Model.End.hintsBlocks d a = ProverAsm.Runtime.HashTable.block 32 ctrl t.mask := by
  obtain ⟨hc, -, hc1, -, hc3⟩ := raw_fields hraw
  have e : (32 * (t.mask + 1) + 15) / 16 * 16 = 32 * (t.mask + 1) := by omega
  simp only [ProverAsm.Model.End.hintsBlocks, ProverAsm.Runtime.HashTable.block, hc, hc1, hc3, h0,
    fullBuckets, List.take_zero, List.flatMap_nil, List.nil_append,
    ProverAsm.Runtime.HashTable.ctrlOff, e]
  by_cases hm : t.mask = 0
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    omega

/-- **The empty map's table is well formed.** -/
theorem hintsTableOk_empty {d : DataMem} {a ctrl : BitVec 64} {t : RawTable UInt32 VecWords}
    {hash : UInt32 → Nat} (hraw : RawTableAtBy 32 hintE d a ctrl t)
    (hrep : t.Rep hash (fun _ ↦ none)) : HintsTableOk d a := by
  obtain ⟨hc, hc0, hc1, -, hc3⟩ := raw_fields hraw
  intro hm
  rw [hc1] at hm
  rw [hc, hc0, hc1, hc3, items_zero hrep]
  refine ⟨?_, hraw.align, ?_, fun i hi ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hrep.pow2
    rw [hn]
    exact pow2_isPow n
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi
    have hi' : i ≤ t.mask := by simp at hi; omega
    unfold bucketFull
    rw [hraw.ctrlBytes i (by unfold ProverAsm.Runtime.HashTable.ctrlLen; omega)]
    simp only [Option.getD_some, decide_eq_true_eq]
    exact no_full hrep hi'
  · simp [fullBuckets] at hi

/-- **The empty map**: `MapHolds` for no entries. -/
theorem mapHolds_empty [Kraken.Labels] {c : SC} {d : DataMem} {ctrl : BitVec 64} {t : RawTable UInt32 VecWords}
    (hraw : RawTableAtBy 32 hintE d c.mapA ctrl t)
    (hrep : t.Rep (c.H (BitVec.ofNat 64 (fieldOf d c.mapA 4)) (BitVec.ofNat 64 (fieldOf d c.mapA 5)))
      (fun _ ↦ none)) : MapHolds c d c.mapA [] :=
  ⟨ctrl, t, fun _ ↦ none, hraw, hrep, hintsTableOk_empty hraw hrep, items_zero hrep,
    List.nodup_nil, fun _ h ↦ (List.not_mem_nil h).elim,
    fun _ hi hf ↦ absurd hf (no_full hrep hi)⟩

/-! ## A hint record as a new region -/

section
variable [Host] {c : SC}

/-- **Input bytes as the new read-only region `6`** of a cut `B` whose regions are the base ones
and `(g' j, n)`: bytes of the input's areas, data memory at the entry and not wrapping, so apart
from the frame, `res` and the output, no outer memory. -/
theorem area_fresh6 (h : SHyp c) {B : Cut2} {g' : Nat → BitVec 64} {j n : Nat}
    (hreg : B.regions g' =
      [(g' 17, fsz + 8), (g' 5, 296), (g' 4, 192), (g' 3, 32), (g' 18, 8), (g' 19, 32), (g' j, n)])
    (hro : B.ro = roBase ++ [6]) (hborn : B.born = [])
    (h17 : g' 17 = c.base) (h5 : g' 5 = c.res) (h3 : g' 3 = c.outp) {d : MachineData}
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hpos : 0 < n) (hnw : NoWrap (g' j) n)
    (hby : ∀ t < n, c.R (g' j + BitVec.ofNat 64 t) ∧ (c.m0.dmem.get? (g' j + BitVec.ofNat 64 t)).isSome) :
    Fresh2 c.m0 d c.Out B g' 6 := by
  have hap : ∀ t < n, ¬ scratchRet c.m0 (c.S + fsz) (g' j + BitVec.ofNat 64 t) ∧
      ¬ InRange c.res 296 (g' j + BitVec.ofNat 64 t) ∧
      ¬ InRange c.outp 32 (g' j + BitVec.ofNat 64 t) :=
    fun t ht ↦ (h.areas _ (hby t ht).1).2
  have hheld : ∀ t < n, c.Held (g' j + BitVec.ofNat 64 t) := fun t ht ↦ by
    obtain ⟨ho, hs, -⟩ := h.areas _ (hby t ht).1
    exact held_of h (hby t ht).2 ho hs fun hsm ↦ (h.sm _ hsm).2.2.2.2.1 (hby t ht).1
  have hro6 : 6 ∈ B.ro := by rw [hro]; decide
  intro r hr b n' hb
  rw [hreg] at hb
  have hr6 : r = 6 := by
    by_contra hne
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  subst hr6
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun t ht ↦ hk.getRt (h.areas _ (hby t ht).1).1 (hby t ht).2, hnw, fun r2 b2 n2 hne hb2 hro' ↦ ?_,
    fun _ t ht hout ↦ ?_, fun hb ↦ absurd hb (by rw [hborn]; exact List.not_mem_nil)⟩
  · have hro2 : r2 ∉ B.ro := hro'.resolve_left (not_not.mpr hro6)
    rw [hreg] at hb2
    have hr2 : r2 < 7 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb2
      cases hb2
    interval_cases r2 <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · rw [h17]
      exact apart_symm (apart_frame_of h hnw hpos fun t ht ↦ (hap t ht).1)
    · rw [h5]
      exact apart_symm (apart_of_bytes (nw_res h) hnw (by decide) hpos
        fun t ht ↦ (hap t ht).2.1)
    · exact absurd (by rw [hro]; decide) hro2
    · rw [h3]
      exact apart_symm (apart_of_bytes (nw_outp h) hnw (by decide) hpos
        fun t ht ↦ (hap t ht).2.2)
    · exact absurd (by rw [hro]; decide) hro2
    · exact absurd (by rw [hro]; decide) hro2
    · exact absurd rfl hne
  · have hh := hheld t ht
    rcases hout with ho | ho | ho
    · exact hh.2.1 ho
    · exact hh.2.2.1 ho
    · exact hh.2.2.2 ho

/-- **A hint record as the new read-only region `6`.** -/
theorem rec_fresh6 (h : SHyp c) {B : Cut2} {g' : Nat → BitVec 64} {j : Nat}
    (hreg : B.regions g' =
      [(g' 17, fsz + 8), (g' 5, 296), (g' 4, 192), (g' 3, 32), (g' 18, 8), (g' 19, 32), (g' j, 88)])
    (hro : B.ro = roBase ++ [6]) (hborn : B.born = [])
    (h17 : g' 17 = c.base) (h5 : g' 5 = c.res) (h3 : g' 3 = c.outp) {d : MachineData}
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) {i : Nat} (hi : i < c.A.hints.length)
    (hj : g' j = BitVec.ofNat 64 (c.pH + 88 * i)) :
    Fresh2 c.m0 d c.Out B g' 6 := by
  refine area_fresh6 h hreg hro hborn h17 h5 h3 hk (by decide) ?_ fun t ht ↦ ?_
  · rw [hj]
    unfold NoWrap
    rw [rec_toNat h hi]
    exact (rec_byte h hi (t := 0) (by omega)).2.2
  · rw [hj]
    exact ⟨(rec_byte h hi ht).1, (rec_byte h hi ht).2.1⟩

/-- The first hint record's address, `areaPtr`'s for some records. -/
theorem first_rec (h : SHyp c) {x : BitVec 64}
    (hx : x.toNat = areaPtr c.pH c.A.hints.length 8) (hne : c.A.hints.length ≠ 0) :
    x = BitVec.ofNat 64 (c.pH + 88 * 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [hx, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (pH_lt h)]
  unfold areaPtr
  rw [ite_eq_right hne]

end

/-- `-88` (its 64-bit pattern) plus `88 (k + 1)`. -/
theorem addNeg88 {k : Nat} (hk : 88 * (k + 1) < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (BitVec.ofNat 64 (88 * (k + 1))) =
      BitVec.ofNat 64 (88 * k) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h8 : (18446744073709551528 : Nat) = 2 ^ 64 - 88 := by decide
  rw [h8]
  generalize hN : (2 : Nat) ^ 64 = N at hk ⊢
  rw [show N - 88 + 88 * (k + 1) = N + 88 * k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- `88` plus `88 k`. -/
theorem add88 (k : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 88) (BitVec.ofNat 64 (88 * k)) =
      BitVec.ofNat 64 (88 * (k + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  congr 1
  ring

/-! ## `vec_with`'s result, the model's `restF` -/

/-- **`vec_with`'s result for elements aligned to `8`**: `ALLOC_FAILED`, or the `Vec` of capacity
`n`, length `0`, its pointer not `0` and aligned, its buffer the new block (none for `n = 0`). -/
theorem vwOut8 {size : Nat} {n : BitVec 64} {d : DataMem} {out : BitVec 64} {new : List HeapBlock}
    (h : VwOut 8 size n d out new) :
    (word d out = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt d (out + 8#64) [4, 0, 0, 0] ∧ new = []) ∨
      (word d out = n ∧ word d (out + 16#64) = 0#64 ∧ word d (out + 8#64) ≠ 0#64 ∧
        (word d (out + 8#64)).toNat % 8 = 0 ∧ size * n.toNat + 8 ≤ 2 ^ 63 ∧
        new = vecBlock size n.toNat (word d (out + 8#64)).toNat) := by
  rcases h with h | ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5, h6, h7⟩⟩
  · exact .inl h
  · refine .inr ⟨h1, h2, by rw [h4]; decide, by rw [h4]; rfl, by rw [h3, Nat.mul_zero]; decide, ?_⟩
    rw [h5, h3]
    rfl
  · refine .inr ⟨h1, h2, h4, h5, h6, ?_⟩
    rw [h7]
    unfold vecBlock
    rw [ite_eq_right h3, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_comm]

/-- **`restF` with no arm size left**: the witness's `Vec` (an allocation), then the streams. -/
theorem restF_nil (hd : Header) (ct : Contents) (names : List String) (prog : List Op)
    (m : List (Nat × List RHint)) :
    restF hd ct names prog (m, []) = (reserve >>= fun _ ↦
      streamsAt names [] ct.streams ct.entries ct.values >>= restH hd prog m) := by
  unfold restF
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, decodeStreams_streamsAt]

/-! ## The statics across a step -/

theorem emptyGroup_static [Kraken.Labels] :
    ((Kraken.label! emptyGroupLabel).toBitVec, 16) ∈ staticRegions := by
  simp [staticRegions, startRo]

/-- **The empty singleton's control bytes**, static: agreeing between two memories that keep the
statics. -/
theorem ctrl_agree [Host] {c : SC} {d d' : DataMem}
    (h1 : StKept c (staticsIn c.m0.dmem) d) (h2 : StKept c (staticsIn c.m0.dmem) d')
    (hcs : CtrlStatic d c.mapA) :
    fieldOf d c.mapA 1 = 0 → AgreeAt d d' (BitVec.ofNat 64 (fieldOf d c.mapA 0)) 16 := fun h0 i hi ↦ by
  rw [hcs h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr : ((Kraken.label! emptyGroupLabel).toBitVec, 16) ∈ staticsIn c.m0.dmem :=
    List.mem_append_left _ emptyGroup_static
  rw [h2.1 _ hr i hi, h1.1 _ hr i hi]

/-! ## A leaf's writes in the frame -/

section
variable [Host] {c : SC}

/-- A frame byte at `o` outside every range of a leaf's writes, all in the frame. -/
theorem frame_not_lim (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (h0 : ∀ q ∈ lim, q.1 = 0) {o : Nat} (ho : o < fsz + 8)
    (hout : ∀ q ∈ lim, o < q.2.1 ∨ q.2.2 ≤ o) :
    ¬ InLim (A.env g d ret) lim (c.base + BitVec.ofNat 64 o) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hA0 : A.rs[0]? = some (17, fsz + 8) := rs_get hrs (by decide)
  rw [h0 q hq, base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have := h.rsp
  have hbt := SC.base_toNat h
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  rcases hout q hq with h' | h' <;> omega

/-- **`FCore` after a leaf** whose writes are in the frame, off the hint map's header. -/
theorem FCore.edge (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g G : Nat → BitVec 64}
    {s s1 : MachineState} (hfx : Fixed c.m0 fsz g) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) (h0 : ∀ q ∈ lim, q.1 = 0)
    (hmap : ∀ q ∈ lim, q.2.2 ≤ 616 ∨ 664 ≤ q.2.1) {names : List String} {prog : List Op}
    {m : List (Nat × List RHint)} {lists : Nat} {arms : List Nat} {more : List HeapBlock}
    (hF : FCore c G s.data names prog m lists arms more) (h1 : 1 ≤ lists)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a)
    (hb1 : SBase c (nameOpBlocks G ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++ more)
      s1.data) :
    FCore c G s1.data names prog m lists arms more ∧
      ProverAsm.Model.End.hintsBlocks s1.data.dmem c.mapA =
        ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA := by
  obtain ⟨-, ⟨σ, -, ht, -⟩, -, -, -⟩ := hF.base
  refine FCore.frame hF h1 (fun b hb i hi ↦ hsame _ (fresh_not_lim h hrs hfx hlim
    ((ht.2 b (List.mem_append_left _ hb)).2.1 i hi))) (fun i hi ↦ ?_) hb1
  show s1.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
    s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
  rw [ProverAsm.Model.End.Repr.addr_add]
  exact hsame _ (frame_not_lim h hrs hfx h0 (by simp only [slot, fsz]; omega) fun q hq ↦ by
    rcases hmap q hq with h' | h' <;> simp only [slot] <;> omega)

end

section
variable [Host] {c : SC}

/-- **A frame byte a `vec_with` call leaves**: past `out`'s 24 bytes at `24`, off the leaf's
writes. -/
theorem vw_frame_keep (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (h0 : ∀ q ∈ lim, q.1 = 0) {d1 d2 : DataMem}
    (hfr : ∀ a, InFrame c a → ¬ InRange (c.base + BitVec.ofNat 64 24) 24 a →
      ¬ InLim (A.env g d ret) lim a → d2.get? a = d1.get? a)
    {o : Nat} (ho48 : 48 ≤ o) (ho : o < fsz + 8) (hout : ∀ q ∈ lim, o < q.2.1 ∨ q.2.2 ≤ o) :
    d2.get? (c.base + BitVec.ofNat 64 o) = d1.get? (c.base + BitVec.ofNat 64 o) := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have hx : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine hfr _ (inFrame_of h (o := o) (n := 1) (by decide) (by omega) ?_) ?_
    (frame_not_lim h hrs hfx h0 ho hout)
  · show (c.base + BitVec.ofNat 64 o - (c.base + BitVec.ofNat 64 o)).toNat < 1
    simp
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), hx,
      toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The hint map's header after a call** that keeps the frame from byte `48` (`vw_frame_keep`). -/
theorem mapA_agree {d1 d2 : DataMem}
    (hk : ∀ o, 48 ≤ o → o < fsz + 8 → (∀ q ∈ ([(0, 0, 8)] : List (Nat × Nat × Nat)), o < q.2.1 ∨ q.2.2 ≤ o) →
      d2.get? (c.base + BitVec.ofNat 64 o) = d1.get? (c.base + BitVec.ofNat 64 o)) :
    AgreeAt d1 d2 c.mapA 48 := fun i hi ↦ by
  show d2.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
    d1.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
  rw [ProverAsm.Model.End.Repr.addr_add]
  have hfsz : fsz = 976 := rfl
  exact hk _ (by simp only [slot]; omega) (by simp only [slot]; omega) (by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp only [slot]; omega)

end


end

end ProverX64V3Clmul.Shim.StartK
