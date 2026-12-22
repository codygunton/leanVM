module

public import ProverX64V3Clmul.Execute.SegRun.Own.Glue
public import ProverX64V3Clmul.BitFold.Glue

/-!
# `Prediction::own` (x86-64): the entry

- `entry_at`: the entry's cut holds at the entry (`Pe`);
- `stop16`: `capacity_overflow`'s call (directive 16) reaches a stop;
- `base_ent`: the ghosts the entry's walk gives (`σEnt`) are `Base`'s;
- `entry_step`: from the entry, a stop, `fin` with no cursors, or the first `malloc`'s return at
  `allocA` with `Pa`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)
open ProverX64V3Clmul.BitFold (Apart.symm' inRange_of_lt GotByte Safe apart_of_bytes
  bytes_of_wordAt)
open ProverAsm.Statement.TranscriptTier (VecHdrAt)

@[expose] public section

variable {A : Type}

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : Call A) : Nat → BitVec 64 := entryG c.m0 frameSize labs

end

public section

variable {A : Type}

/-! ## Words -/

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    have hb := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    rw [wordOf, List.range_succ, List.map_append, List.sum_append, ← wordOf] at *
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.pow_succ]
    have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem wordAt_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]; exact wordOf_lt d a 8

/-- A load of a word the memory holds. -/
theorem load_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

/-- A load as the word of the memory. -/
theorem load_word [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 8 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8) :=
  ProverX64V3Clmul.Pool.load_eq_wordOf env r off

theorem off_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := addr_add a x y

/-! ## The entry's cut -/

variable [Kraken.Labels] {c : Call A}

theorem entry_regions (c : Call A) :
    entry.regions (gE c) = [(c.base, frameSize + 8), (reg c.m0 .rdi, 16), (reg c.m0 .rsi, 96),
      (gotAddr "malloc", 8), (gotAddr "free", 8), (addrOf ownLowLabel, 4)] := rfl

theorem Entry.frame_got (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart c.base (frameSize + 8) (gotAddr l) 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  obtain ⟨hF, hO, hN⟩ := Entry.sizes (c := c)
  have hnw := he.frame_clean.1
  unfold NoWrap at hnw
  refine apart_of_bytes (by omega) (by decide) fun i hi h => he.rt.2.2.2.2.2 l hl i hi ?_
  unfold scratchRet
  rw [inRange_iff hnw, h4] at h
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

theorem Entry.out_got (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart c.out 16 (gotAddr l) 8 :=
  apart_of_bytes (by decide) (by decide) fun i hi h => he.outGot l hl i hi h

end

public section

variable {A : Type} {c : Call A} [Host] {k : Nat}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at0 (he : Entry c) :
    At2 k c.m0 frameSize (Out c) (heap c 0)
      (Cut2.entry frameSize [(Reg64.rdi.idx, 16), (Reg64.rsi.idx, 96)] labs labWords 33 baseRo)
      (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have hmal : "malloc" ∈ runtimeSyms := by decide
  have hfree : "free" ∈ runtimeSyms := by decide
  have hclean : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.regions (gE c))[r]? = some (b, n) →
      Clean c b n := by
    intro r b n hr
    rw [entry_regions] at hr
    match r, hr with
    | 0, hr => cases hr; exact he.frame_clean
    | 1, hr => cases hr; exact he.out_clean
    | 2, hr => cases hr; exact he.pred_clean
    | 3, hr => cases hr; exact he.got_clean hmal
    | 4, hr => cases hr; exact he.got_clean hfree
    | 5, hr => cases hr; exact he.low_clean
  refine At2.entry2 (k := k) (m0 := c.m0) (fsz := frameSize)
    (rest := [(Reg64.rdi.idx, 16), (Reg64.rsi.idx, 96)]) (labs := labs) (lw := labWords) (ret := 33)
    (ro := baseRo) ⟨fun r b n hr => (hclean r b n (by exact hr)).1,
      fun r b n hr => (hclean r b n (by exact hr)).2.1, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (fun w hw i hi => ?_) (fun r b n hr i hi => (hclean r b n (by exact hr)).2.2 i hi) rfl
  · change (entry.regions (gE c))[r]? = _ at hr
    change (entry.regions (gE c))[r']? = _ at hr'
    rw [entry_regions] at hr hr'
    have hro' : r ∉ ([2, 3, 4, 5] : List Nat) := by exact hro
    have fo := he.out_frame
    have fp := he.area_frame he.predArea
    have fl := he.area_frame he.low
    have fg1 := he.frame_got hmal
    have fg2 := he.frame_got hfree
    have op := he.outPred
    have ol := he.outLow
    have og1 := he.out_got hmal
    have og2 := he.out_got hfree
    simp only [Call.out] at fo og1 og2
    have hF : frameSize = 128 := rfl
    have hP : predBytes = 96 := rfl
    unfold Apart at fo fp fl fg1 fg2 op ol og1 og2
    match r, r', hr, hr' with
    | 0, 1, hr, hr' => cases hr; cases hr'; omega
    | 0, 2, hr, hr' => cases hr; cases hr'; omega
    | 0, 3, hr, hr' => cases hr; cases hr'; omega
    | 0, 4, hr, hr' => cases hr; cases hr'; omega
    | 0, 5, hr, hr' => cases hr; cases hr'; omega
    | 1, 0, hr, hr' => cases hr; cases hr'; omega
    | 1, 2, hr, hr' => cases hr; cases hr'; omega
    | 1, 3, hr, hr' => cases hr; cases hr'; omega
    | 1, 4, hr, hr' => cases hr; cases hr'; omega
    | 1, 5, hr, hr' => cases hr; cases hr'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => exact absurd (by decide) hro'
    | 3, _, _, _ => exact absurd (by decide) hro'
    | 4, _, _, _ => exact absurd (by decide) hro'
    | 5, _, _, _ => exact absurd (by decide) hro'
  · simp only [labWords, gotWords, gotSyms, List.mapIdx_cons, List.mapIdx_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb : ∀ j (hj : j < labs.length),
        ((Cut2.entry frameSize [(Reg64.rdi.idx, 16), (Reg64.rsi.idx, 96)] labs labWords 33
          baseRo).envAt k (entryG c.m0 frameSize labs) c.m0).base (3 + j) =
          (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj =>
      entry_label_base (rest := [(Reg64.rdi.idx, 16), (Reg64.rsi.idx, 96)]) hj
    rcases hw with rfl | rfl | rfl
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 0 (by decide)]
      show c.m0.dmem.get? (gotAddr "malloc" + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.label! "malloc").toBitVec i)
      rw [Nat.zero_add]
      exact bytes_of_wordAt (he.rt.2.2.2.2.1.1 _ hmal).1 i hi
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 1 (by decide)]
      show c.m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.label! "free").toBitVec i)
      rw [Nat.zero_add]
      exact bytes_of_wordAt (he.rt.2.2.2.2.1.1 _ hfree).1 i hi
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 2 (by decide)]
      show c.m0.dmem.get? (addrOf ownLowLabel + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 65536) i)
      have hl := he.lowBytes i (by simpa using hi)
      rw [Nat.zero_add, hl]
      simp only at hi
      interval_cases i <;> rfl

/-- **The entry's cut holds at the entry**, with the spills' alignment. -/
theorem entry_at (he : Entry c) :
    At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have h := entry_at0 (k := k) he
  exact { h with
    m := { h.m with
      bounds := fun x n hx => align_ok he (n := frameSize + 8) rfl (x, n) hx } }

end

end ProverX64V3Clmul.Execute.SegRun.Own
