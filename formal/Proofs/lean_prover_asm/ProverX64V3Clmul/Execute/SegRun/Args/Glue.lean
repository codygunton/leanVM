module

public import ProverX64V3Clmul.Execute.SegRun.Args.Call

/-!
# `Prediction::args` (x86-64): facts every step uses

- `cut_ghosts`, `base_clean`: every cut's first seven regions (`baseRs`) are the frame, the result,
  the prediction, `emptyTable` and the three constant pools, all clean;
- `rsp_of`, `align_ok`: RSP at a leaf, the spills' alignment at a cut;
- `RtNow.leaf`: the runtime after a leaf whose writes are safe; `writes_safe` for the frame, the
  result and a block's window;
- `gOf_keep'`: the ghosts an edge does not give.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- The `n` bytes from `b` lie in the block `q`. -/
def Within (b : BitVec 64) (n : Nat) (q : BitVec 64 × Nat) : Prop :=
  q.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ q.1.toNat + q.2

end

public section


theorem baseRs_len : baseRs.length = 7 := rfl

theorem entry_rs : entry.rs = baseRs ++ [] := rfl
theorem entry_labels : entry.labels = baseLabels := rfl

/-! ## Ghosts an edge does not give -/

section
variable [Kraken.Labels]

theorem gOf_keep' {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) {env : Env} :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

end

variable [Host] {k : Nat} {c : Call}

/-- **The base regions' ghosts**, at any cut. -/
theorem cut_ghosts {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c H B P g st) :
    g 17 = c.base ∧ g Reg64.rdi.idx = c.out ∧ g Reg64.rsi.idx = c.pr ∧
      g 18 = addrOf emptyTableLabel ∧ g 19 = addrOf mulLookupLabel ∧
      g 20 = addrOf lanesLookupLabel ∧ g 21 = addrOf stepLabel := by
  have hreg : ∀ r, r < 7 → (B.envAt k g st.data).regions[r]? =
      ([(g 17, frameSize + 8), (g Reg64.rdi.idx, 32), (g Reg64.rsi.idx, 96), (g 18, 32), (g 19, 16),
        (g 20, 16), (g 21, 16)] : List _)[r]? := fun r hr => by
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)]
    rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> rfl
  have hl : ∀ l r, (l, r) ∈ baseLabels →
      (B.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by
      simp only [Cut2.S, init, hlab]
      simp only [baseLabels, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, hA.fixed.regs .rsi, ?_, ?_, ?_, ?_⟩
  · have := hl emptyTableLabel 3 (by simp [baseLabels])
    rwa [Env.base_eq (hreg 3 (by decide))] at this
  · have := hl mulLookupLabel 4 (by simp [baseLabels])
    rwa [Env.base_eq (hreg 4 (by decide))] at this
  · have := hl lanesLookupLabel 5 (by simp [baseLabels])
    rwa [Env.base_eq (hreg 5 (by decide))] at this
  · have := hl stepLabel 6 (by simp [baseLabels])
    rwa [Env.base_eq (hreg 6 (by decide))] at this

/-- **The base regions are clean.** -/
theorem base_clean (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c H B P g st) {r : Nat} (hr : r < 7) {b : BitVec 64} {n : Nat}
    (hb : (B.envAt k g st.data).regions[r]? = some (b, n)) : Clean c b n := by
  obtain ⟨h17, h5, h4, h18, h19, h20, h21⟩ := cut_ghosts hrs hlab hA
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at hb'
  match r, hr, hb' with
  | 0, _, hb' => cases hb'; rw [h17]; exact he.frame_clean
  | 1, _, hb' => cases hb'; rw [h5]; exact he.out_clean
  | 2, _, hb' => cases hb'; rw [h4]; exact he.pred_clean
  | 3, _, hb' => cases hb'; rw [h18]; exact he.table_clean
  | 4, _, hb' => cases hb'; rw [h19]; exact he.const_clean (q := argsConsts[1]) (List.getElem_mem ..)
  | 5, _, hb' => cases hb'; rw [h20]; exact he.const_clean (q := argsConsts[2]) (List.getElem_mem ..)
  | 6, _, hb' => cases hb'; rw [h21]; exact he.const_clean (q := argsConsts[3]) (List.getElem_mem ..)

/-- Region 0 of a cut: the frame. -/
theorem region0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c H B P g st) :
    (B.envAt k g st.data).regions[0]? = some (c.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get, hrs]
  simp only [baseRs, List.cons_append, List.getElem?_cons_zero, Option.map_some,
    hA.fixed.base_eq]

/-- Region 1 of a cut: the result. -/
theorem region1 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c H B P g st) :
    (B.envAt k g st.data).regions[1]? = some (c.out, 32) := by
  show (B.regions g)[1]? = _
  rw [Cut.regions_get, hrs]
  simp only [baseRs, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, hA.fixed.regs .rdi]

/-- **RSP at a leaf** pointing `o` bytes into the frame. -/
theorem rsp_of {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c H B P g st)
    {S : SState} {d' : MachineData} (hm : Match (B.envAt k g st.data) S d') {o : Nat}
    (hs : S.reg .rsp = some (.ptr 0 o)) : rspOf d' = c.base + BitVec.ofNat 64 o := by
  rw [show rspOf d' = _ from hm.regs .rsp _ hs, eval_ptr (region0 hrs hA)]

omit [Host] in
/-- **The cuts' alignment facts** at any cut whose first regions are the base ones: the pools
16-aligned, the frame's spills aligned. -/
theorem align_ok [Kraken.Labels] (he : Entry c) {env : Env} {n : Nat}
    (h0 : env.regions[0]? = some (c.base, n))
    (h4 : env.regions[4]? = some (addrOf mulLookupLabel, 16))
    (h5 : env.regions[5]? = some (addrOf lanesLookupLabel, 16))
    (h6 : env.regions[6]? = some (addrOf stepLabel, 16)) :
    ∀ q ∈ baseBounds, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2, h3, h4'⟩ := he.rsp_toNat
  simp only [frameSize] at h4'
  have hF : argsFrame = 224 := rfl
  have hal := he.align
  have a4 : (addrOf mulLookupLabel).toNat % 16 = 0 := (he.consts argsConsts[1] (List.getElem_mem ..)).2.2.1
  have a5 : (addrOf lanesLookupLabel).toNat % 16 = 0 := (he.consts argsConsts[2] (List.getElem_mem ..)).2.2.1
  have a6 : (addrOf stepLabel).toNat % 16 = 0 := (he.consts argsConsts[3] (List.getElem_mem ..)).2.2.1
  intro q hq
  simp only [baseBounds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq h4, BitVec.ofInt_ofNat, BitVec.add_zero,
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq h5, BitVec.ofInt_ofNat, BitVec.add_zero,
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq h6, BitVec.ofInt_ofNat, BitVec.add_zero,
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  all_goals
  · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq h0, BitVec.ofInt_natCast,
      toNat_add_ofNat _ _ (by omega),
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

section
omit [Host]
variable [Kraken.Labels]

/-- A function block's window: its bytes heapish, safe, mapped. -/
theorem RtNow.within {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {q : BitVec 64 × Nat} (hq : q ∈ bl) {b : BitVec 64} {n : Nat}
    (hw : Within b n q) :
    ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) ∧ ByteSafe σ' (b + BitVec.ofNat 64 i) ∧
      (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  have hH := hrt.handed q hq
  have hnw := hH.2.1
  unfold NoWrap at hnw
  obtain ⟨h1, h2⟩ := hw
  have heq : b + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 (b.toNat - q.1.toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [heq]
  exact ⟨hrt.heapish hq _ (by omega), hrt.safe hq (by omega), hH.1 _ (by omega)⟩

omit [Kraken.Labels] in
/-- A window `[o, o + n)` of a block. -/
theorem within_of {q : BitVec 64 × Nat} (hnw : NoWrap q.1 q.2) {o n : Nat} (h : o + n ≤ q.2)
    (hn : 0 < n) :
    Within (q.1 + BitVec.ofNat 64 o) n q := by
  unfold NoWrap at hnw
  unfold Within
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

end

/-! ## Writes and the runtime -/

/-- **The runtime after a leaf** whose writes are in the ranges `lim`, each in a region whose bytes
are safe. -/
theorem RtNow.leaf {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c H B P g st) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    (hrt : RtNow c σ' bl st.data) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true)
    (hs : ∀ q ∈ lim, ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i)) : RtNow c σ' bl d' := by
  refine hrt.keep (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    (fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_) fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  all_goals
    obtain ⟨hle, hsafe⟩ := hs q hq b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  · exact hsafe i hi
  · exact hA.wf.mapped q.1 b sz hb i hi

/-- The writable regions' bytes are safe: the frame, the result, a block's window. -/
theorem writes_safe (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c H B P g st) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    {d : MachineData} (hrt : RtNow c σ' bl d) {r : Nat}
    (hr : r = 0 ∨ r = 1 ∨ ∀ b n, (B.envAt k g st.data).regions[r]? = some (b, n) →
      ∃ q ∈ bl, Within b n q) {b : BitVec 64} {n : Nat}
    (hb : (B.envAt k g st.data).regions[r]? = some (b, n)) : ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i) := by
  intro i hi
  rcases hr with rfl | rfl | hr
  · rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact he.safe_frame hrt.own hi
  · rw [region1 hrs hA, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact he.safe_out hrt.own hi
  · obtain ⟨q, hq, hw⟩ := hr b n hb
    exact (hrt.within hq hw i hi).2.1

end

end ProverX64V3Clmul.Execute.SegRun.Args
