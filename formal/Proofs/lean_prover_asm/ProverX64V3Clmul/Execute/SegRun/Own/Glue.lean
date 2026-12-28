module

public import ProverX64V3Clmul.Execute.SegRun.Own.Facts

/-!
# `Prediction::own` (x86-64): facts every step uses

- `cut_ghosts`, `base_clean`: every cut's first six regions (`baseRs`) are the frame, the result,
  the prediction, the GOT slots of `malloc` and `free` and `LOW`, all clean;
- `RegsOk c bl E`: each region of `E` is clean or lies in one of the function's blocks `bl`;
  `regsOk_base`, `regsOk_win` give it at the cuts;
- `rsp_of`, `align_ok`: RSP at a leaf, the spills' alignment at a cut;
- `RtNow.leaf`: the runtime after a leaf whose writes are safe; `writes_safe` for the frame, the
  result and a block's window;
- `callEff_regs`: a call into the runtime from a cut whose regions are `RegsOk` is a `CallEff`;
- `gOf_keep'`, `gC_keep`: the ghosts an edge does not give.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Fr (not_own_clean heapish_not_clean)

@[expose] public section

variable {A : Type}

/-- Each region of `E` is clean or lies in one of the blocks `bl`. -/
def RegsOk [Kraken.Labels] (c : Call A) (bl : List (BitVec 64 × Nat)) (E : Env) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
    Clean c b n ∨ ∃ q ∈ bl, Within b n q

end

public section

variable {A : Type}

theorem baseRs_len : baseRs.length = 6 := rfl

theorem entry_rs : entry.rs = baseRs ++ [] := rfl
theorem entry_labels : entry.labels = baseLabels := rfl

/-! ## Ghosts an edge does not give -/

section
variable [Kraken.Labels]

theorem gOf_keep' {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) {env : Env} :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

theorem gC_keep {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {j : Nat}
    (hr : res.find? (fun q ↦ q.2 == j) = none) (h : σ.lookup j = none) {env : Env}
    {d : MachineData} : gC σ res [] env d j = env.vars j := by
  simp only [gC, hr, List.find?_nil, sv, h, Option.getD_none]
  rfl

end

variable [Host] {k : Nat} {c : Call A}

/-- **The base regions' ghosts**, at any cut. -/
theorem cut_ghosts {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) :
    g 17 = c.base ∧ g Reg64.rdi.idx = c.out ∧ g Reg64.rsi.idx = c.pr ∧
      g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "free" ∧ g 20 = addrOf ownLowLabel := by
  have hreg : ∀ r, r < 6 → (B.envAt k g st.data).regions[r]? =
      ([(g 17, frameSize + 8), (g Reg64.rdi.idx, 16), (g Reg64.rsi.idx, 96), (g 18, 8), (g 19, 8),
        (g 20, 4)] : List _)[r]? := fun r hr => by
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)]
    rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl
  have hl : ∀ l r, (l, r) ∈ baseLabels →
      (B.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by
      simp only [Cut2.S, init, hlab]
      simp only [baseLabels, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, hA.fixed.regs .rsi, ?_, ?_, ?_⟩
  · have := hl (gotLabel "malloc") 3 (by simp [baseLabels])
    rwa [Env.base_eq (hreg 3 (by decide))] at this
  · have := hl (gotLabel "free") 4 (by simp [baseLabels])
    rwa [Env.base_eq (hreg 4 (by decide))] at this
  · have := hl lowLabel 5 (by simp [baseLabels])
    rwa [Env.base_eq (hreg 5 (by decide))] at this

/-- **The base regions are clean.** -/
theorem base_clean (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) {r : Nat} (hr : r < 6) {b : BitVec 64} {n : Nat}
    (hb : (B.envAt k g st.data).regions[r]? = some (b, n)) : Clean c b n := by
  obtain ⟨h17, h5, h4, h18, h19, h20⟩ := cut_ghosts hrs hlab hA
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at hb'
  match r, hr, hb' with
  | 0, _, hb' => cases hb'; rw [h17]; exact he.frame_clean
  | 1, _, hb' => cases hb'; rw [h5]; exact he.out_clean
  | 2, _, hb' => cases hb'; rw [h4]; exact he.pred_clean
  | 3, _, hb' => cases hb'; rw [h18]; exact he.got_clean (by decide)
  | 4, _, hb' => cases hb'; rw [h19]; exact he.got_clean (by decide)
  | 5, _, hb' => cases hb'; rw [h20]; exact he.low_clean

/-- Region 0 of a cut: the frame. -/
theorem region0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) :
    (B.envAt k g st.data).regions[0]? = some (c.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get, hrs]
  simp only [baseRs, List.cons_append, List.getElem?_cons_zero, Option.map_some,
    hA.fixed.base_eq]

/-- Region 1 of a cut: the result. -/
theorem region1 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) :
    (B.envAt k g st.data).regions[1]? = some (c.out, 16) := by
  show (B.regions g)[1]? = _
  rw [Cut.regions_get, hrs]
  simp only [baseRs, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, hA.fixed.regs .rdi]

/-- **RSP at a leaf** pointing `o` bytes into the frame. -/
theorem rsp_of {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel)
    {S : SState} {d' : MachineData} (hm : Match (B.envAt k g st.data) S d') {o : Nat}
    (hs : S.reg .rsp = some (.ptr 0 o)) : rspOf d' = c.base + BitVec.ofNat 64 o := by
  rw [show rspOf d' = _ from hm.regs .rsp _ hs, eval_ptr (region0 hrs hA)]

omit [Host] in
/-- **The spills' alignment** at any cut whose region 0 is the frame. -/
theorem align_ok [Kraken.Labels] (he : Entry c) {env : Env} {n : Nat}
    (h0 : env.regions[0]? = some (c.base, n)) : ∀ q ∈ spillAligned, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hO : ownFrame = 128 := rfl
  simp only [frameSize] at h4
  have hal := he.align
  intro q hq
  simp only [spillAligned, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
  · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq h0, BitVec.ofInt_natCast,
      toNat_add_ofNat _ _ (by omega),
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-! ## Writes and the runtime -/

/-- **The runtime after a leaf** whose writes are in the ranges `lim`, each in a region whose bytes
are safe. -/
theorem RtNow.leaf {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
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
    (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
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

/-- **A call into the runtime** from a cut whose regions are `RegsOk`: a `CallEff`. -/
theorem callEff_regs (he : Entry c) {E : Env} {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hd : rspOf d1 = c.base)
    (hk0 : c.fr.Keeps d1) {G R : BitVec 64 → Prop} (hG : ∀ a, G a → Heapish c a)
    (hGb : ∀ q ∈ bl, ∀ b n, Within b n q → ∀ i < n, ¬G (b + BitVec.ofNat 64 i))
    (hR : ∀ a, R a → G a) (hpost : RtPostRel c.rt c.S σ' σ'' G R d1 d2) (hregs : RegsOk c bl E)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff E (Out c) c.m0 B g' p clim (rtFoot c σ' d1 G) d1 d2 c.fr.rel :=
  callEff_rt he hrt hd hk0 hG hR hpost hmapped fun r b n hr i hi => by
    rcases hregs r b n hr with hc | ⟨q, hq, hw⟩
    · exact ⟨not_own_clean hrt.own hc hi, he.not_scratch_clean hd hc hi,
        fun h => heapish_not_clean (hG _ h) hc hi rfl⟩
    · obtain ⟨hh, hs, -⟩ := hrt.within hq hw i hi
      refine ⟨hs.1, fun h => he.not_scratchRet_of_heapish hh (he.scratch_sub hd ?_),
        hGb q hq b n hw i hi⟩
      unfold scratch InRange at h
      unfold scratchRet InRange
      omega

/-- **The base regions are `RegsOk`** (a cut with no windows). -/
theorem regsOk_base (he : Entry c) {B : Cut2} (hrs : B.rs = baseRs ++ [])
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) (bl : List (BitVec 64 × Nat)) :
    RegsOk c bl (B.envAt k g st.data) := fun r b n hb => by
  have hr : r < 6 := by
    have := regions_lt (B := B.toCut) (g' := g) hb
    rw [hrs] at this
    simpa [baseRs] using this
  exact .inl (base_clean he hrs hlab hA hr hb)

end

end ProverX64V3Clmul.Execute.SegRun.Own
