module

public import ProverX64V3Clmul.Execute.PlaceValue.Kit
public import ProverX64V3Clmul.Execute.PlaceValue.Bytes

/-!
# `place_value` (x86-64): facts every step uses

- `cut_ghosts`, `base_clean`: every cut's first twelve regions (`baseRs`) are the frame, the
  result, the lanes, the GOT slots of `malloc`, `memcpy` and `free` and the six pools, all clean;
- `RegsOk c bl E`: each region of `E` is clean or one of the function's blocks `bl`;
- `rsp_of`, `bounds_ok`: RSP at a leaf, `.LCPI195_0`'s alignment at a cut;
- `RtNow.leaf`: the runtime after a leaf whose writes are safe (`writes_safe`);
- `same_clean`: a clean range's bytes at a cut are the entry's;
- `gOf_keep`, `gC_keep`: the ghosts an edge does not give.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk (placedBytes placeValueTables)

@[expose] public section

/-- No heap part: every byte the function writes is in a dirty range. -/
abbrev noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- Each region of `E` is clean or one of the blocks `bl`. -/
def RegsOk [Kraken.Labels] (c : Call) (bl : List (BitVec 64 × Nat)) (E : Env) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → Clean c b n ∨ (b, n) ∈ bl

end

public section

theorem baseRs_len : baseRs.length = 12 := rfl

/-- An edge's leaf writes within its ranges. -/
theorem edgeOk2_within {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- A call leaf writes within its ranges. -/
theorem callOk2_within {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {S : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A B p S lim clim cp = true) :
    writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

section
variable [Kraken.Labels]

theorem gOf_keep {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) {env : Env} :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

theorem gC_keep {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {j : Nat}
    (hr : res.find? (fun q ↦ q.2 == j) = none) (h : σ.lookup j = none) {env : Env}
    {d : MachineData} : gC σ res [] env d j = env.vars j := by
  simp only [gC, hr, List.find?_nil, sv, h, Option.getD_none]
  rfl

omit [Kraken.Labels] in
theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) :
    scratchRet m S a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

end

variable [Host] {k : Nat} {c : Call}

/-- **The base regions' ghosts**, at any cut. -/
theorem cut_ghosts {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) :
    g 17 = c.base ∧ g Reg64.rdi.idx = c.out ∧ g Reg64.rcx.idx = c.lp ∧
      g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy" ∧ g 20 = gotAddr "free" ∧
      g 21 = addrOf ".LCPI195_0" ∧ g 22 = addrOf ".LCPI195_1" ∧ g 23 = addrOf ".LCPI195_2" ∧
      g 24 = addrOf ".LCPI195_3" ∧ g 25 = addrOf ".LCPI195_4" ∧ g 26 = addrOf ".LCPI195_5" := by
  have hreg : ∀ r, r < 12 → (B.envAt k g st.data).regions[r]? = (baseRs.map fun p ↦ (g p.1, p.2))[r]? :=
    fun r hr => by
      show (B.regions g)[r]? = _
      rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega),
        List.getElem?_map]
  have hl : ∀ l r, (l, r) ∈ baseLabels →
      (B.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by
      simp only [Cut2.S, init, hlab]
      simp only [baseLabels, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  have lab : ∀ l r j sz, (l, r) ∈ baseLabels → r < 12 → baseRs[r]? = some (j, sz) →
      g j = (Kraken.Labels.label! l).toBitVec := fun l r j sz h hr hb => by
    have := hl l r h
    rwa [Env.base_eq (b := g j) (n := sz) (by rw [hreg r hr, List.getElem?_map, hb]; rfl)] at this
  exact ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, hA.fixed.regs .rcx,
    lab _ 3 18 8 (by simp [baseLabels]) (by decide) rfl, lab _ 4 19 8 (by simp [baseLabels]) (by decide) rfl,
    lab _ 5 20 8 (by simp [baseLabels]) (by decide) rfl, lab _ 6 21 32 (by simp [baseLabels]) (by decide) rfl,
    lab _ 7 22 8 (by simp [baseLabels]) (by decide) rfl, lab _ 8 23 8 (by simp [baseLabels]) (by decide) rfl,
    lab _ 9 24 8 (by simp [baseLabels]) (by decide) rfl, lab _ 10 25 8 (by simp [baseLabels]) (by decide) rfl,
    lab _ 11 26 8 (by simp [baseLabels]) (by decide) rfl⟩

/-- The pools' regions, by their labels. -/
theorem pool_clean (he : Entry c) {l : Label} {n : Nat}
    (hl : (l, n) ∈ placeValueTables.map fun t ↦ (t.1, t.2.length)) : Clean c (addrOf l) n := by
  obtain ⟨t, ht, he'⟩ := List.mem_map.mp hl
  cases he'
  exact he.clean_read (he.reads _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))).1

/-- The lanes' first 24 bytes are clean. -/
theorem lanes_clean (he : Entry c) : Clean c c.lp 24 := by
  have h : Clean c c.lp 200 := he.clean_read (he.reads _ List.mem_cons_self).1
  have h2 := h.sub (o := 0) (n' := 24) (by omega) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h2

/-- **The base regions are clean.** -/
theorem base_clean (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) {r : Nat} (hr : r < 12) {b : BitVec 64} {n : Nat}
    (hb : (B.envAt k g st.data).regions[r]? = some (b, n)) : Clean c b n := by
  obtain ⟨h17, h5, h2, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := cut_ghosts hrs hlab hA
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at hb'
  have pc := fun l n (h : (l, n) ∈ placeValueTables.map fun t ↦ (t.1, t.2.length)) ↦
    pool_clean he h
  match r, hr, hb' with
  | 0, _, hb' => cases hb'; rw [h17]; exact he.frame_clean
  | 1, _, hb' => cases hb'; rw [h5]; exact he.out_clean
  | 2, _, hb' => cases hb'; rw [h2]; exact lanes_clean he
  | 3, _, hb' => cases hb'; rw [h18]; exact he.got_clean (by decide)
  | 4, _, hb' => cases hb'; rw [h19]; exact he.got_clean (by decide)
  | 5, _, hb' => cases hb'; rw [h20]; exact he.got_clean (by decide)
  | 6, _, hb' => cases hb'; rw [h21]; exact pc _ _ (by decide)
  | 7, _, hb' => cases hb'; rw [h22]; exact pc _ _ (by decide)
  | 8, _, hb' => cases hb'; rw [h23]; exact pc _ _ (by decide)
  | 9, _, hb' => cases hb'; rw [h24]; exact pc _ _ (by decide)
  | 10, _, hb' => cases hb'; rw [h25]; exact pc _ _ (by decide)
  | 11, _, hb' => cases hb'; rw [h26]; exact pc _ _ (by decide)

/-- Region `r < 12` of a cut, by the base regions. -/
theorem region_base {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} {d : MachineData} {r : Nat} (hr : r < 12) :
    (B.envAt k g d).regions[r]? = (baseRs[r]?).map fun p ↦ (g p.1, p.2) := by
  show (B.regions g)[r]? = _
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)]

/-- Region 0 of a cut: the frame. -/
theorem region0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) :
    (B.envAt k g st.data).regions[0]? = some (c.base, fsz + 8) := by
  rw [region_base hrs (by decide)]
  simp only [baseRs, List.getElem?_cons_zero, Option.map_some, hA.fixed.base_eq]

/-- Region 1 of a cut: the result. -/
theorem region1 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) :
    (B.envAt k g st.data).regions[1]? = some (c.out, 56) := by
  rw [region_base hrs (by decide)]
  simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    hA.fixed.regs .rdi]

/-- **RSP at a leaf** pointing `o` bytes into the frame. -/
theorem rsp_of {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own))
    {S : SState} {d' : MachineData} (hm : Match (B.envAt k g st.data) S d') {o : Nat}
    (hs : S.reg .rsp = some (.ptr 0 o)) : rspOf d' = c.base + BitVec.ofNat 64 o := by
  rw [show rspOf d' = _ from hm.regs .rsp _ hs, eval_ptr (region0 hrs hA)]

omit [Host] in
/-- **`.LCPI195_0`'s alignment** at a cut whose region 6 is it. -/
theorem bounds_ok [Kraken.Labels] (he : Entry c) {env : Env}
    (h6 : env.base 6 = addrOf ".LCPI195_0") : ∀ q ∈ bounds0, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bounds0, List.mem_singleton] at hq
  subst hq
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, h6]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := he.align0
  omega

/-! ## Writes and the runtime -/

/-- **The runtime after a leaf** whose writes are in the ranges `lim`, each in a region whose bytes
are safe. -/
theorem RtNow.leaf {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    (hrt : RtNow c σ' bl st.data) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true)
    (hs : ∀ q ∈ lim, ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i)) : RtNow c σ' bl d' := by
  refine hrt.keep (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    (fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_) fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  · obtain ⟨hle, hsafe⟩ := hs q hq b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hsafe i hi
  · obtain ⟨hle, -⟩ := hs q hq b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hA.wf.mapped _ b sz hb i hi

/-- The writable regions' bytes are safe: the frame, the result, a block. -/
theorem writes_safe (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    {d : MachineData} (hrt : RtNow c σ' bl d) {r : Nat}
    (hr : r = 0 ∨ r = 1 ∨ ∀ b n, (B.envAt k g st.data).regions[r]? = some (b, n) → (b, n) ∈ bl)
    {b : BitVec 64} {n : Nat}
    (hb : (B.envAt k g st.data).regions[r]? = some (b, n)) : ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i) := by
  intro i hi
  rcases hr with rfl | rfl | hr
  · rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact he.safe_frame hrt.own hi
  · rw [region1 hrs hA, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact he.safe_out hrt.own hi
  · exact hrt.safe (hr b n hb) hi

/-- **A call into the runtime** from a cut whose regions are `RegsOk`: a `CallEff`. -/
theorem callEff_regs (he : Entry c) {E : Env} {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hd : rspOf d1 = c.base)
    (hk0 : KeptRel (rtRel c.σ.own) c.m0.dmem d1.dmem) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → Heapish c a)
    (hGb : ∀ q ∈ bl, ∀ i < q.2, ¬G (q.1 + BitVec.ofNat 64 i))
    (hpost : RtPost c.rt c.S σ' σ'' G d1 d2)
    (hregs : RegsOk c bl E)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff E (Out c) c.m0 B g' p clim (rtFoot c σ' d1 G) d1 d2 (rtRel c.σ.own) :=
  callEff_rt he hrt hd hk0 hG hpost hmapped fun r b n hr i hi => by
    rcases hregs r b n hr with hc | hq
    · exact ⟨not_own_clean hrt.own hc hi, he.not_scratch_clean hd hc hi,
        fun h => heapish_not_clean (hG _ h) hc hi rfl⟩
    · have hh := hrt.heapish hq i hi
      exact ⟨(hrt.safe hq hi).1,
        fun h => he.not_scratchRet_of_heapish hh (he.scratch_sub hd (scratchRet_of_scratch h)),
        hGb _ hq i hi⟩

/-- **The base regions are `RegsOk`**. -/
theorem regsOk_base (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) (bl : List (BitVec 64 × Nat))
    (hmore : ∀ r, 12 ≤ r → ∀ b n, (B.envAt k g st.data).regions[r]? = some (b, n) → (b, n) ∈ bl) :
    RegsOk c bl (B.envAt k g st.data) := fun r b n hb => by
  by_cases hr : r < 12
  · exact .inl (base_clean he hrs hlab hA hr hb)
  · exact .inr (hmore r (by omega) b n hb)

/-- The frame's range of a leaf (`lim0`) is in a region whose bytes are safe. -/
theorem frame_writes (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    {d : MachineData} (hrt : RtNow c σ' bl d) :
    ∀ q ∈ lim0, ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i) := fun q hq b n hb => by
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  have h0 := hb
  rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨-, rfl⟩ := h0
  exact ⟨by simp [fsz], writes_safe he hrs hA hrt (.inl rfl) hb⟩

/-- A base region is not empty. -/
theorem base_pos {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} {d : MachineData} {r : Nat} (hr : r < 12) {b : BitVec 64} {n : Nat}
    (h : (B.envAt k g d).regions[r]? = some (b, n)) : 0 < n := by
  have hpos : ∀ r < 12, 0 < ((baseRs[r]?).map (·.2)).getD 0 := by decide
  rw [region_base hrs hr] at h
  cases hp : baseRs[r]? with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    cases h
    have := hpos r hr
    rw [hp] at this
    exact this

/-- A cut whose regions are the base regions has no region from `12` on. -/
theorem lt12 {B : Cut2} (hrs : B.rs = baseRs ++ []) {g : Nat → BitVec 64} {d : MachineData}
    {r : Nat} {b : BitVec 64} {n : Nat} (h : (B.envAt k g d).regions[r]? = some (b, n)) : r < 12 := by
  refine Classical.byContradiction fun hr => ?_
  change (B.regions g)[r]? = _ at h
  rw [Cut.regions_get, hrs, List.append_nil, List.getElem?_eq_none (by rw [baseRs_len]; omega)] at h
  cases h

/-- **The frame's range of a leaf is in the frame.** -/
theorem inLim_frame {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own))
    {a : BitVec 64} (h : InLim (B.envAt k g st.data) lim0 a) : InRange c.base (fsz + 8) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw := hA.wf.noWrap 0 _ _ (region0 hrs hA)
  rw [inRange_iff hnw]
  simp only [fsz] at h1 h2 ⊢
  omega

/-- **A clean range apart from the frame keeps its bytes** across a cut whose dirty range is the
frame's and a leaf from it that writes the frame. -/
theorem clean_kept (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) (hdirty : B.dirty = lim0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH B P g st (rtRel c.σ.own)) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d') (hW : writesWithin S lim0 = true) {b : BitVec 64}
    {n : Nat} (hc : Clean c b n) (hfr : Apart c.base (fsz + 8) b n) {i : Nat} (hi : i < n) :
    d'.dmem.get? (b + BitVec.ofNat 64 i) = c.m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  have hs := hA.frame.trans (hm.sameOutside_within hA.wf hW)
  have hnf : ¬InRange c.base (fsz + 8) (b + BitVec.ofNat 64 i) :=
    Apart.not_inRange (Apart.symm' hfr) hc.1 he.frame_clean.1 hi
  refine hs _ fun h => ?_
  rcases h with (h | h | h | h) | h
  · rw [hdirty] at h
    exact hnf (inLim_frame hrs hA h)
  · exact h
  · exact hc.2.2 i hi h
  · have := hc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)
  · exact hnf (inLim_frame hrs hA h)

omit [Host] in
/-- Two cuts over the base regions agree on them where their ghosts do. -/
theorem regions_base_eq {B B' : Cut2} {more more' : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hrs' : B'.rs = baseRs ++ more') {g g' : Nat → BitVec 64} (hg : ∀ j, g' j = g j) {r : Nat}
    (hr : r < 12) : (B'.regions g')[r]? = (B.regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get, hrs, hrs',
    List.getElem?_append_left (by rw [baseRs_len]; omega),
    List.getElem?_append_left (by rw [baseRs_len]; omega)]
  simp only [hg]

/-- A heapish byte is not written by a leaf's frame range. -/
theorem not_inLim_frame (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) H B P g st (rtRel c.σ.own)) {a : BitVec 64} (hh : Heapish c a) :
    ¬InLim (B.envAt k g st.data) lim0 a := fun h => by
  have hin := inLim_frame hrs hA h
  have hnw := he.frame_clean.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  obtain ⟨j, hj, rfl⟩ := addr_of_range hin.1 hin.2
  exact heapish_not_clean hh he.frame_clean hj rfl

omit [Host] in
/-- A byte of a leaf's range `q` inside its region, which does not wrap, is in the region. -/
theorem inRange_of_lim [Kraken.Labels] {E : Env} {q : Nat × Nat × Nat} {b : BitVec 64} {n : Nat}
    {a : BitVec 64} (hb : E.regions[q.1]? = some (b, n)) (hle : q.2.2 ≤ n) (hnw : NoWrap b n)
    (h : ∃ b' sz, E.regions[q.1]? = some (b', sz) ∧ b'.toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < b'.toNat + q.2.2) : InRange b n a := by
  obtain ⟨b', sz, hb', h1, h2⟩ := h
  rw [hb] at hb'
  cases hb'
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  omega

/-- Region 6 of a cut: `.LCPI195_0`, at ghost 21. -/
theorem base6 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} {d : MachineData} : (B.envAt k g d).base 6 = g 21 := by
  rw [Env.base_eq (n := 32) (by rw [region_base hrs (by decide)]; rfl)]

/-- **A clean range's bytes at a cut are the entry's**: it lies apart from the cut's dirty ranges,
which are in the frame, the result and the blocks `bl`. -/
theorem same_clean (he : Entry c) {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz (Out c) noH B P g st (rtRel c.σ.own))
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} (hrt : RtNow c σ' bl st.data)
    (hd : ∀ a, InLim (B.envAt k g st.data) B.dirty a →
      InRange c.base (fsz + 8) a ∨ InRange c.out placedBytes a ∨ ∃ q ∈ bl, InRange q.1 q.2 a)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) (hfr : Apart c.base (fsz + 8) b n)
    (hout : Apart c.out placedBytes b n) {i : Nat} (hi : i < n) :
    st.data.dmem.get? (b + BitVec.ofNat 64 i) = c.m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  refine hA.frame _ fun h => ?_
  have hnw := hc.1
  rcases h with h | h | h | h
  · rcases hd _ h with h | h | ⟨q, hq, h⟩
    · exact Apart.not_inRange (Apart.symm' hfr) hnw he.frame_clean.1 hi h
    · exact Apart.not_inRange (Apart.symm' hout) hnw he.out_clean.1 hi h
    · exact heapish_not_clean (hrt.heapish_in hq h) hc hi rfl
  · exact h
  · exact hc.2.2 i hi h
  · have := hc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

end

end ProverX64V3Clmul.Execute.PlaceValue
