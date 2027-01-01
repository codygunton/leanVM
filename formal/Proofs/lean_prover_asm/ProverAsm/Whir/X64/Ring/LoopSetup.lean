module

public import ProverAsm.Whir.X64.Ring.LoopWeight

/-!
# The coordinate weights' loops: their setup

From the challenges' copy (`cA`, `PA`) to the tables' loads (`cL`, `PL`, `cA_step`): no write; the tables (regions
6 and 7) at their labels' aliases and the frame past the weights (region 8) new, the weights' bytes from here on the
heap part (`HW`). From there to the first weight's head (`hO`, `WB 0`, `cL_step`): `.LCPI648_1`'s words loaded.

- `tab_facts`: a table of `.LCPI648_0`, `.LCPI648_1` apart from the frame and the sponge, aligned and mapped;
- `cL_regions`: `cL`'s regions after `cA`'s.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Field.Lanes
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- **At the tables' loads** (`cL`): `PA`; the regions past the frame apart from it; the tables at their labels,
aligned; the frame past the weights at `9856(%rsp)`. -/
def PL [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData)
    (sHat point : List E) (sponge : Sponge) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PA rt σ0 sc m0 sHat point sponge g d ∧ FrameApart m0 g ∧
    g 110 = (Kraken.Labels.label! tabA).toBitVec ∧ g 111 = (Kraken.Labels.label! tabB).toBitVec ∧
    (g 110).toNat % 16 = 0 ∧ (g 111).toNat % 16 = 0 ∧ g 160 = fragBase m0 + BitVec.ofNat 64 9864

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **A table of the loops**, `16` bytes at its label: apart from the frame with its return slot and from the
sponge, not wrapping, aligned to `16`, mapped, in the read-only data. -/
theorem tab_facts (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {t : Label × List UInt8} (ht : t ∈ openTables) (hl : t.2.length = 16)
    (hal : Statement.tableAlign t.1 = 16) :
    Apart (Kraken.Labels.label! t.1).toBitVec 16 (fragBase m0) 18016 ∧
      Apart (Kraken.Labels.label! t.1).toBitVec 16 (openRingLoc.ps m0) 240 ∧
      NoWrap (Kraken.Labels.label! t.1).toBitVec 16 ∧ (Kraken.Labels.label! t.1).toBitVec.toNat % 16 = 0 ∧
      Mapped m0.dmem (Kraken.Labels.label! t.1).toBitVec 16 ∧
      ∀ i < 16, InRegions ringRodata ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  have hro : ((Kraken.Labels.label! t.1).toBitVec, t.2.length) ∈ ringRodata :=
    List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have h1 := arg_apart h hS (List.mem_append_right _ hro) (by simp [hl])
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  obtain ⟨-, -, -, -, htab, -, -, -, -, -, -, ⟨-, hro'⟩, -⟩ := h
  have hps : (openRingLoc.ps m0, proverStateBytes) ∈ openRingLoc.regions b point sHat m0 :=
    by simp [RingLoc.regions, RingLoc.args]
  have h3 := (hro' _ hro).2 _ hps
  obtain ⟨⟨hby, halg⟩, ⟨hmap, hnw, -⟩⟩ := htab t ht
  rw [hl] at h1 h3 hmap hnw
  rw [hal] at halg
  simp only at h1
  refine ⟨?_, ?_, hnw, halg, hmap, fun i hi => ⟨_, hro, ?_⟩⟩
  · unfold Apart; rw [fragBase_toNat hR8]; omega
  · unfold Apart at h3 ⊢; simp only [proverStateBytes] at h3; omega
  · rw [hl]; exact inRange_add hi

omit [Host] in
theorem tabA_align : Statement.tableAlign tabA = 16 := by decide
omit [Host] in
theorem tabB_align : Statement.tableAlign tabB = 16 := by decide

/-- `.LCPI648_0`'s facts. -/
theorem tabA_facts (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) :
    Apart (Kraken.Labels.label! tabA).toBitVec 16 (fragBase m0) 18016 ∧
      Apart (Kraken.Labels.label! tabA).toBitVec 16 (openRingLoc.ps m0) 240 ∧
      NoWrap (Kraken.Labels.label! tabA).toBitVec 16 ∧ (Kraken.Labels.label! tabA).toBitVec.toNat % 16 = 0 ∧
      Mapped m0.dmem (Kraken.Labels.label! tabA).toBitVec 16 ∧
      ∀ i < 16, InRegions ringRodata ((Kraken.Labels.label! tabA).toBitVec + BitVec.ofNat 64 i) :=
  tab_facts h hS (t := (tabA, shuffleA)) (by simp [openTables, tabA]) rfl tabA_align

/-- `.LCPI648_1`'s facts. -/
theorem tabB_facts (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) :
    Apart (Kraken.Labels.label! tabB).toBitVec 16 (fragBase m0) 18016 ∧
      Apart (Kraken.Labels.label! tabB).toBitVec 16 (openRingLoc.ps m0) 240 ∧
      NoWrap (Kraken.Labels.label! tabB).toBitVec 16 ∧ (Kraken.Labels.label! tabB).toBitVec.toNat % 16 = 0 ∧
      Mapped m0.dmem (Kraken.Labels.label! tabB).toBitVec 16 ∧
      ∀ i < 16, InRegions ringRodata ((Kraken.Labels.label! tabB).toBitVec + BitVec.ofNat 64 i) :=
  tab_facts h hS (t := (tabB, [3, 4].flatMap wordBytes)) (by simp [openTables, tabB]) rfl tabB_align

theorem rodata_out {p : BitVec 64} (h : InRegions ringRodata p) : InRegions (ringOut b point.length m0) p :=
  let ⟨r, hr, hin⟩ := h
  ⟨r, List.mem_append_right _ hr, hin⟩

omit [Host] in
/-- **`cL`'s regions** under ghosts that keep `cA`'s below `40`: region 0 the frame below the weights, `cA`'s
regions 1 to 5, the tables and the frame past the weights. -/
theorem cL_regions {g g' : Nat → BitVec 64} (hk : ∀ j < 40, g' j = g j) {r : Nat} {a : BitVec 64} {n : Nat}
    (hr : (cL.regions g')[r]? = some (a, n)) :
    (r = 0 ∧ a = g 17 ∧ n = 5256) ∨ (0 < r ∧ r < 6 ∧ (cA.regions g)[r]? = some (a, n)) ∨
      (r = 6 ∧ a = g' 110 ∧ n = 16) ∨ (r = 7 ∧ a = g' 111 ∧ n = 16) ∨ (r = 8 ∧ a = g' 160 ∧ n = 8152) := by
  have mid : ∀ j < 40, ∀ (r' n' : Nat), (cL.regions g')[r']? = some (g' j, n') → (cA.regions g)[r']? = some (g j, n') →
      (cL.regions g')[r']? = some (a, n) → (cA.regions g)[r']? = some (a, n) := fun j hj r' n' e1 e2 h' => by
    rw [e1, Option.some.injEq] at h'
    rw [e2, ← h', hk j hj]
  match r, hr with
  | 0, hr =>
    rw [show (cL.regions g')[0]? = some (g' 17, 5256) from rfl, Option.some.injEq, Prod.mk.injEq] at hr
    exact .inl ⟨rfl, hr.1.symm.trans (hk 17 (by decide)), hr.2.symm⟩
  | 1, hr => exact .inr (.inl ⟨by decide, by decide, mid 18 (by decide) 1 8 rfl rfl hr⟩)
  | 2, hr => exact .inr (.inl ⟨by decide, by decide, mid 19 (by decide) 2 8 rfl rfl hr⟩)
  | 3, hr => exact .inr (.inl ⟨by decide, by decide, mid 20 (by decide) 3 48 rfl rfl hr⟩)
  | 4, hr => exact .inr (.inl ⟨by decide, by decide, mid 28 (by decide) 4 240 rfl rfl hr⟩)
  | 5, hr => exact .inr (.inl ⟨by decide, by decide, mid 26 (by decide) 5 1560 rfl rfl hr⟩)
  | 6, hr =>
    rw [show (cL.regions g')[6]? = some (g' 110, 16) from rfl, Option.some.injEq, Prod.mk.injEq] at hr
    exact .inr (.inr (.inl ⟨rfl, hr.1.symm, hr.2.symm⟩))
  | 7, hr =>
    rw [show (cL.regions g')[7]? = some (g' 111, 16) from rfl, Option.some.injEq, Prod.mk.injEq] at hr
    exact .inr (.inr (.inr (.inl ⟨rfl, hr.1.symm, hr.2.symm⟩)))
  | 8, hr =>
    rw [show (cL.regions g')[8]? = some (g' 160, 8152) from rfl, Option.some.injEq, Prod.mk.injEq] at hr
    exact .inr (.inr (.inr (.inr ⟨rfl, hr.1.symm, hr.2.symm⟩)))
  | r + 9, hr => exact absurd (regions_lt (B := cL.toCut) hr) (by show ¬ r + 9 < 9; omega)

omit [Host] in
theorem dirtyL_8a : (8, 32, 416) ∈ dirtyL := by decide
omit [Host] in
theorem dirtyL_8b : (8, 424, 1960) ∈ dirtyL := by decide

omit [Host] in
/-- `cA`'s dirty ranges: `cL`'s (`dirtyA`), the weights', the challenges' and the slices' copies. -/
theorem cA_dirty : ∀ q ∈ cA.dirty, q ∈ dirtyA ∨ q = (0, 5256, 9864) ∨ q = (0, 9896, 10280) ∨ q = (0, 10288, 11824) := by
  decide

/-- **A table is apart from `cL`'s writable regions**: the frame below the weights, the sponge, the states' buffer
and the frame past the weights. -/
theorem tab_apart (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st
      (rtRel σ0.own))
    {g' : Nat → BitVec 64} (hk40 : ∀ j < 40, g' j = g j) (e160 : g' 160 = fragBase m0 + BitVec.ofNat 64 9864)
    {x : BitVec 64} (tx0 : Apart x 16 (fragBase m0) 18016) (tx1 : Apart x 16 (openRingLoc.ps m0) 240)
    (txnw : NoWrap x 16) (txro : ∀ i < 16, InRegions ringRodata (x + BitVec.ofNat 64 i)) :
    ∀ r2 b2 n2, (cL.regions g')[r2]? = some (b2, n2) → r2 ∉ cL.ro → Apart x 16 b2 n2 := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hfb := fragBase_toNat (m := m0) hR8
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨⟨⟨⟨-, hbase, -, -, σ1, -, -, hfresh, -⟩, -⟩, -⟩, -⟩ := hA.p.1
  intro r2 b2 n2 hb2 hro
  have hro' : r2 ∉ [1, 2, 3, 6, 7] := hro
  rcases cL_regions hk40 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨h0, h6, hr2⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩
  · rw [h17]; exact apart_mono tx0 le_rfl (by omega)
  · rcases (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'; omega : r2 = 4 ∨ r2 = 5) with rfl | rfl
    · rw [show (cA.regions g)[4]? = some (g 28, 240) from rfl, hbase.2.2.2.1] at hr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr2)
      exact tx1
    · rw [show (cA.regions g)[5]? = some (g 26, 1560) from rfl] at hr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr2)
      refine apart_of_disjoint (by decide) (by decide) txnw hfresh.2.2.2.1 fun p h1 h2 => ?_
      obtain ⟨i, hi, rfl⟩ := off_of_inRange txnw h1
      exact fresh_not_out hoff hfresh h2 (rodata_out (txro i hi))
  · exact absurd (by simp) hro'
  · exact absurd (by simp) hro'
  · have h160n : (g' 160).toNat = (rspOf m0).toNat + 9856 := by
      rw [e160, toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb]; omega
    unfold Apart at tx0 ⊢; rw [h160n]; rw [hfb] at tx0; omega

/-- **A table's region at `cL`**, new: mapped, apart from the writable regions, read-only data. -/
theorem tab_fresh (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st
      (rtRel σ0.own))
    {g' : Nat → BitVec 64} (hk40 : ∀ j < 40, g' j = g j) (e160 : g' 160 = fragBase m0 + BitVec.ofNat 64 9864)
    {d : MachineData} (hkd : Kept st.data.dmem d.dmem) {r : Nat} (hr : r ∈ cL.ro) (hr5 : r ∉ cL.born) {x : BitVec 64}
    (tx0 : Apart x 16 (fragBase m0) 18016) (tx1 : Apart x 16 (openRingLoc.ps m0) 240) (txnw : NoWrap x 16)
    (txm : Mapped m0.dmem x 16) (txro : ∀ i < 16, InRegions ringRodata (x + BitVec.ofNat 64 i)) :
    Mapped d.dmem x 16 ∧ NoWrap x 16 ∧
      (∀ r2 b2 n2, r2 ≠ r → (cL.regions g')[r2]? = some (b2, n2) → (r ∉ cL.ro ∨ r2 ∉ cL.ro) → Apart x 16 b2 n2) ∧
      (r ∉ cL.born → ∀ i < 16, ¬ OutR S σ0 b point.length m0 (x + BitVec.ofNat 64 i)) ∧
      (r ∈ cL.born → ∀ i < 16, OutR S σ0 b point.length m0 (x + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (x + BitVec.ofNat 64 i) = none) :=
  ⟨fun i hi => (hA.kept.trans hkd).getRt (hoff _ (rodata_out (txro i hi))).1 (txm i hi), txnw,
    fun r2 b2 n2 _ hb2 hro => tab_apart h hoff hA hk40 e160 tx0 tx1 txnw txro r2 b2 n2 hb2 (hro.resolve_left
      (not_not.mpr hr)),
    fun _ i hi hO => hO.2 (rodata_out (txro i hi)), fun hb => absurd hb hr5⟩

/-- **`cA`'s regions past the frame are apart from it.** -/
theorem cA_apart {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st
      (rtRel σ0.own))
    {r : Nat} (h0 : 0 < r) {a : BitVec 64} {n : Nat} (hr : (cA.regions g)[r]? = some (a, n)) :
    Apart a n (fragBase m0) 18016 := by
  have h17 : g 17 = fragBase m0 := base17 hA
  have := hA.wf.disjointOf 0 r (g 17) a 18016 n (by show 0 ∉ [1, 2, 3]; decide) (by omega) rfl hr
  unfold Apart; rw [← h17]; omega

/-- **The frame past the weights at `cL`**, new: mapped, in the frame, apart from `cL`'s other regions. -/
theorem r8_fresh (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st
      (rtRel σ0.own))
    {g' : Nat → BitVec 64} (hk40 : ∀ j < 40, g' j = g j) (e110 : g' 110 = (Kraken.Labels.label! tabA).toBitVec)
    (e111 : g' 111 = (Kraken.Labels.label! tabB).toBitVec) (e160 : g' 160 = fragBase m0 + BitVec.ofNat 64 9864)
    {d : MachineData} (hkd : Kept st.data.dmem d.dmem) :
    Mapped d.dmem (g' 160) 8152 ∧ NoWrap (g' 160) 8152 ∧
      (∀ r2 b2 n2, r2 ≠ 8 → (cL.regions g')[r2]? = some (b2, n2) → Apart (g' 160) 8152 b2 n2) ∧
      ∀ i < 8152, ¬ OutR S σ0 b point.length m0 (g' 160 + BitVec.ofNat 64 i) := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hfb := fragBase_toNat (m := m0) hR8
  have h17 : g 17 = fragBase m0 := base17 hA
  have h160n : (g' 160).toNat = (rspOf m0).toNat + 9856 := by
    rw [e160, toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb]; omega
  have hmapF : Mapped m0.dmem (rspOf m0) 18008 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  have tA0 := (tabA_facts h hS).1
  have tB0 := (tabB_facts h hS).1
  have hin : ∀ i < 8152, InFrag m0 18008 (g' 160 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InFrag
    rw [inRange_iff (by rw [hfb]; omega), toNat_add_ofNat _ _ (by omega), h160n, hfb]
    omega
  refine ⟨fun i hi => (hA.kept.trans hkd).getRt ((h.2.2.2.2.2.2.2.2.2.2.2.2.1).byte (hin i hi)).1 ?_,
    by unfold NoWrap; rw [h160n]; omega, fun r2 b2 n2 hne hb2 => ?_, fun i hi hO => hO.2 (inFrag_out (hin i hi))⟩
  · have := hmapF (9856 + i) (by omega)
    rwa [show rspOf m0 + BitVec.ofNat 64 (9856 + i) = g' 160 + BitVec.ofNat 64 i by
      rw [e160, fragBase_add m0 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 9864 - 8 + i = 9856 + i by omega]] at this
  · rcases cL_regions hk40 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨h0, -, hr2⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
    · unfold Apart; rw [h160n, h17, hfb]; omega
    · have := cA_apart hA h0 hr2
      unfold Apart at this ⊢; rw [h160n]; rw [hfb] at this; omega
    · unfold Apart at tA0 ⊢; rw [h160n, e110]; rw [hfb] at tA0; omega
    · unfold Apart at tB0 ⊢; rw [h160n, e111]; rw [hfb] at tB0; omega
    · exact absurd rfl hne

/-- **`cL`'s new regions**: the tables at their labels, the frame past the weights, each mapped, apart from the
others and from the outer memory. -/
theorem cL_fresh (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st
      (rtRel σ0.own))
    {g' : Nat → BitVec 64} (hk40 : ∀ j < 40, g' j = g j) (e110 : g' 110 = (Kraken.Labels.label! tabA).toBitVec)
    (e111 : g' 111 = (Kraken.Labels.label! tabB).toBitVec) (e160 : g' 160 = fragBase m0 + BitVec.ofNat 64 9864)
    {d : MachineData} (hkd : Kept st.data.dmem d.dmem) : Fresh2 m0 d (OutR S σ0 b point.length m0) cL g' 6 := by
  obtain ⟨tA0, tA1, tAnw, -, tAm, tAro⟩ := tabA_facts h hS
  obtain ⟨tB0, tB1, tBnw, -, tBm, tBro⟩ := tabB_facts h hS
  intro r hr x n hx
  rcases cL_regions hk40 hx with ⟨rfl, -⟩ | ⟨-, h6, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · omega
  · omega
  · rw [e110]; exact tab_fresh h hoff hA hk40 e160 hkd (by decide) (by decide) tA0 tA1 tAnw tAm tAro
  · rw [e111]; exact tab_fresh h hoff hA hk40 e160 hkd (by decide) (by decide) tB0 tB1 tBnw tBm tBro
  · obtain ⟨h1, h2, h3, h4⟩ := r8_fresh h hS hA hk40 e110 e111 e160 hkd
    exact ⟨h1, h2, fun r2 b2 n2 hne hb2 _ => h3 r2 b2 n2 hne hb2, fun _ => h4, fun hb => absurd hb (by decide)⟩

/-- **`cA`'s frame at `cL`**: its dirty ranges below the weights are `cL`'s, the weights' the heap part, the
challenges' and the slices' copies region 8's. -/
theorem cL_cov (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st
      (rtRel σ0.own))
    {g' : Nat → BitVec 64} (e160 : g' 160 = fragBase m0 + BitVec.ofNat 64 9864) {d : MachineData}
    (hcovA : ∀ a, InLim (cA.envAt k g st.data) dirtyA a → InLim (cL.envAt k g' d) cL.dirty a) :
    ∀ a, InLim (cA.envAt k g st.data) (cA.dirty ++ []) a ∨ False → InLim (cL.envAt k g' d) cL.dirty a ∨ HW m0 g' a := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hfb := fragBase_toNat (m := m0) hR8
  have h17 : g 17 = fragBase m0 := base17 hA
  have h160n : (g' 160).toNat = (rspOf m0).toNat + 9856 := by
    rw [e160, toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb]; omega
  set E0 := cA.envAt k g st.data
  intro a ha
  rcases ha with ⟨q, hq, b', sz, hb', h1, h2⟩ | ha
  · rw [List.append_nil] at hq
    rcases cA_dirty q hq with hq | rfl | rfl | rfl
    · exact .inl (hcovA a ⟨q, hq, b', sz, hb', h1, h2⟩)
    · rw [show E0.regions[0]? = some (g 17, 18016) from rfl, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2
      rw [h17, hfb] at h1 h2
      refine .inr ?_
      have ho : (off (rspOf m0) 5248).toNat = (rspOf m0).toNat + 5248 := toNat_add_ofNat _ _ (by omega)
      unfold HW
      rw [inRange_iff (by rw [ho]; omega), ho]
      omega
    · rw [show E0.regions[0]? = some (g 17, 18016) from rfl, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2
      rw [h17, hfb] at h1 h2
      refine .inl ⟨(8, 32, 416), dirtyL_8a, g' 160, 8152,
        (by show (cL.regions _)[8]? = _; rw [Cut.regions_get]; rfl), ?_, ?_⟩ <;> dsimp only <;> rw [h160n] <;> omega
    · rw [show E0.regions[0]? = some (g 17, 18016) from rfl, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2
      rw [h17, hfb] at h1 h2
      refine .inl ⟨(8, 424, 1960), dirtyL_8b, g' 160, 8152,
        (by show (cL.regions _)[8]? = _; rw [Cut.regions_get]; rfl), ?_, ?_⟩ <;> dsimp only <;> rw [h160n] <;> omega
  · exact ha.elim


/-- **To the tables' loads** (`cA` to `cL`): no write; the tables at their labels and the frame past the weights
new, the weights' bytes the heap part. -/
theorem cA_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cL
      (PL rt σ0 sc m0 sHat point sponge) g' st' (rtRel σ0.own)) st := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hfb := fragBase_toNat (m := m0) hR8
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨tA0, -, -, tAal, -⟩ := tabA_facts h hS
  obtain ⟨tB0, -, -, tBal, -⟩ := tabB_facts h hS
  obtain ⟨hok, hcov, hwr⟩ := wA_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wA ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  set E0 := cA.envAt k g st.data with hE0
  have hk40 : ∀ j < 40, gOf σL E0 j = g j := fun j hj => gOf_var E0 (by
    intro q hq; simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega)
  have e110 : gOf σL E0 110 = (Kraken.Labels.label! tabA).toBitVec := rfl
  have e111 : gOf σL E0 111 = (Kraken.Labels.label! tabB).toBitVec := rfl
  have e160 : gOf σL E0 160 = fragBase m0 + BitVec.ofNat 64 9864 := by
    show E0.base 0 + BitVec.ofInt 64 9864 = _
    rw [Env.base_eq (show E0.regions[0]? = some (g 17, 18016) from rfl), h17]
    rfl
  have hkd : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim E0 []) := hm.sameOutside_within hA.wf hwr
  have hPA := PA.keepW h hS hoff hA.p (hm.df.trans hA.p.1.1.1.1.1) hkd hs
    (fun a ha => absurd ha fun ⟨q, hq, _⟩ => by cases hq) hk40
  have hFA : FrameApart m0 (gOf σL E0) := by
    intro q hq
    simp only [outerRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hk40 18 (by decide)]; exact cA_apart hA (r := 1) (by decide) rfl
    · rw [hk40 19 (by decide)]; exact cA_apart hA (r := 2) (by decide) rfl
    · rw [hk40 20 (by decide)]; exact cA_apart hA (r := 3) (by decide) rfl
    · rw [hk40 28 (by decide)]; exact cA_apart hA (r := 4) (by decide) rfl
    · rw [hk40 26 (by decide)]; exact cA_apart hA (r := 5) (by decide) rfl
    · exact tA0
    · exact tB0
  have hPL : PL rt σ0 sc m0 sHat point sponge (gOf σL E0) st'.data :=
    ⟨hPA, hFA, e110, e111, e110 ▸ tAal, e111 ▸ tBal, e160⟩
  refine .done _ ⟨_, hA.next (B := cL) hm hpc hok (cL_fresh h hS hoff hA hk40 e110 e111 e160 hkd)
    (alias_ok (al := []) rfl rfl rfl e110 e111 fun _ hq => by cases hq)
    (alignT_ok rfl rfl (e110 ▸ tAal) (e111 ▸ tBal))
    (cL_cov h hA e160 fun a ha => covered_all (ex := []) (fun _ _ => rfl) hcov ha) hPL⟩

/-- **To the first weight's head** (`cL` to `hO`): no write; `w = 0`, `.LCPI648_1`'s words loaded. -/
theorem cL_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cL (PL rt σ0 sc m0 sHat point sponge) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hO
      (WB rt σ0 sc m0 sHat point sponge 0) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hPA, hFA, h110, h111, ha110, ha111, h160⟩ := hA.p
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨-, -, t3, t4⟩ := tab_loads h hA rfl rfl (fun _ _ => rfl) hFA h110 h111
  obtain ⟨hok, hcov, hwr⟩ := wL_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wL ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  set E0 := cL.envAt k g st.data
  have hkj : ∀ j, j ∉ [112, 113, 114] → gOf σO E0 j = g j := fun j hj => gOf_var E0 (by
    intro q hq; simp only [σO, List.mem_cons, List.not_mem_nil, or_false] at hq hj
    rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega)
  have hkd : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim E0 []) := hm.sameOutside_within hA.wf hwr
  have e112 : gOf σO E0 112 = BitVec.ofNat 64 0 := rfl
  have hFA' : FrameApart m0 (gOf σO E0) := fun q hq => by
    have hq' : q.1 ∉ [112, 113, 114] := by
      simp only [outerRs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hkj q.1 hq']
    exact hFA q hq
  have hWB : WB rt σ0 sc m0 sHat point sponge 0 (gOf σO E0) st'.data :=
    ⟨PA.keepW h hS hoff hPA (hm.df.trans hPA.1.1.1.1.1) hkd hs (fun a ha => absurd ha fun ⟨q, hq, _⟩ => by cases hq)
        fun j hj => hkj j (by simp; omega),
      hFA',
      (hkj 110 (by decide)).trans h110, (hkj 111 (by decide)).trans h111,
      (hkj 110 (by decide)) ▸ ha110, (hkj 111 (by decide)) ▸ ha111, (hkj 160 (by decide)).trans h160, e112,
      by decide, t3, t4, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hWB0 := hWB
  obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB0
  exact .done _ ⟨_, hA.next (B := hO) hm hpc hok (fresh2_none (by decide))
    (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
    (hO_bounds h ((hkj 17 (by decide)).trans h17) ha110' ha111' e112 (by decide))
    (cov_next (by simpa using hcov)) hWB⟩

end

end ProverAsm.Whir.X64.Ring
