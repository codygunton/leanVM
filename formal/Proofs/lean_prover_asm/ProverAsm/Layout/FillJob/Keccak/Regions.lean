module

public import ProverAsm.Layout.FillJob.Keccak.Facts
public import ProverAsm.Layout.FillJob.Keccak.Walks
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `KECCAK`'s fill's trampoline: the cuts' regions

The cuts' ghosts (`BaseG`, `TaskG`) and what every region of a cut is: the pushes and the frame on
the claim's stack, the environment's words, the height's and the rows' count's words and the
windows' array's entry among the job's bytes, `memcpy`'s GOT slot, `clmul`'s mask among the
read-only data. None is outer memory (`Ctx.Out`), each was data memory at the entry.

`Done x t d`: the claim's rows of tasks `[start, t)` of every window of the height hold the
effect's bytes (`wordsByte` of `fillVal`). `ColDone x t c d`: task `t`'s rows of the windows
`c' < c` of the height hold them.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one byteOf_eq)

@[expose] public section

/-- No heap part: every byte the trampoline writes outside its frame is outer memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The entry's label regions. -/
def entryLabs : List (Label × Nat) := [(gotLabel "memcpy", 8), (cpiL, 8)]

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (x : Ctx) : Nat → BitVec 64 := entryG x.m0 48 entryLabs

/-- The frame's ghost. -/
def FrameG (x : Ctx) (g : Nat → BitVec 64) : Prop := g 20 = x.fr - 8#64

/-- The ghosts from the head on: the frame, the environment's five words. -/
def BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  FrameG x g ∧ g 21 = x.y.hp ∧ g 22 = x.y.pad ∧ g 23 = x.y.np ∧ g 24 = x.y.clo ∧ g 25 = x.y.wo

/-- The task (`26`) and its frame words (`27` to `31`). -/
def TaskG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  x.cl.start ≤ (g 26).toNat ∧ (g 26).toNat < x.cl.stop ∧
    g 27 = BitVec.ofNat 64 (32 * (g 26).toNat) ∧ g 28 = 0#64 - BitVec.ofNat 64 (32 * (g 26).toNat) ∧
    g 29 = BitVec.ofNat 64 (256 * (g 26).toNat) ∧ g 30 = BitVec.ofNat 64 (256 * (g 26).toNat + 63) ∧
    g 31 = 0#64 - BitVec.ofNat 64 (256 * (g 26).toNat)

/-- The window `c`'s address and length. -/
def win (x : Ctx) (c : Nat) : BitVec 64 × Nat := x.a.windows.getD c (0, 0)

/-- The task's rows: `min 32 (height - 32 t)`. -/
def rowsOf (x : Ctx) (t : Nat) : Nat := min runRows (x.a.height - runRows * t)

section
variable [Kraken.Labels]

/-- **The claim's rows of tasks `[start, t)` hold the effect's bytes.** -/
def Done (x : Ctx) (t : Nat) (d : DataMem) : Prop :=
  ∀ k p, InWordsOf (fillAddrs .keccak x.a) (x.cl.start * runRows) (min (t * runRows) x.a.height) k p →
    d.get? p = some (wordsByte (fillAddrs .keccak x.a) (fillVal .keccak x.a) k p)

/-- **Task `t`'s rows of the windows of the height before `c` hold the effect's bytes.** -/
def ColDone (x : Ctx) (t c : Nat) (d : DataMem) : Prop :=
  ∀ c' < c, ∀ hc : c' < x.a.windows.length, x.a.windows[c'].2 ≠ 0 → ∀ p,
    InWordsOf (fillAddrs .keccak x.a) (t * runRows) (min ((t + 1) * runRows) x.a.height)
      (colIdx .keccak x.a c') p →
    d.get? p = some (wordsByte (fillAddrs .keccak x.a) (fillVal .keccak x.a) (colIdx .keccak x.a c') p)

end

/-! ## The regions -/

theorem regions_rsC {c : Cut2} (hc : c.rs = rsC) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 51496) ∨ (r = 5 ∧ b = g 21 ∧ n = 8) ∨
      (r = 6 ∧ b = g 23 ∧ n = 8) ∨ (r = 7 ∧ b = g 44 ∧ n = 16) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rsC, rsH, rs10] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rsC, rsH, rs10] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rsC, rsH, rs10] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rsC, rsH, rs10] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
  | 5, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | 6, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))))
  | 7, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩))))))
  | r + 8, h => simp [rsC, rsH, rs10] at h

theorem regions_rsH {c : Cut2} (hc : c.rs = rsH) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 51496) ∨ (r = 5 ∧ b = g 21 ∧ n = 8) ∨
      (r = 6 ∧ b = g 23 ∧ n = 8) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rsH, rs10] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rsH, rs10] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rsH, rs10] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rsH, rs10] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
  | 5, h => simp [rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | 6, h => simp [rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | r + 7, h => simp [rsH, rs10] at h

theorem regions_rs10 {c : Cut2} (hc : c.rs = rs10) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 51496) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rs10] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rs10] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rs10] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rs10] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rs10] at h; exact .inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)))
  | r + 5, h => simp [rs10] at h

/-! ## The job's bytes the regions hold -/

section
variable [Kraken.Labels] {x : Ctx}

/-- `clmul`'s mask's table. -/
def maskTable : Label × List UInt8 := (cpiL, List.replicate 8 0x88)

omit [Kraken.Labels] in
theorem maskTable_mem : maskTable ∈ tableFillTables ++ unwrittenCellTables ++
    ProverAsm.Statement.Keccak.keccakFTables :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (by decide))))))

/-- The mask's 8 bytes are among what the claims read. -/
theorem mask_reads {i : Nat} (hi : i < 8) :
    FillReads .keccak x.y x.a ((Kraken.label! cpiL).toBitVec + BitVec.ofNat 64 i) :=
  .inl ⟨((Kraken.label! cpiL).toBitVec, 8), List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨maskTable, maskTable_mem, rfl⟩)), inRange_off _ hi⟩

/-- A region of the environment's among what the claims read. -/
theorem env_reads {r : BitVec 64 × Nat} (hr : r ∈ fillEnvRegions .keccak x.y) {i : Nat} (hi : i < r.2) :
    FillReads .keccak x.y x.a (r.1 + BitVec.ofNat 64 i) :=
  .inl ⟨r, List.mem_append_left _ hr, inRange_off _ hi⟩

omit [Kraken.Labels] in
theorem data_mem : (x.y.data, 40) ∈ fillEnvRegions .keccak x.y := by simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem hp_mem : (x.y.hp, 8) ∈ fillEnvRegions .keccak x.y := by simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem np_mem : (x.y.np, 8) ∈ fillEnvRegions .keccak x.y := by simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem pad_mem : (x.y.pad, 8 * runRows * TableKind.keccak.nCommittedColumns) ∈ fillEnvRegions .keccak x.y := by
  simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem wo_mem : (x.y.wo, 16 * TableKind.keccak.nCommittedColumns) ∈ fillEnvRegions .keccak x.y := by
  simp [fillEnvRegions]

/-- **A byte of the environment's regions or the read-only data**: off the outer memory and the claim's stack, data
memory
at the entry. -/
theorem Ok.envByte (hx : Ok x) {p : BitVec 64} (hp : InRegions (fillEnvRegions .keccak x.y ++ fillRodata) p) :
    ¬ x.Out p ∧ ¬ scratchRet x.m0 x.S p ∧ ¬ Unm x.m0 p := hx.readsOut (.inl hp)

theorem envRegions_of {r : BitVec 64 × Nat} (hr : r ∈ fillEnvRegions .keccak x.y) {i : Nat} (hi : i < r.2) :
    InRegions (fillEnvRegions .keccak x.y ++ fillRodata) (r.1 + BitVec.ofNat 64 i) :=
  ⟨r, List.mem_append_left _ hr, inRange_off _ hi⟩

theorem mask_of {i : Nat} (hi : i < 8) :
    InRegions (fillEnvRegions .keccak x.y ++ fillRodata) ((Kraken.label! cpiL).toBitVec + BitVec.ofNat 64 i) :=
  ⟨((Kraken.label! cpiL).toBitVec, 8), List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨maskTable, maskTable_mem, rfl⟩)), inRange_off _ hi⟩

/-- **`memcpy`'s GOT slot** is off the outer memory and the claim's stack, and data memory at the
entry. -/
theorem Ok.gotByte (hx : Ok x) {i : Nat} (hi : i < 8) :
    ¬ x.Out (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧ ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
      (x.m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i)).isSome := by
  have hl : "memcpy" ∈ runtimeSyms := by decide
  have hself := ProverAsm.Witness.X64.Tramp.inRange_one.mpr (rfl : gotAddr "memcpy" + BitVec.ofNat 64 i = _)
  have hstk : ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) := fun h ↦ hx.got.2 _ h _ hl i hi hself
  refine ⟨fun ho ↦ ho.elim (fun h ↦ hstk (hx.outLow h)) fun h ↦ ?_, hstk, (hx.got.1 _ hl).1.1 i hi⟩
  exact hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (fillW_windows h) _ hl i hi hself

/-! ## What a walk from a cut accesses -/

/-- The frame's and the pushes' bytes are the claim's stack: a step may read and write them. -/
theorem Ok.stkAcc {p : BitVec 64} (h : scratchRet x.m0 x.S p) : x.Rd p ∧ x.Wr p := ⟨.inr (.inr h), .inr h⟩

/-- A byte of the environment's regions or the read-only data: a step may read it. -/
theorem Ok.envAcc {p : BitVec 64} (h : InRegions (fillEnvRegions .keccak x.y ++ fillRodata) p) : x.Rd p :=
  .inl (.inl (.inl h))

/-- `memcpy`'s GOT slot: a step may read it. -/
theorem Ok.gotAcc {i : Nat} (hi : i < 8) : x.Rd (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
  .inl (.inr (.inr ⟨"memcpy", List.mem_cons_self, inRange_off _ hi⟩))

end

section
variable [Host] {k : Nat} {x : Ctx} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The ghosts of a cut's fixed regions**: the pushes, the environment's words, `memcpy`'s slot, `clmul`'s mask. -/
theorem Ok.ghosts (hx : Ok x) (hA : At2 k x.m0 48 x.Out NoH c P g st) (hrs : c.rs.take 4 = rs10.take 4)
    (hl : c.labels = labs) : g 17 = x.rsp0 - 48#64 ∧ g 5 = x.y.data ∧ g 18 = gotAddr "memcpy" ∧
      g 19 = (Kraken.label! cpiL).toBitVec := by
  have hb : ∀ r v n, r < 4 → rs10[r]? = some (v, n) → (c.envAt k g st.data).base r = g v := fun r v n hr h ↦ by
    have e : c.rs[r]? = some (v, n) := by
      rw [← List.getElem?_take_of_lt hr, hrs, List.getElem?_take_of_lt hr]; exact h
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, e]; rfl
  refine ⟨?_, (hA.fixed.regs .rdi).trans hx.rdi, ?_, ?_⟩
  · have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  · rw [← hb 2 18 8 (by decide) rfl]; exact hA.m.labels (gotLabel "memcpy") 2
        (by show c.labels.lookup _ = _; rw [hl]; rfl)
  · rw [← hb 3 19 8 (by decide) rfl]; exact hA.m.labels cpiL 3 (by show c.labels.lookup _ = _; rw [hl]; rfl)

/-- **A walk from a cut of the pushes, the environment's words, the two label regions and the frame** accesses only
what a step of the claim may. -/
theorem Ok.in10 (hx : Ok x) (hA : At2 k x.m0 48 x.Out NoH c P g st) (hrs : c.rs = rs10) (hro : c.ro = [1, 2, 3])
    (hl : c.labels = labs) (h20 : FrameG x g) : c.In x.Rd x.Wr g := by
  intro r b n hb i hi
  obtain ⟨g17, g5, g18, g19⟩ := hx.ghosts hA (by rw [hrs]) hl
  rcases regions_rs10 hrs hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · rw [g17]; exact (Ok.stkAcc (hx.pushByte hi).2.1).imp_right fun h _ ↦ h
  · rw [g5]; exact ⟨Ok.envAcc (envRegions_of data_mem hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [g18]; exact ⟨Ok.gotAcc hi, fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [g19]; exact ⟨Ok.envAcc (mask_of hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [show g 20 = x.fr - 8#64 from h20]; exact (Ok.stkAcc (hx.frameByte hi).2.1).imp_right fun h _ ↦ h

/-- **A walk from a cut from the task loop's head on** accesses only what a step of the claim may. -/
theorem Ok.inH (hx : Ok x) (hA : At2 k x.m0 48 x.Out NoH c P g st) (hrs : c.rs = rsH) (hro : c.ro = [1, 2, 3, 5, 6])
    (hl : c.labels = labs) (h20 : FrameG x g) (h21 : g 21 = x.y.hp) (h23 : g 23 = x.y.np) : c.In x.Rd x.Wr g := by
  intro r b n hb i hi
  obtain ⟨g17, g5, g18, g19⟩ := hx.ghosts hA (by rw [hrs]; rfl) hl
  rcases regions_rsH hrs hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [g17]; exact (Ok.stkAcc (hx.pushByte hi).2.1).imp_right fun h _ ↦ h
  · rw [g5]; exact ⟨Ok.envAcc (envRegions_of data_mem hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [g18]; exact ⟨Ok.gotAcc hi, fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [g19]; exact ⟨Ok.envAcc (mask_of hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [show g 20 = x.fr - 8#64 from h20]; exact (Ok.stkAcc (hx.frameByte hi).2.1).imp_right fun h _ ↦ h
  · rw [h21]; exact ⟨Ok.envAcc (envRegions_of hp_mem hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [h23]; exact ⟨Ok.envAcc (envRegions_of np_mem hi), fun h ↦ absurd (by rw [hro]; decide) h⟩

/-- **A walk from a cut of the column loop**, column `c' < 137`, accesses only what a step of the claim may. -/
theorem Ok.inC (hx : Ok x) (hA : At2 k x.m0 48 x.Out NoH c P g st) (hrs : c.rs = rsC)
    (hro : c.ro = [1, 2, 3, 5, 6, 7]) (hl : c.labels = labs) (h20 : FrameG x g) (h21 : g 21 = x.y.hp)
    (h23 : g 23 = x.y.np) {c' : Nat} (hc : c' < 137) (h44 : g 44 = x.y.wo + BitVec.ofNat 64 (16 * c')) :
    c.In x.Rd x.Wr g := by
  intro r b n hb i hi
  obtain ⟨g17, g5, g18, g19⟩ := hx.ghosts hA (by rw [hrs]; rfl) hl
  rcases regions_rsC hrs hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [g17]; exact (Ok.stkAcc (hx.pushByte hi).2.1).imp_right fun h _ ↦ h
  · rw [g5]; exact ⟨Ok.envAcc (envRegions_of data_mem hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [g18]; exact ⟨Ok.gotAcc hi, fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [g19]; exact ⟨Ok.envAcc (mask_of hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [show g 20 = x.fr - 8#64 from h20]; exact (Ok.stkAcc (hx.frameByte hi).2.1).imp_right fun h _ ↦ h
  · rw [h21]; exact ⟨Ok.envAcc (envRegions_of hp_mem hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [h23]; exact ⟨Ok.envAcc (envRegions_of np_mem hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  · rw [h44, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨Ok.envAcc (envRegions_of wo_mem ?_), fun h ↦ absurd (by rw [hro]; decide) h⟩
    rw [show TableKind.keccak.nCommittedColumns = 137 by decide]
    show 16 * c' + i < 16 * 137
    omega

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
