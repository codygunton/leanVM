module

public import ProverAsm.Layout.X64.Build.D4First
public import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# The small fill's cell

From the loop's head (`cL4`, cell `i`) to the cell (`cC4`): with no page, `Cell::UNWRITTEN` (`unwrittenCellLabel`, 32
zero bytes of `buildTables`, a read-only table none of outer memory: `unw_notOut`); with the first page, its cell
`bzhi(i, 16) = i` (`pageCell_eval`), 32 bytes of the page. Either holds the model's cell `cellIn (page 0) i` (`PC4`).

`word_load`: a word of `n` bytes loaded, as `WordAt` holds it.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Model.Witness.Columns (Bufs Win Cell cellIn)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **A word of `n` bytes loaded**, as `WordAt` holds it. -/
theorem word_load [Kraken.Labels] {env : Env} {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) : env.load r off n = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The cell's address in the first page**: cell `i` of the page at ghost 232, `i` (ghost 233) below `2^16`. -/
theorem pageCell_eval [Kraken.Labels] {env : Env} {i : Nat} (hi : i < 2 ^ 16)
    (h233 : env.vars 233 = BitVec.ofNat 64 i) : pageCell.eval env = env.vars 232 + BitVec.ofNat 64 (32 * i) := by
  simp only [pageCell, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount, shiftMask, h233]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h16 : (low .W8 (BitVec.ofNat 64 16)).toNat = 16 := by decide
  have h5 : (low .W8 (BitVec.ofNat 64 5)).toNat &&& 63 = 5 := by decide
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat] at h16 h5 ⊢
  rw [h16, h5]
  simp only [Width.bits]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  simp only [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 16 by omega)]

/-- `Cell::UNWRITTEN` among `build`'s tables. -/
theorem unw_mem : (unwrittenCellLabel, List.replicate 32 (0 : UInt8)) ∈ buildTables ++ blockLanesTables ++ runRodata ++
    ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables := by
  simp [buildTables, unwrittenCellTables]

section
variable [Host] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}

/-- `Cell::UNWRITTEN`'s 32 bytes, one of `BuildPre`'s read-only regions. -/
theorem unw_rod : (addrOf unwrittenCellLabel, 32) ∈ buildRod :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
    ((Kraken.label! t.1).toBitVec, t.2.length)) unw_mem)

/-- **`Cell::UNWRITTEN` at the start**: 32 zero bytes at its label, a `LabOk` region. -/
theorem unw_ok (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) :
    ProverAsm.Statement.TableAt m0 S (unwrittenCellLabel, List.replicate 32 0) ∧
      LabOk σs S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf unwrittenCellLabel) 32 := by
  have ht : ProverAsm.Statement.TableAt m0 S (unwrittenCellLabel, List.replicate 32 0) :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ unw_mem)
  exact ⟨ht, lab_rod h hS (List.mem_append_right _ unw_rod) ht.2.1⟩

/-- **A byte of a read-only region of `BuildPre`'s** (`buildRod`) is none of outer memory past S4. -/
theorem rod_notOutF (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ buildRod) (hmap : Mapped m0.dmem r.1 r.2) {i : Nat} (hi : i < r.2) :
    ¬ OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a (r.1 + BitVec.ofNat 64 i) := by
  have hr' : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
    List.mem_append_right _ hr
  obtain ⟨-, -, -, hby⟩ := lab_rod h hS hr' hmap
  have hro := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r
    (rod_ro (List.mem_append_right _ hr))).2 i hi
  have hrod : r ∈ readsB tb a m0 := List.mem_append_right _ hr'
  rintro (⟨hd, -⟩ | ⟨x, hx, hin⟩ | hT)
  · rcases hd with hs | ho | hn | hp | hf
    · exact (hby i hi).2 (scratchRet_of_scratch hs)
    · exact (hby i hi).1 ho
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · exact hro.2 hp
    · rcases hf with ⟨j, hj, hin⟩ | ho | hn
      · have hreg : InRegions (sc.regions T) (r.1 + BitVec.ofNat 64 i) := by
          rcases hin with hin | hin
          · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hin⟩
          · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
              List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩
        exact h.scratchPre _ hreg ⟨r, hrod, inR _ hi⟩
      · exact (hby i hi).1 ho
      · have := hmap i hi
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
  · exact taken_rod h (tkB_sub hx) hr' hin (inR _ hi)
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_singleton_self _, hT⟩
      ⟨r, List.mem_cons_of_mem _ hrod, inR _ hi⟩

end

/-! ## The cell in memory -/

/-- **A cell kept** where memory agrees on its 32 bytes. -/
theorem cellAt_keep {d d' : DataMem} {b : BitVec 64} {c : Cell} (h : CellAt d b c)
    (hag : ∀ i < 32, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) : CellAt d' b c := by
  have hlen : c.word.toBytes.length = 24 := by
    simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes, length_wordBytes8]
  refine ⟨bytesAt_agree h.1 fun i hi => hag i (by omega), wordAt_agree h.2 fun i hi => ?_⟩
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hag _ (by omega)

/-- **`Cell::UNWRITTEN` from 32 zero bytes.** -/
theorem cellAt_unwritten {d : DataMem} {b : BitVec 64} (h : BytesAt d b (List.replicate 32 0)) :
    CellAt d b Cell.unwritten := by
  have h0 : Cell.unwritten.word.toBytes = List.replicate 24 0 := by decide
  refine ⟨?_, ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_⟩
  · rw [h0]
    intro i hi
    have := h i (by simp only [List.length_replicate] at hi ⊢; omega)
    simp only [List.getElem_replicate] at this ⊢
    exact this
  · have := h (24 + i) (by simp only [List.length_replicate]; omega)
    simp only [List.getElem_replicate] at this
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add, this]
    simp [Cell.unwritten]

/-- The model's cell `i`, read through page `0`. -/
abbrev cell4 (a : BuildArgs) (i : Nat) : Cell := cellIn (a.run.mem.page 0) i

/-- **With no page**, every cell is `Cell::UNWRITTEN`. -/
theorem cell4_none {a : BuildArgs} (hs : a.mem.pages.size = 0) (i : Nat) : cell4 a i = Cell.unwritten := by
  have : a.run.mem.page 0 = none := by
    show a.mem.pages[0]? = none
    exact Array.getElem?_eq_none (by omega)
  simp only [cell4, this, cellIn]

/-- **With a page**, cell `i < 2^16` is the first page's cell `i`. -/
theorem cell4_page {a : BuildArgs} (hs : 0 < a.mem.pages.size) {i : Nat} (hi : i < 2 ^ 16) :
    cell4 a i = a.mem.pages[0].getD i Cell.unwritten := by
  have : a.run.mem.page 0 = some a.mem.pages[0] := by
    show a.mem.pages[0]? = _
    exact Array.getElem?_eq_getElem hs
  simp only [cell4, this, cellIn, ProverAsm.Model.Witness.Columns.pageLog]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A table of `buildRod`** holds no byte of S3's regions that are not read-only (the frame, `IN_TASK`, the `Pool`
and S2's blocks), at a cut with S3's regions first. -/
theorem rod_off3X (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {ex : List (Nat × Nat)} (hAr : A.rs = rs3 ++ ex)
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) (h83 : g 83 = pool) {σ : RtState} {d : MachineData}
    (hb3 : Blocks3 σs T sc m0 g σ d) {t : BitVec 64 × Nat} (ht : t ∈ buildRod) (hmap : Mapped m0.dmem t.1 t.2)
    {r : Nat} (hr : r < rN) (hro : r ∉ c3.ro) {bb : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (bb, n)) {i : Nat} (hi : i < n) :
    ¬ InRange t.1 t.2 (bb + BitVec.ofNat 64 i) := by
  intro hq
  obtain ⟨-, -, hap, hby⟩ := lab_rod h hS8 (List.mem_append_right _ ht) hmap
  obtain ⟨j, hj, hqj⟩ := inRange_eq hq
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr,
    List.getElem?_append_left hr] at hrb'
  have fresh : ∀ {y : BitVec 64 × Nat}, FreshB σs T sc [] σ m0 y d → bb = y.1 → n = y.2 → False := by
    rintro y hy rfl rfl
    rcases hy.1.2.2.2.2 i hi with ho | hu | ⟨x, hx, hin⟩
    · rw [hqj] at ho
      exact (hby j hj).1 ho
    · rw [hqj] at hu
      unfold Unm at hu
      have := hmap j hj
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · rw [List.append_nil] at hx
      exact h.scratchPre _ ⟨x, line_reg hx, hin⟩ ⟨t, List.mem_append_right _ (List.mem_append_right _ ht), hq⟩
  have hcases : r = 0 ∨ r = 4 ∨ r = 19 ∨ r = 21 ∨ r = 22 ∨ r = 24 := by
    revert hro
    have : r < 25 := hr
    interval_cases r <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := Fragment.region0 hA (size := 2888) (by rw [hAr]; rfl) st.data
    rw [hrb, Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    exact hap _ ⟨_, List.mem_cons_self, by
      rw [show Fragment.fragBase m0 = rspOf m0 - BitVec.ofNat 64 8 from rfl]; exact inR _ hi⟩
      ⟨_, List.mem_singleton_self _, hq⟩
  · rw [show rs3[4]? = some (56, 1) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [hg56] at hq
    exact hap _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inR _ hi⟩ ⟨_, List.mem_singleton_self _, hq⟩
  · rw [rs3_19, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h83] at hqj
    have hp : PoolMem pool wp T m0.dmem (t.1 + BitVec.ofNat 64 j) := hqj ▸ .inl (inR _ hi)
    exact ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
      (rod_ro (List.mem_append_right _ ht))).2 j hj).2 hp
  · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact fresh hb3.1 hrb'.1.symm hrb'.2.symm
  · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact fresh hb3.2.1 hrb'.1.symm hrb'.2.symm
  · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact fresh hb3.2.2.1 hrb'.1.symm hrb'.2.symm

end

section
variable [Host]

/-- **The facts at the cell `cC4`**: `PL4`'s, and the model's cell `i` (ghost 233) at ghost 234. -/
def PC4 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PL4 R₂ σs T sc pool wp k tb m0 M a g d ∧ CellAt d.dmem (g 234) (cell4 a (g 233).toNat)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}

omit [Host] in
theorem pageZ_true [Kraken.Labels] {env : Env} (h : pageZ.eval env = true) : env.vars 232 = 0 := by
  simpa [pageZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64] using h

omit [Host] in
theorem pageZ_false [Kraken.Labels] {env : Env} (h : pageZ.eval env = false) : env.vars 232 ≠ 0 := by
  simpa [pageZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64] using h

/-- **From the loop's head to the cell** (`cL4` to `cC4`): the cell `Cell::UNWRITTEN` with no page, else the first
page's cell `i`; either is the model's cell `i`. -/
theorem cL4_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4 (PL4 R₂ σs T sc pool wp k tb m0 M a) g
      st) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g', At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cC4 (PC4 R₂ σs T sc pool wp k tb m0 M a)
        g' st2 ∧ g' 233 = g 233) st := by
  obtain ⟨⟨hP, hK4, h5, hlt⟩, hi, hpg⟩ := hA.p
  have hAr : cL4.rs = rs3 ++ [] := (List.append_nil _).symm
  have hAo : cL4.ro = c3.ro ++ [] := (List.append_nil _).symm
  have hAa : cL4.aliases = c3.aliases ++ [] := (List.append_nil _).symm
  have hnil : ∀ r ∈ ([] : List Nat), rs3.length ≤ r := fun _ h => absurd h List.not_mem_nil
  have hA0 : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4
      (P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (memBuf4 M a (g 233).toNat)) g st := { hA with p := hP }
  have hA' : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4
      (fun g' d => P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (memBuf4 M a (g 233).toNat) g' d ∧
        Keep4 a M m0 g' d) g st := { hA with p := ⟨hP, hK4⟩ }
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -, -, h87⟩ := hP.1
  have h165 : g 165 = addrOf ".LCPI325_1" := hP.2
  have hg3 : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧
      g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧ g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hi16 : (g 233).toNat < 2 ^ 16 := by omega
  refine walkD4 hp hA wkLD4_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafD4_path hl (by decide) with ⟨h0, -⟩ | ⟨j, hj, hjs⟩ | ⟨j, B, q, hj, hBj, hq, hcs, hg, -⟩
  · exact absurd h0 (by decide)
  · exact (no_stop (by decide) hl hj hjs hc).elim
  rw [hj] at hpc
  have hwin : Win5 a M (gOf (σE cL4 B lf.S) (cL4.envAt k g st.data)) :=
    Win5.congr (fun c hc => wins_of_way hq hg _ c hc) h5
  have hjs : j ∉ stopSites := by
    rcases cutD4_dom hBj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hok := leafD4_edge hl hj hBj hjs
  have hw : writesWithin lf.S lim4 = true := writes_lim4 hok.1 (by decide) (by decide)
  have hK1 := args_walk h hS8 hAr rfl hAo hnil hA0 hm hw hK4.2.2
  have hkept : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  rcases cutD4_dom hBj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try exact absurd hq List.not_mem_nil
  -- to `cC4`
  have hlow : ∀ j < 231, gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) j = g j := fun j hj =>
    gOf_low (σE_ge231 (exB := [(234, 32)]) rfl (by decide) (by decide) lf.S) _ hj
  have hb : ∀ {b : BitVec 64}, gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 234 = b →
      (cC4.regions (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)))[rN]? = some (b, 32) := fun h234 => by
    rw [Cut.regions_get, show cC4.rs[rN]? = some (234, 32) from rfl, Option.map_some, h234]
  -- the cell apart from S3's regions that are not read-only
  have happ : ∀ {b : BitVec 64}, (∀ r2 < rN, r2 ∉ c3.ro → ∀ b2 n2,
      (cL4.envAt k g st.data).regions[r2]? = some (b2, n2) → ∀ i < n2, ¬ InRange b 32 (b2 + BitVec.ofNat 64 i)) →
      NoWrap b 32 → ∀ r2 b2 n2, r2 ≠ rN →
      (cC4.regions (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)))[r2]? = some (b2, n2) → r2 ∉ cC4.ro →
      Apart b 32 b2 n2 := fun hoff hnw r2 b2 n2 hne hb2 hro => by
    have hr : r2 < rN := by
      rcases Nat.lt_or_ge r2 (rN + 1) with h1 | h1
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by rw [show cC4.rs.length = rN + 1 from rfl]; exact h1)] at hb2
        cases hb2
    have hro' : r2 ∉ c3.ro := fun h => hro (List.mem_append_left _ h)
    obtain ⟨hb2', hpos⟩ := region_low (A := cL4) (B := cC4) hAr rfl (fun j hj => hlow j (by omega)) hr hb2
    have hb2e : (cL4.envAt k g st.data).regions[r2]? = some (b2, n2) := hb2'
    refine apart_of_bytes (by decide) hpos hnw (hA.wf.noWrap r2 _ _ hb2e) fun q h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := inRange_eq h2
    exact hoff r2 hr hro' b2 n2 hb2e i hi h1
  have hedge : ∀ {hfr : Fresh2 m0 st1.data (Out4 S σs pool wp T sc tb m0 a) cC4
      (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)) (pGen cC4)}
      (_ : gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 233 = g 233),
      (P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (memBuf4 M a (g 233).toNat)
        (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)) st1.data →
        Keep4 a M m0 (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)) st1.data →
        PC4 R₂ σs T sc pool wp k tb m0 M a (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)) st1.data) →
      Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False)
        cC4 (PC4 R₂ σs T sc pool wp k tb m0 M a) g' st2 ∧ g' 233 = g 233) st1 := fun h233 hP' =>
    .done _ ⟨_, edgeSmall4 h hS8 hRO (B := cC4) (exA := []) (exB := [(234, 32)]) (alA := []) (alB := [])
      (rexA := []) hAr hAa rfl hAo hnil rfl (List.append_nil _).symm rfl (by decide) rfl hA' hm hpc hok.1 hw
      (by assumption) (fun _ h => absurd h List.not_mem_nil) hP', h233⟩
  rcases hq with _ | ⟨_, _ | ⟨_, hq⟩⟩
  · -- no page: `Cell::UNWRITTEN`
    have h232 : gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 232 = g 232 :=
      gOf_of_sv (hg (232, .var 232) (by simp)) _
    have h233 : gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 233 = g 233 :=
      gOf_of_sv (hg (233, .var 233) (by simp)) _
    have hz : g 232 = 0 := pageZ_true (cond_of hc (hcs (pageZ, true) (by simp)))
    have hs0 : a.mem.pages.size = 0 := by
      rcases hpg with ⟨hs, -⟩ | ⟨hs, he⟩
      · exact hs
      · obtain ⟨⟨⟨-, -, -, -, hpgs⟩, -⟩, -⟩ := h.args
        refine absurd ?_ (hpgs 0 hs).2.2.1
        rw [← he, hz]
        rfl
    have h234 : gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 234 = addrOf unwrittenCellLabel := by
      rw [gOf_of_sv (hg (234, .label unwrittenLabel) (by simp))]
      rfl
    obtain ⟨hunw, hnw, hmap, -, -⟩ := unw_ok h hS8
    have hoff : ∀ r2 < rN, r2 ∉ c3.ro → ∀ b2 n2, (cL4.envAt k g st.data).regions[r2]? = some (b2, n2) →
        ∀ i < n2, ¬ InRange (addrOf unwrittenCellLabel) 32 (b2 + BitVec.ofNat 64 i) :=
      fun r2 hr hro b2 n2 hb2 i hi => rod_off3X h hS8 hA hAr hg3.2.2 h83 hb3 unw_rod hmap hr hro hb2 hi
    have hfr : Fresh2 m0 st1.data (Out4 S σs pool wp T sc tb m0 a) cC4
        (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)) (pGen cC4) :=
      fresh_ro1 (p := rN) rfl (by decide) (by decide) (hb h234) (fun i hi => hkept _ (hmap i hi)) hnw
        (happ hoff hnw) (fun i hi => rod_notOutF h hS8 unw_rod hmap hi)
    refine hedge (hfr := hfr) h233 fun hP' hK' => ?_
    obtain ⟨⟨⟨-, σ', ⟨hR', -, -⟩, -⟩, -⟩, -⟩ := hP'.1
    simp only [PC4, PL4]
    rw [h233, h232, h234]
    refine ⟨⟨⟨hP', hK', hwin, hlt⟩, hi, hpg⟩, ?_⟩
    rw [cell4_none hs0]
    refine cellAt_unwritten fun i hi => ?_
    simp only [List.length_replicate] at hi
    rw [hRO.rod hR' ⟨_, unw_rod, inR _ hi⟩ (hmap i hi)]
    exact hunw.1.1 i (by simpa using hi)
  · -- the first page's cell `i`
    have h232 : gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 232 = g 232 :=
      gOf_of_sv (hg (232, .var 232) (by simp)) _
    have h233 : gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 233 = g 233 :=
      gOf_of_sv (hg (233, .var 233) (by simp)) _
    have hz : g 232 ≠ 0 := pageZ_false (cond_of hc (hcs (pageZ, false) (by simp)))
    obtain ⟨hs0, he⟩ : 0 < a.mem.pages.size ∧ g 232 = a.pages 0 := by
      rcases hpg with ⟨-, h0⟩ | h1
      · exact absurd h0 hz
      · exact h1
    have h234 : gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data) 234 =
        a.pages 0 + BitVec.ofNat 64 (32 * (g 233).toNat) := by
      rw [gOf_of_sv (hg (234, pageCell) (by simp)),
        pageCell_eval hi16 (by show g 233 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])]
      show g 232 + _ = _
      rw [he]
    obtain ⟨⟨⟨-, -, -, -, hpgs⟩, -⟩, -⟩ := h.args
    obtain ⟨-, -, -, hnwP, hcells⟩ := hpgs 0 hs0
    have hmb : (a.pages 0, 32 * 2 ^ 16) ∈ memBlocks a :=
      List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hs0, rfl⟩)
    have hin : ∀ j < 32, InRange (a.pages 0) (32 * 2 ^ 16)
        (a.pages 0 + BitVec.ofNat 64 (32 * (g 233).toNat) + BitVec.ofNat 64 j) := fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inR _ (by omega)
    have harg : ∀ j < 32, ArgBytes a m0 (a.pages 0 + BitVec.ofNat 64 (32 * (g 233).toNat) + BitVec.ofNat 64 j) :=
      fun j hj => .inr ⟨_, hmb, hin j hj⟩
    have hnw : NoWrap (a.pages 0 + BitVec.ofNat 64 (32 * (g 233).toNat)) 32 := by
      unfold NoWrap at hnwP ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have hoff : ∀ r2 < rN, r2 ∉ c3.ro → ∀ b2 n2, (cL4.envAt k g st.data).regions[r2]? = some (b2, n2) →
        ∀ i < n2, ¬ InRange (a.pages 0 + BitVec.ofNat 64 (32 * (g 233).toNat)) 32 (b2 + BitVec.ofNat 64 i) :=
      fun r2 hr _ b2 n2 hb2 i hi h1 => by
        obtain ⟨j, hj, hje⟩ := inRange_eq h1
        exact taken_off3X h hS8 hA hAr rfl hg3 h83 h87 h165 hb3 (memBlocks_taken hmb) hr hb2 hi
          (hje ▸ hin j hj)
    have hfr : Fresh2 m0 st1.data (Out4 S σs pool wp T sc tb m0 a) cC4
        (gOf (σE cL4 cC4 lf.S) (cL4.envAt k g st.data)) (pGen cC4) :=
      fresh_ro1 (p := rN) rfl (by decide) (by decide) (hb h234)
        (fun j hj => by rw [hK1 _ (harg j hj)]; exact argBytes_some h (harg j hj)) hnw (happ hoff hnw)
        (fun j hj => argBytes_notOutF h (harg j hj))
    refine hedge (hfr := hfr) h233 fun hP' hK' => ?_
    simp only [PC4, PL4]
    rw [h233, h232, h234]
    refine ⟨⟨⟨hP', hK', hwin, hlt⟩, hi, hpg⟩, ?_⟩
    rw [cell4_page hs0 hi16]
    exact cellAt_keep (hcells _ hi16) fun j hj => hK'.2.2 _ (harg j hj)
  · exact absurd hq List.not_mem_nil

end

end

end ProverAsm.Layout.X64.Build
