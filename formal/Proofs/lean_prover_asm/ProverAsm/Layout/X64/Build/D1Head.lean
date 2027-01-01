module

public import ProverAsm.Layout.X64.Build.S1
public import ProverAsm.Layout.X64.Build.D1Walks
public import Elf.X64.Sym.Cfg.Div
public import ProverX64V3Clmul.Runtime.Join

/-!
# `g_powers`' dispatch (D1): its head, from `__tls_get_addr`'s return (209) to the two paths

`cT` does not mention `TOPOLOGY`'s counts (ghosts 84, 85): `At2.update` gives them their values from `PoolReady` at the start (`pinTopo`).

- `cT_step`: `wT` sets `IN_TASK` (its `panic_fmt`, 1296, is not reachable: `IN_TASK` is `0`), to `cD`, where `.LCPI325_0` is a region.
  The statics have their words since the start (`Along.lab`).
- `cD_step`: `wD` goes to the inline path (`c377`, task `0`) or, for more than `4096` words and two threads or more, to the publication's
  start (`cP`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Host]

/-- **The facts from `cD` on**: `PT`'s, but the buffer only empty when `n = 0`; `TOPOLOGY`'s counts (84, 85) add to `T`; `.LCPI325_0`'s base
(87) is its label. -/
def PD (rt : Runtime) (S : Nat) (σs : RtState) (T k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ((PB k it m0 g d ∧ ∃ σ, Along rt S σs it m0 σ d ∧ (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)) ∧ g 23 = tb) ∧
    (g 84).toNat + (g 85).toNat = T ∧ g 87 = addrOf ".LCPI325_0"

variable {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat} {k : Nat} {tb it : BitVec 64}
    {m0 : MachineData} {d d' : MachineData}
  {g g' : Nat → BitVec 64}

/-- `PT` reads no ghost from 57 on. -/
theorem PT.congr (h : PT rt S σs k tb it m0 g d) (he : ∀ j < 57, g' j = g j) : PT rt S σs k tb it m0 g' d := by
  obtain ⟨⟨⟨hdf, h18, h19, h56, hσ, h26⟩, σ, hr, hb⟩, h23⟩ := h
  refine ⟨⟨⟨hdf, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega), he 22 (by omega)]; exact h26⟩, σ, hr, by
         rw [he 22 (by omega), he 26 (by omega)]; exact hb⟩,
    by rw [he 23 (by omega)]; exact h23⟩

/-- **`PD` across a step to a runtime `σ'`** that keeps the ghosts below `88`. -/
theorem PD.move (hP : PD rt S σs (threadsOf cold T) k tb it m0 g d) (he : ∀ j < 88, g' j = g j) (hdf : d'.df = d.df)
    {σ' : RtState}
    (hr : Along rt S σs it m0 σ' d') (hbuf : g 26 = 0 ∨ FreshK σs σ' m0 (g 22, 8 * (g 26).toNat) d') :
    PD rt S σs (threadsOf cold T) k tb it m0 g' d' := by
  obtain ⟨⟨⟨⟨hdf0, h18, h19, h56, hσ, h26⟩, -⟩, h23⟩, hT, h87⟩ := hP
  refine ⟨⟨⟨⟨hdf.trans hdf0, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega), he 22 (by omega)]; exact h26⟩, σ', hr, ?_⟩, by rw [he 23 (by omega)]; exact h23⟩,
    by rw [he 84 (by omega), he 85 (by omega)]; exact hT, by rw [he 87 (by omega)]; exact h87⟩
  rw [he 22 (by omega), he 26 (by omega)]
  exact hbuf

end

/-! ## Bytes -/

/-- A word of `n` bytes is below `256 ^ n`. -/
theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    have hm := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ hb)
    rw [Nat.pow_succ]
    omega

/-- Byte `i` of a word `v` that `x` holds. -/
theorem byte_of_word {d : DataMem} {a : BitVec 64} {n v : Nat} (hw : WordAt d a n v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [hw.byte hi, ProverAsm.Commit.X64.Keep.byteOf_digit, hx]

/-- Byte `j + i` of a zero word. -/
theorem byte_of_zero {d : DataMem} {a : BitVec 64} {n : Nat} (hw : WordAt d a n 0) {j i : Nat} (h : j + i < n) :
    d.get? (a + BitVec.ofNat 64 (j + i)) = some (Sym.byteOf 0#64 i) := by
  rw [hw.byte h, ProverAsm.Commit.X64.Keep.byteOf_digit]
  simp

/-- `.LCPI325_0`'s bytes as its two words. -/
theorem nib_lo : ∀ i (h : i < 8), nibbleReduceBytes[i]'(by unfold nibbleReduceBytes; simp; omega) =
    Sym.byteOf (BitVec.ofNat 64 0x415a776c2d361b00) i := by
  decide

theorem nib_hi : ∀ i (h : i < 8), nibbleReduceBytes[8 + i]'(by unfold nibbleReduceBytes; simp; omega) =
    Sym.byteOf (BitVec.ofNat 64 0x9982afb4f5eec3d8) i := by
  decide

/-- `cT`'s regions are S1's 18. -/
theorem cT_len (g : Nat → BitVec 64) : (cT.regions g).length = 19 := by
  simp [Cut.regions, cT, rs1, labR]


/-- `cDb`'s regions: `cT`'s and `.LCPI325_0`. -/
theorem regionsD {g g' : Nat → BitVec 64} (hg : ∀ j < 83, g' j = g j) : cDb.regions g' = cT.regions g ++ [(g' 87, 16)] := by
  show (rs1 ++ [(87, 16)]).map (fun p : Nat × Nat => (g' p.1, p.2)) = rs1.map (fun p : Nat × Nat => (g p.1, p.2)) ++ _
  rw [List.map_append]
  congr 1
  exact List.map_congr_left fun (p : Nat × Nat) hp => by rw [hg p.1 ((by decide : ∀ p ∈ rs1, p.1 < 83) p hp)]

/-- S1's regions have bytes. -/
theorem rs1_pos {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat} (h : (cT.regions g)[r]? = some (b, n)) :
    0 < n := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  rw [← (Prod.mk.inj he).2]
  exact (by decide : ∀ p ∈ rs1, 0 < p.2) p hp

/-- An edge's ghosts below `n`, its `σ` giving none of them, are the source's. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1) (env : Env) {j : Nat}
    (hj : j < n) : gOf σ env j = env.vars j := by
  have hl : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, b⟩ := q
      have ha := hσ (a, b) List.mem_cons_self
      have hne : (j == a) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, hne]
      exact ih fun q hq => hσ q (List.mem_cons_of_mem _ hq)
  simp only [gOf, sv, hl, Option.getD_none]
  rfl

/-- The dispatch's 20 regions at a cut that has them first: as a source's whose ghosts below `88` it keeps. -/
theorem regions_low {A B : Cut} {rest rest' : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest)
    (hBr : B.rs = rsD ++ rest') {g g' : Nat → BitVec 64} (he : ∀ j < 88, g' j = g j) {r : Nat} (hr : r < 20) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  have hl : r < rsD.length := by simp [rsD, rs1, labR]; omega
  rw [Cut.regions_get, Cut.regions_get, hBr, hAr, List.getElem?_append_left hl, List.getElem?_append_left hl]
  cases hq : rsD[r]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [he p.1 ((by decide : ∀ p ∈ rsD, p.1 < 88) p (List.mem_of_getElem? hq))]

/-- The dispatch's 20 regions have bytes. -/
theorem rsD_pos {A : Cut} {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) {g : Nat → BitVec 64} {r : Nat}
    (hr : r < 20) {b : BitVec 64} {n : Nat} (h : (A.regions g)[r]? = some (b, n)) : 0 < n := by
  rw [Cut.regions_get, hAr, List.getElem?_append_left (by simp [rsD, rs1, labR]; omega)] at h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  rw [← (Prod.mk.inj he).2]
  exact (by decide : ∀ p ∈ rsD, 0 < p.2) p (List.mem_of_getElem? hp)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **More words at a cut**: at `A`, words `ws` that memory holds there, at `A` with them. -/
theorem At2.withWords {fsz : Nat} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {ws : List Write}
    (hw : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with words := A.words ++ ws } P g st rel :=
  { hA with
    m := { hA.m with
      known := fun w hw' i hi => (List.mem_append.mp hw').elim (fun h => hA.m.known w h i hi) fun h => hw w h i hi } }

/-- **`boundsD`** at a cut whose region 0 is the frame and `rLcpi0` the constant. -/
theorem boundsD_atCore (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {B : Cut2} (hrs : B.rs[0]? = some (17, 2896))
    (hl : B.rs[rLcpi0]? = some (87, 16)) (hb : B.bounds = boundsD) {g' : Nat → BitVec 64} (h17 : g' 17 = g 17)
    (h87 : g' 87 = addrOf ".LCPI325_0") (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  rw [hb]
  intro q hq
  simp only [boundsD, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · refine frameAligned_ok h.frame.1 h.frame.2.1 h.2.1 ?_ q hq
    show (B.regions g')[0]? = _
    rw [Cut.regions_get, hrs, Option.map_some, h17, Fragment.base17 hA]
  · have h16 : (addrOf ".LCPI325_0").toNat % 16 = 0 := by
      have := (lcpi0_tableCore h).1.2
      rwa [show ProverAsm.Statement.tableAlign ".LCPI325_0" = 16 by decide] at this
    have hbase : (B.envAt k g' d).base rLcpi0 = addrOf ".LCPI325_0" := by
      unfold Env.base
      show (((B.regions g')[rLcpi0]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hl]
      exact h87
    show (BinOp.apply .and .W64 ((B.envAt k g' d).base rLcpi0 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [hbase, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- `boundsD_at` from `BuildPreCore` (`boundsD_atCore`). -/
theorem boundsD_at (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {B : Cut2} (hrs : B.rs[0]? = some (17, 2896))
    (hl : B.rs[rLcpi0]? = some (87, 16)) (hb : B.bounds = boundsD) {g' : Nat → BitVec 64} (h17 : g' 17 = g 17)
    (h87 : g' 87 = addrOf ".LCPI325_0") (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 :=
  boundsD_atCore (h := h.core) (hA := hA) (hrs := hrs) (hl := hl) (hb := hb) (h17 := h17) (h87 := h87) (d := d)

/-- **`aliasD`** at a cut with the dispatch's regions, from the source's: the constant (87)
and `IN_TASK` (23, 56) are ghosts the edge keeps. -/
theorem aliasD_at {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) {B : Cut2} {rest' : List (Nat × Nat)} (hBr : B.rs = rsD ++ rest')
    {g' : Nat → BitVec 64} (he : ∀ j < 88, g' j = g j) (h87 : g' 87 = addrOf ".LCPI325_0") (d : MachineData) :
    ∀ q ∈ aliasD, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  have base : ∀ r j n, rsD[r]? = some (j, n) → (B.envAt k g' d).base r = g' j := fun r j n hr => by
    unfold Env.base
    show (((B.regions g')[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hBr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1, hr]
    rfl
  have baseA : (A.envAt k g st.data).base 4 = g 56 := by
    unfold Env.base
    show (((A.regions g)[4]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hAr]
    rfl
  have e := hA.m.aliases inTaskS 4 0 hAa
  rw [baseA, h0, BitVec.add_zero] at e
  intro q hq
  simp only [aliasD, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [base rLcpi0 87 16 rfl, h0, BitVec.add_zero]
    exact h87.symm
  · rw [base 4 56 1 rfl, h0, BitVec.add_zero]
    show BinOp.apply .add .W64 (g' 23) _ = g' 56
    rw [he 23 (by decide), he 56 (by decide)]
    exact e

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs σ : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData}

omit [Host] in
/-- **A read-only region or a static keeps its bytes along the fragment.** -/
theorem Along.lab [Kraken.Labels] {it : BitVec 64} (hr : Along rt S σs it m0 σ d) {b : BitVec 64} {n : Nat} (h : LabOk σs S it m0 b n) :
    ∀ i < n, d.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) := fun i hi => by
  obtain ⟨-, hm, hap, ho⟩ := h
  have hin : InRegions [(b, n)] (b + BitVec.ofNat 64 i) := ⟨_, List.mem_cons_self, inR b hi⟩
  exact hr.fixed _ (hm i hi) (ho i hi).1 (ho i hi).2 (fun hf => hap _ ⟨_, List.mem_cons_self, hf⟩ hin)
    fun hi' => hap _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hi'⟩ hin

omit [Host] in
/-- A word of the start in such a region. -/
theorem Along.word [Kraken.Labels] {it : BitVec 64} (hr : Along rt S σs it m0 σ d) {b : BitVec 64} {n : Nat} (h : LabOk σs S it m0 b n)
    {o w v : Nat} (hw : WordAt m0.dmem (b + BitVec.ofNat 64 o) w v) (ho : o + w ≤ n) {x : BitVec 64} (hx : x.toNat = v) {i : Nat} (hi : i < w) :
    d.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i) := by
  rw [hr.lab h _ (by omega), ← add_ofNat_add]
  exact byte_of_word hw hx hi

/-- **`IN_TASK` is off the fragment's frame**: apart from it above RSP, off the stack below. -/
theorem it_notFragCore (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) :
    ¬ Fragment.InFrag m0 2888 (tb + addrOf inTaskDtpoffLabel) := fun hf => by
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨hoff, -, -, hap⟩ := h.read hIt
  have hq : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by
    unfold InRange; simp
  have hstk := h.rtPre.1
  rw [h.frame.inFrag_iff] at hf
  by_cases hlo : (rspOf m0).toNat ≤ (tb + addrOf inTaskDtpoffLabel).toNat
  · exact hap _ ⟨_, List.mem_singleton_self _, (ProverX64V3Clmul.Runtime.inRange_iff h.frame.2.1).mpr ⟨hlo, hf.2⟩⟩
      ⟨_, List.mem_singleton_self _, hq⟩
  · refine Fragment.not_scratchRet_of_offStack hstk hoff hq ?_
    have hs := Fragment.sub_toNat (x := rspOf m0) hstk.1
    have := hstk.1
    have := hstk.2.1
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hs]; omega), hs]
    omega

/-- `it_notFrag` from `BuildPreCore` (`it_notFragCore`). -/
theorem it_notFrag (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) :
    ¬ Fragment.InFrag m0 2888 (tb + addrOf inTaskDtpoffLabel) :=
  it_notFragCore (h := h.core) (hS8 := hS8)

/-- **`cT` with `TOPOLOGY`'s counts pinned**: `cT` mentions neither. -/
theorem pinTopo {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState} (hA : AtB k σs T sc a it m0 cT (PT rt S σs k tb it m0) g st)
    (perf eff : BitVec 64) : AtB k σs T sc a it m0 cT (PT rt S σs k tb it m0) (setG (setG g 84 perf) 85 eff) st := by
  have hrs : ∀ j, 84 ≤ j → j ≤ 85 → ∀ p ∈ cT.rs, p.1 ≠ j := by decide
  refine (hA.update (j := 84) (x := perf) (by decide) (hrs 84 (by decide) (by decide)) (by decide) (fun _ => Iff.rfl)
    (hA.p.congr fun j hj => setG_ne (by omega))).update (j := 85) (x := eff) (by decide) (hrs 85 (by decide) (by decide)) (by decide)
    (fun _ => Iff.rfl) (hA.p.congr fun j hj => ?_)
  rw [setG_ne (by omega), setG_ne (by omega)]

/-- **`IN_TASK` set, to `cD`.** -/
theorem cT_step (hp : Placed code k) (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cT (PT rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cD (PD rt S σs (threadsOf cold T) k tb
          (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  obtain ⟨perf, eff, ht0, ht8, ht16, hT, -⟩ := h.2.2.2.2.1.topo
  have hnp : WordAt m0.dmem (addrOf globalPanicCountLabel) 8 0 := h.2.2.2.2.1.noPanic
  have hperf : (BitVec.ofNat 64 perf).toNat = perf := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht0.2 ▸ wordOf_lt _ _ 8)]
  have heff : (BitVec.ofNat 64 eff).toNat = eff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht8.2 ▸ wordOf_lt _ _ 8)]
  have hA' := pinTopo hA (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)
  set g' := setG (setG g 84 (BitVec.ofNat 64 perf)) 85 (BitVec.ofNat 64 eff) with hg'
  have hgl : ∀ j < 83, g' j = g j := fun j hj => by
    simp only [hg', setG_ne (show j ≠ 85 by omega), setG_ne (show j ≠ 84 by omega)]
  have hrs : cT.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨⟨hB, σ, hrb, hbuf⟩, h23⟩ := hA'.p
  have hit : g' 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA' wT ⟨trivial, trivial, trivial⟩
    ⟨fun s hl => ?_, fun st1 hl => ?_, trivial⟩
  · -- `panic_fmt` (1296): `IN_TASK` set at `cT`
    obtain ⟨-, hc, -⟩ := hl
    have h1 := mem_of_allOf hc List.mem_cons_self
    have hm0 : m0.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 := by
      have := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h.2.2.2.2.2.2.2.2.1 0 (by decide)
      rwa [BitVec.add_zero] at this
    have hst : st.data.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 := by
      rw [hA'.frame _ ?_, hm0]
      rintro (hd | hf | ho | hu)
      · exact it_notFrag h hS8 (Fragment.inFrag_of_inLim (Fragment.region0 hA' hrs _) h.frame.noWrap (by decide) hd)
      · exact hf
      · have e : (cT.regions g')[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
          rw [← hit]; rfl
        have := hA'.outer 4 _ _ e (by decide) 0 (by decide)
        rw [BitVec.add_zero] at this
        exact this ho
      · exact unm_none hu (by rw [hm0]; rfl)
    have hl0 : (cT.envAt k g' st.data).load 4 0 1 = 0#64 := by
      rw [ProverX64V3Clmul.Trace.load_eq_wordOf']
      show BitVec.ofNat 64 (wordOf st.data.dmem (g' 56 + BitVec.ofNat 64 0) 1) = _
      rw [hit, BitVec.add_zero, (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [BitVec.add_zero]; exact hst).2]
    exact absurd h1 (by simp [SBool.eval, Sym.eval, hl0, CmpOp.apply])
  obtain ⟨hm, -, hpc⟩ := hl
  have hok := wT_d_ok.1
  have hw : writesWithin wT.S1 limT = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  -- the runtime past `IN_TASK`'s write
  have hrb1 : Along rt S σs (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data :=
    hrb.write (hm.kept_ro hA'.wf) (hm.sameOutside_within hA'.wf hw) fun q hq => by
      rcases inLim_append.mp hq with hq | hq
      · have hf := Fragment.inFrag_of_inLim (Fragment.region0 hA' hrs _) h.frame.noWrap (by decide) hq
        exact ⟨(hrb.inFrag h hS8 hf).1, (hrb.inFrag h hS8 hf).2.1, (hrb.inFrag h hS8 hf).2.2, .inl hf⟩
      · obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
        rw [List.mem_singleton] at hq'
        subst hq'
        rw [show (cT.envAt k g' st.data).regions[4]? = some (g' 56, 1) from rfl, hit] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hnw := hA'.wf.noWrap 4 (tb + addrOf inTaskDtpoffLabel) 1 (by rw [← hit]; rfl)
        have hin : InRange (tb + addrOf inTaskDtpoffLabel) 1 q := (inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩
        obtain ⟨-, hno, hga, -⟩ := h.read hIt
        refine ⟨fun ho => ?_, fun l hl i hi hx => hga l hl i hi (BarFix.one hx ▸ hin), ?_, .inr (.inl hin)⟩ <;>
          obtain ⟨j, hj, rfl⟩ := inRange_eq hin
        swap
        · exact hrb.kept _ (hno j hj) (h.read_mapped hIt j hj)
        exact (hrb.own _ ho).elim (hno j hj) fun hu => unm_none hu (h.read_mapped hIt j hj)
  -- the ghosts at `cDb`
  set g'' := gOf σTD (cT.envAt k g' st.data) with hg''
  have hg2 : ∀ j, j ≠ 87 → g'' j = g' j := fun j hj => by
    show (sv σTD j).eval _ = _
    rw [show sv σTD j = .var j by simp [sv, σTD, List.lookup, show (j == 87) = false from by simpa using hj]]
    rfl
  have h84 : g'' 84 = BitVec.ofNat 64 perf := (hg2 84 (by decide)).trans (by simp [hg', setG])
  have h85 : g'' 85 = BitVec.ofNat 64 eff := (hg2 85 (by decide)).trans (by simp [hg', setG])
  have h87 : g'' 87 = addrOf ".LCPI325_0" := rfl
  have hlo : ∀ j < 83, g'' j = g j := fun j hj => (hg2 j (by omega)).trans (hgl j hj)
  have hregs : cDb.regions g'' = cT.regions g ++ [(addrOf ".LCPI325_0", 16)] := by rw [regionsD hlo, h87]
  have hlen := cT_len g
  have hlok := lcpi0_ok (σ := σs) h hS8
  have hnwL : NoWrap (addrOf ".LCPI325_0") 16 := hlok.1
  have hS1 : ∀ r b n, r < 19 → (cDb.regions g'')[r]? = some (b, n) → (cT.regions g)[r]? = some (b, n) :=
    fun r b n hr hb => by rwa [hregs, List.getElem?_append_left (by rw [hlen]; exact hr)] at hb
  have hD19 : ∀ b n, (cDb.regions g'')[19]? = some (b, n) → b = addrOf ".LCPI325_0" ∧ n = 16 := fun b n hb => by
    rw [hregs, List.getElem?_append_right (by rw [hlen]), hlen] at hb
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm, hb.2.symm⟩
  have hD20 : ∀ r b n, 20 ≤ r → (cDb.regions g'')[r]? ≠ some (b, n) := fun r b n hr hb => by
    rw [hregs, List.getElem?_eq_none (by simp [hlen]; omega)] at hb
    cases hb
  -- the frame and `IN_TASK`, S1's regions not read-only
  have hfr0 : ∀ b n, (cT.regions g)[0]? = some (b, n) → b = rspOf m0 - BitVec.ofNat 64 8 ∧ n = 2896 := fun b n hb => by
    have := Fragment.region0 hA hrs st.data
    rw [show (cT.envAt k g st.data).regions = cT.regions g from rfl, hb] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1, this.2⟩
  have hfr4 : ∀ b n, (cT.regions g)[4]? = some (b, n) → b = tb + addrOf inTaskDtpoffLabel ∧ n = 1 := fun b n hb => by
    rw [show (cT.regions g)[4]? = some (g 56, 1) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm.trans ((hgl 56 (by decide)).symm.trans hit), hb.2.symm⟩
  have hfresh : Fresh2 m0 st1.data (OutA (tb + addrOf inTaskDtpoffLabel) m0) cDb g'' rLcpi0 := by
    intro r hr b n hb
    rcases (show r = 19 ∨ 20 ≤ r by have : rLcpi0 = 19 := rfl; omega) with rfl | hr2
    · obtain ⟨rfl, rfl⟩ := hD19 b n hb
      refine ⟨fun i hi => ?_, hnwL, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi hx => ?_, fun hn => absurd hn (by decide)⟩
      · rw [hrb1.lab hlok i hi]
        exact hlok.2.1 i hi
      · have hro' : r2 ∉ roD := hro.resolve_left (by decide)
        rcases (show r2 < 19 ∨ r2 = 19 ∨ 20 ≤ r2 by omega) with hr2 | rfl | hr2
        · have hb2' := hS1 r2 b2 n2 hr2 hb2
          have hnw2 := hA.wf.noWrap r2 b2 n2 hb2'
          rcases (show r2 = 0 ∨ r2 = 4 by
              simp only [roD, ro1, rLcpi0, rs1, labR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hro'
              omega) with rfl | rfl
          · obtain ⟨rfl, rfl⟩ := hfr0 b2 n2 hb2'
            exact Fragment.apart_of_disjoint (by decide) (by decide) hnwL hnw2 fun p h1 h2 =>
              hlok.2.2.1 p ⟨_, List.mem_cons_self, h2⟩ ⟨_, List.mem_singleton_self _, h1⟩
          · obtain ⟨rfl, rfl⟩ := hfr4 b2 n2 hb2'
            exact Fragment.apart_of_disjoint (by decide) (by decide) hnwL hnw2 fun p h1 h2 =>
              hlok.2.2.1 p ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h2⟩ ⟨_, List.mem_singleton_self _, h1⟩
        · exact absurd rfl hne
        · exact absurd hb2 (hD20 r2 b2 n2 hr2)
      · exact hx ⟨_, List.mem_append_right _ List.mem_cons_self, inR _ hi⟩
    · exact absurd hb (hD20 r b n hr2)
  have hal : ∀ q ∈ cDb.aliases, q.1.eval (cDb.envAt k g'' st1.data) =
      (cDb.envAt k g'' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [cDb, cD, aliasD, List.mem_cons, List.not_mem_nil, or_false] at hq
    have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
    rcases hq with rfl | rfl
    · show _ = g'' 87 + BitVec.ofInt 64 0
      rw [h0, BitVec.add_zero]
      rfl
    · have e : (Sym.bin .add .W64 (.var 23) (.label inTaskDtpoffLabel)).eval (cT.envAt k g' st.data) =
          (cT.envAt k g' st.data).base 4 + BitVec.ofInt 64 0 := hA'.m.aliases _ 4 0 rfl
      show BinOp.apply .add .W64 (g'' 23) _ = g'' 56 + _
      rw [hg2 23 (by decide), hg2 56 (by decide)]
      exact e
  have hbd : ∀ q ∈ cDb.bounds, (q.1.eval (cDb.envAt k g'' st1.data)).toNat < q.2 :=
    boundsD_at h hA (B := cDb) rfl rfl rfl (hlo 17 (by decide)) h87 _
  have hP : PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g'' st1.data := by
    refine ⟨⟨⟨⟨hm.df.trans hB.1, ?_, ?_, ?_, fun j h1 h2 => ?_, ?_⟩, σ, hrb1, ?_⟩, ?_⟩, ?_, h87⟩
    · rw [hg2 18 (by decide)]; exact hB.2.1
    · rw [hg2 19 (by decide)]; exact hB.2.2.1
    · rw [hg2 56 (by decide)]; exact hit
    · rw [hg2 j (by omega)]; exact hB.2.2.2.2.1 j h1 h2
    · rw [hg2 26 (by decide), hg2 22 (by decide)]; exact hB.2.2.2.2.2
    · rw [hg2 22 (by decide), hg2 26 (by decide)]
      rcases hbuf with h0 | hf
      · exact .inl h0.1
      · exact .inr (freshK_step hf hf.1 fun i hi => hm.kept_ro hA'.wf _ (hf.2.2.1 i hi))
    · rw [hg2 23 (by decide)]; exact h23
    · rw [h84, h85, hperf, heff, hT]
  have hB1 := At2.next (B := cDb) (σ := σTD) (p := rLcpi0) (lim := limT) (H' := fun _ _ => False)
    (P' := PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) hA' hm hpc hok hfresh hal hbd
    (fun x hx => .inl (hx.elim (fun hx => covered_all (fun _ _ => rfl) wT_d_ok.2 hx) False.elim)) hP
  -- the statics' words, kept since the start
  have hbase : ∀ r < 19, (cDb.envAt k g'' st1.data).base r = (cT.envAt k g st.data).base r := fun r hr => by
    unfold Env.base
    show (((cDb.regions g'')[r]?).map (·.1)).getD 0 = (((cT.regions g)[r]?).map (·.1)).getD 0
    rw [hregs, List.getElem?_append_left (by rw [hlen]; exact hr)]
  have hb9 : (cDb.envAt k g'' st1.data).base 9 = addrOf topologyLabel :=
    (hbase 9 (by decide)).trans (hA.m.labels topologyLabel 9 rfl)
  have hb11 : (cDb.envAt k g'' st1.data).base 11 = addrOf globalPanicCountLabel :=
    (hbase 11 (by decide)).trans (hA.m.labels globalPanicCountLabel 11 rfl)
  have hb19 : (cDb.envAt k g'' st1.data).base rLcpi0 = addrOf ".LCPI325_0" := rfl
  have hl9 : LabOk σs S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf topologyLabel) 20 := lab_ok h hS8 (q := (topologyLabel, 80, 20)) (by decide)
  have hl11 : LabOk σs S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf globalPanicCountLabel) 8 :=
    lab_ok h hS8 (q := (globalPanicCountLabel, 82, 8)) (by decide)
  have hL := (lcpi0_table h).1.1
  have hD := At2.withWords hB1 (ws := wStatics) fun w hw i hi => by
    simp only [wStatics, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [hb9]
      exact hrb1.word hl9 (o := 0) (by rw [BitVec.add_zero]; exact ht0) (by decide) (by show (g'' 84).toNat = _; rw [h84, hperf]) hi
    · rw [hb9]
      exact hrb1.word hl9 (o := 8) ht8 (by decide) (by show (g'' 85).toNat = _; rw [h85, heff]) hi
    · rw [hb9]
      exact hrb1.word hl9 (o := 16) ht16 (by decide) (x := 0#64) rfl hi
    · rw [hb11]
      exact hrb1.word hl11 (o := 0) (v := 0) (by rw [BitVec.add_zero]; exact hnp) (by decide) (x := 0#64) rfl hi
    · rw [hb19, hrb1.lab hlok _ (by omega), Nat.zero_add]
      exact (hL i (by unfold nibbleReduceBytes; simp; omega)).trans (congrArg some (nib_lo i hi))
    · rw [hb19, hrb1.lab hlok _ (by omega)]
      exact (hL (8 + i) (by unfold nibbleReduceBytes; simp; omega)).trans (congrArg some (nib_hi i hi))
  have e : ({ cDb with words := cDb.words ++ wStatics } : Cut2) = cD := by
    simp only [cDb, cD, List.append_assoc]
  exact .done _ ⟨_, e ▸ hD⟩

/-- **To the two paths**: the inline path at task `0`, for at most `4096` words or fewer than two threads; else the publication. -/
theorem cD_step (hp : Placed code k) (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cD (PD rt S σs (threadsOf cold T) k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c377
        (fun g d => PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 93 = 0) g st2) ∨
      2 ≤ threadsOf cold T ∧ ∃ g, 4096 < (g 26).toNat ∧ AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP
          (PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  have hrs : cD.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨⟨⟨hB, σ, hr, hbuf⟩, -⟩, hT, h87⟩ := id hA.p
  have wr : ∀ {σ : List (Nat × Sym)} {B : Cut2} {S' : SState} {lim : List (Nat × Nat × Nat)},
      edgeOk2 σ cD B rD S' lim = true → writesWithin S' lim = true := fun hok => by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have go : ∀ {S' : SState} {st1 : MachineState} {g'}, Match (cD.envAt k g st.data) S' st1.data → writesWithin S' dirtyF = true →
      (∀ j < 88, g' j = g j) → PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g' st1.data :=
          fun hm hw hg =>
    hA.p.move hg hm.df (hr.walk h hS8 hA hrs hm (by decide) hw)
      (hbuf.imp id fun hf => freshK_step hf hf.1 fun i hi => hm.kept_ro hA.wf _ (hf.2.2.1 i hi))
  -- the inline path, to `c377`
  have inl : ∀ st1 : MachineState, Match (cD.envAt k g st.data) wD.S0 st1.data → st1.pc = Host.addrOf (k + c377.i) →
      ∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c377
        (fun g d => PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 93 = 0) g st1 :=
            fun st1 hm hpc => by
    obtain ⟨hok, hcov⟩ := wD_i_ok
    have hg : ∀ j < 88, gOf σDI (cD.envAt k g st.data) j = g j := fun j hj => gOf_low (n := 93) (by decide) _ (by omega)
    have h87' := (hg 87 (by decide)).trans h87
    exact ⟨_, At2.next (B := c377) (σ := σDI) (p := rD) (lim := dirtyF) (H' := fun _ _ => False)
      (P' := fun g d => PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 93 = 0) hA hm hpc
          hok (fresh2_none (by decide))
      (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c377) (rest' := []) rfl hg h87' _ q hq)
      (boundsD_at h hA (B := c377) rfl rfl rfl (hg 17 (by decide)) h87' _)
      (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim)) ⟨go hm (wr hok) hg, rfl⟩⟩
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wD ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl => .done _ (.inl (inl st1 hl.1 hl.2.2)), fun st1 hl => .done _ (.inl (inl st1 hl.1 hl.2.2)), fun st1 hl => ?_, trivial⟩
  -- the publication's start
  obtain ⟨hm, ⟨hc, hn, -⟩, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := wD_p_ok
  have hg : ∀ j < 88, gOf [] (cD.envAt k g st.data) j = g j := fun _ _ => rfl
  refine .done _ (.inr ⟨?_, _, ?_, At2.next (B := cP) (σ := []) (p := rD) (lim := dirtyF) (H' := fun _ _ => False)
    (P' := PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok
    (fresh2_none (by decide))
    (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := cP) (rest' := []) rfl hg h87 _ q hq)
    (boundsD_at h hA (B := cP) rfl rfl rfl rfl h87 _)
    (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim)) (go hm (wr hok) hg)⟩)
  rotate_left
  · have hn' : (SBool.cmp .ult .W64 (.var 26) (.lit 4097)).eval (cD.envAt k g st.data) = false := hn
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hn'
    have : ¬ (g 26).toNat < 4097 := by simpa [BitVec.ult] using hn'
    show 4096 < (g 26).toNat
    omega
  have h2 : ¬ (g 85 + g 84).toNat < 2 := by
    have hc' : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 2)).eval (cD.envAt k g st.data) = false := hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hc'
    simpa [BitVec.ult] using hc'
  rw [BitVec.toNat_add, Nat.add_comm, hT] at h2
  exact Nat.le_of_not_lt fun hlt => h2 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt)

end

end

end ProverAsm.Layout.X64.Build
