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

end

end ProverAsm.Layout.X64.Build
