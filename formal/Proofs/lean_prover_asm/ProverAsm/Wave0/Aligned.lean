import ProverAsm.Wave0.Host
import ProverAsm.Wave0.Sections

/-!
# P.02 and P.03: the two alignments that the executor needs

`ExecutePlaceValueAligned` follows from acceptance. `ExecuteTableAligned` does not: the checker asks alignment `1` of
that static (`dlogTable_align_one`), so its producer evaluates the accepted layout (`dataAligned`). A page-aligned load
bias keeps both.
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 Wave0.Host

variable {elfBytes : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem executePlaceValueAligned_zero (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
    ExecutePlaceValueAligned 0 := by
  letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
  unfold ExecutePlaceValueAligned
  rw [Nat.zero_add]
  exact placeValue_aligned hok hX

theorem executePlaceValueAligned_bias [Kraken.Labels] {bias : Nat} (hb : bias % 32 = 0)
    (h : ExecutePlaceValueAligned 0) : ExecutePlaceValueAligned bias := by
  unfold ExecutePlaceValueAligned at h ⊢
  omega

theorem dlogTable_static : ∃ t ∈ proverData, t.1 = ExecuteTableLabel ∧ (t.2.map RelroItem.size).sum = 664 :=
  ⟨_, List.mem_flatten.mpr ⟨proverData0, List.mem_of_getElem? (i := 0) rfl, List.mem_of_getElem? (i := 9) rfl⟩, rfl,
    by decide +kernel⟩

/-- The layout's address of the static `l` is a multiple of `n`: to be evaluated on the accepted layout. -/
def dataAligned (lay : X64ElfLayout) (l : Label) (n : Nat) : Bool :=
  (proverData.zip lay.dataAddrs).all (fun t => t.1.1 != l || (t.2 < 2 ^ 64 && t.2 % n == 0))

theorem executeTableAligned_zero (hX : lay.structuralOkExt proverX64ElfSpec X = true)
    (hv : dataAligned lay ExecuteTableLabel 8 = true) :
    letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
    ExecuteTableAligned 0 := by
  letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨t, ht, e, hs⟩ := dlogTable_static
  have h8 := static_aligned hX (n := 8) (e ▸ List.mem_map_of_mem ht) hv
  obtain ⟨v, hsec⟩ := relSec_of_mem (layout_lengths hX).2 (by rw [spec_dataSecs]; exact ht)
  obtain ⟨-, hw⟩ := region_of_sec hX (dataSecs_sub hsec)
  rw [e, hs] at hw
  unfold NoWrap at hw
  unfold addrOf at h8
  unfold ExecuteTableAligned addrOf
  dsimp only
  omega

theorem executeTableAligned_bias [Kraken.Labels] {bias : Nat} (hb : bias % 8 = 0)
    (hw : bias + (addrOf ExecuteTableLabel).toNat + 664 ≤ 2 ^ 64) (h : ExecuteTableAligned 0) :
    ExecuteTableAligned bias := by
  unfold ExecuteTableAligned at h ⊢
  dsimp only at h ⊢
  omega

end Wave0.LoadBind
