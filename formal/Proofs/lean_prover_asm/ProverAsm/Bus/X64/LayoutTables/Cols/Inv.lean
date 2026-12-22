module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Kit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit

/-!
# `cols`' `try_map`: the searches' invariants

The function writes only its frame until the return, so memory is the entry's outside the frame's `F` bytes (`Com`).
The ghosts of the names (`nameP`, `nameL`) are the names', those of the columns found (`40 + s'`) the model's
`col_index`. Search `s` at column `i` (ghost 50) has passed the columns before `i`, none the name (`Srch`). At the
head the column's record is region 2 (`PH`); in the byte loop the first `j` bytes of the column and the name agree
(`PB`); at the test the common prefix is the name's length and the column's exactly when they are equal (`PT`).

What the precondition gives (`pre_rec`, `pre_col`, `pre_name`): each record, column and name is bytes the search
reads (`Rd`), and their words and bytes.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- Search's column. -/
def colOf (cs : List String) (g : Nat → BitVec 64) : String := cs.getD (g 50).toNat ""

/-- What every cut has: the direction flag, memory as at the entry outside the frame, the names' ghosts, the columns
found before search `s`. -/
def Com (F : Nat) (cs ns : List String) (pn : List (BitVec 64)) (m0 : MachineData) (s : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = m0.df ∧ SameOutside m0.dmem d.dmem (InRange (rspOf m0 - BitVec.ofNat 64 F) F) ∧
    (∀ s' < ns.length, g (nameP s') = pn.getD s' 0 ∧
      g (nameL s') = BitVec.ofNat 64 (ns.getD s' "").utf8ByteSize) ∧
    ∀ s' < s, g (40 + s') = BitVec.ofNat 64 (colIndex cs (ns.getD s' ""))

/-- Search `s` at column `i` (ghost 50): none of the columns before is the name. -/
def Srch (cs ns : List String) (s : Nat) (g : Nat → BitVec 64) : Prop :=
  s < ns.length ∧ (g 50).toNat < cs.length ∧ ∀ i' < (g 50).toNat, cs.getD i' "" ≠ ns.getD s ""

/-- The head: the column's record is region 2. -/
def PH (F : Nat) (cs ns : List String) (pn : List (BitVec 64)) (m0 : MachineData) (s : Nat) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  Com F cs ns pn m0 s g d ∧ Srch cs ns s g ∧ g 51 = g 3 + BitVec.ofNat 64 (16 * (g 50).toNat)

/-- The byte loop at byte `j` (ghost 55): the column's bytes and length, the shorter length; the first `j` bytes
agree; regions 2 and 3 the bytes `j`. -/
def PB (F : Nat) (cs ns : List String) (pc pn : List (BitVec 64)) (m0 : MachineData) (s : Nat) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  Com F cs ns pn m0 s g d ∧ Srch cs ns s g ∧ g 52 = pc.getD (g 50).toNat 0 ∧
    g 53 = BitVec.ofNat 64 (colOf cs g).utf8ByteSize ∧
    g 54 = BitVec.ofNat 64 (min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize) ∧
    (g 55).toNat < min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize ∧
    (∀ j < (g 55).toNat, (colOf cs g).toUTF8.toList[j]? = (ns.getD s "").toUTF8.toList[j]?) ∧
    g 56 = g 52 + g 55 ∧ g 57 = g (nameP s) + g 55

/-- The test: the common prefix (ghost 58) is the name's length and the column's exactly when they are equal. -/
def PT (F : Nat) (cs ns : List String) (pn : List (BitVec 64)) (m0 : MachineData) (s : Nat) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  Com F cs ns pn m0 s g d ∧ Srch cs ns s g ∧ g 53 = BitVec.ofNat 64 (colOf cs g).utf8ByteSize ∧
    ((g 58 = g (nameL s) ∧ g 53 = g 58) ↔ colOf cs g = ns.getD s "")

/-! ## Ghosts an edge keeps -/

section
variable [Kraken.Labels]

theorem gOf_eq {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    gOf σ env j = env.vars j := by
  unfold gOf sv
  rw [show σ.lookup j = none from ?_]
  · rfl
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    rw [List.lookup_cons]
    rw [show (j == q.1) = false from beq_eq_false_iff_ne.mpr (h q List.mem_cons_self).symm]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

end

/-- `Com` across a leaf that writes only the frame, its ghosts below 50 kept. -/
theorem Com.leaf {F : Nat} {cs ns : List String} {pn : List (BitVec 64)} {m0 : MachineData} {s : Nat}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : Com F cs ns pn m0 s g d) (hn9 : ns.length ≤ 9) (hs : s ≤ 9)
    (hdf : d'.df = d.df) (hso : SameOutside d.dmem d'.dmem (InRange (rspOf m0 - BitVec.ofNat 64 F) F))
    (hg : ∀ j < 50, g' j = g j) : Com F cs ns pn m0 s g' d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hdf.trans h1, (h2.trans hso).mono fun a h => h.elim id id, fun s' hs' => ?_, fun s' hs' => ?_⟩
  · rw [hg _ (by unfold nameP; omega), hg _ (by unfold nameL; omega)]; exact h3 s' hs'
  · rw [hg _ (by omega)]; exact h4 s' hs'

/-! ## What the precondition gives -/

section
variable {S : Nat} {cs ns : List String} {pc pn : List (BitVec 64)} {m0 : MachineData}

theorem mapped_of_usize {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : Mapped d a 8 :=
  fun i hi => by rw [bytes_of_usizeAt h i hi]; rfl

theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length :=
  fun i hi => by rw [h i hi]; rfl

/-- The `i`th string of a table: its pointer's and length's words, its bytes, its region one the table reads. -/
theorem strs_at {d : DataMem} {a : BitVec 64} {xs : List String} {ps : List (BitVec 64)} (h : StrsAt d a xs ps)
    {i : Nat} (hi : i < xs.length) :
    UsizeAt d (a + BitVec.ofNat 64 (16 * i)) (ps.getD i 0).toNat ∧
      UsizeAt d (a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) (xs.getD i "").utf8ByteSize ∧
      BytesAt d (ps.getD i 0) (xs.getD i "").toUTF8.toList ∧
      ((ps.getD i 0), (xs.getD i "").utf8ByteSize) ∈ strsRegions a xs ps := by
  obtain ⟨hl, hall⟩ := h
  have hi' : i < ps.length := hl ▸ hi
  obtain ⟨h1, h2, h3⟩ := hall i hi hi'
  rw [getD_lt hi, getD_lt hi']
  refine ⟨h1, by rw [addr_add]; exact h2, h3, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(ps[i], xs[i]), ?_, rfl⟩)⟩
  have hz : i < (ps.zip xs).length := by rw [List.length_zip]; omega
  have := List.getElem_mem hz
  rwa [List.getElem_zip] at this

/-- A table of strings is data memory. -/
theorem strs_mapped {d : DataMem} {a : BitVec 64} {xs : List String} {ps : List (BitVec 64)} (h : StrsAt d a xs ps) :
    Mapped d a (16 * xs.length) := fun j hj => by
  obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q < xs.length ∧ r < 16 ∧ j = 16 * q + r :=
    ⟨j / 16, j % 16, by omega, by omega, by omega⟩
  obtain ⟨w1, w2, -⟩ := strs_at h hq
  rw [← addr_add]
  by_cases hr8 : r < 8
  · exact mapped_of_usize w1 r hr8
  · have := mapped_of_usize w2 (r - 8) (by omega)
    rwa [addr_add, addr_add, show 16 * q + (8 + (r - 8)) = 16 * q + r by omega, ← addr_add] at this

/-- The precondition's parts. -/
theorem pre_parts (h : ColsPre S cs ns pc pn m0) :
    StackOk m0 S ∧ StrsAt m0.dmem (reg m0 .rsi) ns pn ∧ StrsAt m0.dmem (reg m0 .rdx) cs pc ∧
      (reg m0 .rcx).toNat = cs.length ∧ (∀ x ∈ ns, x ∈ cs) ∧ Mapped m0.dmem (reg m0 .rdi) (8 * ns.length) ∧
      OffStack m0 S (reg m0 .rdi) (8 * ns.length) ∧
      ∀ q ∈ strsRegions (reg m0 .rsi) ns pn ++ strsRegions (reg m0 .rdx) cs pc,
        Apart q.1 q.2 (reg m0 .rdi) (8 * ns.length) ∧ OffStack m0 S q.1 q.2 := h

/-- A region the search reads, by the precondition. -/
theorem pre_rd (h : ColsPre S cs ns pc pn m0) {a : BitVec 64} {l : Nat}
    (hq : (a, l) ∈ strsRegions (reg m0 .rsi) ns pn ++ strsRegions (reg m0 .rdx) cs pc) (hm : Mapped m0.dmem a l) :
    Rd m0 S (reg m0 .rdi) (8 * ns.length) a l := by
  obtain ⟨h1, h2⟩ := (pre_parts h).2.2.2.2.2.2.2 _ hq
  exact ⟨hm, h2.1, h2.2, h1⟩

/-- **Column `i`'s record.** -/
theorem pre_rec (h : ColsPre S cs ns pc pn m0) {i : Nat} (hi : i < cs.length) :
    Rd m0 S (reg m0 .rdi) (8 * ns.length) (reg m0 .rdx + BitVec.ofNat 64 (16 * i)) 16 ∧
      UsizeAt m0.dmem (reg m0 .rdx + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0) (pc.getD i 0).toNat ∧
      UsizeAt m0.dmem (reg m0 .rdx + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) (cs.getD i "").utf8ByteSize := by
  obtain ⟨-, -, hs, -⟩ := pre_parts h
  obtain ⟨u1, u2, -⟩ := strs_at hs hi
  have hall : Rd m0 S (reg m0 .rdi) (8 * ns.length) (reg m0 .rdx) (16 * cs.length) := by
    obtain ⟨h1, h2⟩ := (pre_parts h).2.2.2.2.2.2.2 (reg m0 .rdx, 16 * cs.length)
      (List.mem_append_right _ List.mem_cons_self)
    exact ⟨strs_mapped hs, h2.1, h2.2, h1⟩
  refine ⟨hall.sub (by decide) (by omega), ?_, u2⟩
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact u1

/-- **Column `i`'s bytes.** -/
theorem pre_col (h : ColsPre S cs ns pc pn m0) {i : Nat} (hi : i < cs.length) :
    Rd m0 S (reg m0 .rdi) (8 * ns.length) (pc.getD i 0) (cs.getD i "").utf8ByteSize ∧
      BytesAt m0.dmem (pc.getD i 0) (cs.getD i "").toUTF8.toList := by
  obtain ⟨-, -, hs, -⟩ := pre_parts h
  obtain ⟨-, -, hb, hq⟩ := strs_at hs hi
  exact ⟨pre_rd h (List.mem_append_right _ hq) (str_len _ ▸ mapped_of_bytes hb), hb⟩

/-- **Name `s`'s bytes.** -/
theorem pre_name (h : ColsPre S cs ns pc pn m0) {s : Nat} (hs : s < ns.length) :
    Rd m0 S (reg m0 .rdi) (8 * ns.length) (pn.getD s 0) (ns.getD s "").utf8ByteSize ∧
      BytesAt m0.dmem (pn.getD s 0) (ns.getD s "").toUTF8.toList := by
  obtain ⟨-, hn, -⟩ := pre_parts h
  obtain ⟨-, -, hb, hq⟩ := strs_at hn hs
  exact ⟨pre_rd h (List.mem_append_left _ hq) (str_len _ ▸ mapped_of_bytes hb), hb⟩

/-- The `j`th byte of a string, at the entry. -/
theorem byte_at {d : DataMem} {a : BitVec 64} {x : String} (h : BytesAt d a x.toUTF8.toList) {j : Nat}
    (hj : j < x.utf8ByteSize) : ∃ v, x.toUTF8.toList[j]? = some v ∧ d.get? (a + BitVec.ofNat 64 j) = some v :=
  have hj' : j < x.toUTF8.toList.length := by rw [str_len]; exact hj
  ⟨_, List.getElem?_eq_getElem hj', h j hj'⟩

/-! ## Reading at a cut -/

/-- **The frame is on the stack**: bytes apart from the stack are apart from the frame. -/
theorem apart_frame' {a : BitVec 64} {l F : Nat} (hst : Apart a l (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (hF : F ≤ S) (hS : S ≤ (rspOf m0).toNat) : Apart a l (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := by
  unfold Apart at hst ⊢
  rw [rsp_sub hS] at hst
  rw [rsp_sub (by omega)]
  omega

/-- **Bytes the search reads are the entry's** at a cut. -/
theorem rd_same {F : Nat} {d : MachineData} {r a : BitVec 64} {N l : Nat}
    (hso : SameOutside m0.dmem d.dmem (InRange (rspOf m0 - BitVec.ofNat 64 F) F)) (hrd : Rd m0 S r N a l)
    (hF : F ≤ S) (hS : S ≤ (rspOf m0).toNat) {i : Nat} (hi : i < l) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, hst, -⟩ := hrd
  have hfr := apart_frame' hst hF hS
  unfold NoWrap at hnw
  unfold Apart at hfr
  refine hso _ fun hin => ?_
  rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), toNat_add_ofNat _ _ (by omega), rsp_sub (by omega)] at hin
  rw [rsp_sub (by omega)] at hfr
  omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
