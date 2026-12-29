module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Facts
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Arith

/-!
# The memory image's closure: the ghosts' meanings and the steps' kit

The ghosts' meanings at the cuts (`ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cuts`): `BaseG` the
environment's addresses, `BlockG` block `t`'s frame words, `LineG` line `L`'s, `BufG` the line
buffer's words of the cells so far.

The kit every step uses:

- `edge`: a leaf at a cut, by its literal check (`Walks`), with the frame `covered`;
- `fresh_read`: the regions new at an edge that lie in what the closure reads;
- `aliasesB_ok`: the aliases from the line's head on (`aliasesB`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Model.Witness.Columns (Memory Cell cellIn cellValues pageLog)
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

section
variable [Kraken.Labels]

/-- The environment's addresses: `memcpy`'s slot, `Cell::UNWRITTEN`, the page log, the pair, the
columns' addresses, the memory. -/
structure BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop where
  g18 : g 18 = gotAddr "memcpy"
  g19 : g 19 = addrOf unwrittenCellLabel
  g21 : g 21 = x.y.pl
  g22 : g 22 = x.y.q
  g23 : g 23 = x.y.cp
  g24 : g 24 = x.y.x

/-- **Block `t`**'s frame words: the block, the frame word `8` (`buf 0 - 8192 t`), the words `64` to
`96`. -/
structure BlockG (x : Ctx) (t : Nat) (g : Nat → BitVec 64) : Prop extends BaseG x g where
  lo : x.cl.start ≤ t
  hi : t < x.cl.stop
  g28 : g 28 = BitVec.ofNat 64 t
  g30 : g 30 = x.buf 0 - BitVec.ofNat 64 (8192 * t)
  g31 : g 31 = BitVec.ofNat 64 (1024 * t + 7)
  g32 : g 32 = BitVec.ofNat 64 (8192 * t + 64)
  g33 : g 33 = BitVec.ofNat 64 (8192 * t + 63)
  g34 : g 34 = BitVec.ofNat 64 (8192 * t)
  g35 : g 35 = -BitVec.ofNat 64 (8192 * t)

/-- **Line `L` of block `t`**: `gpow`'s `Vec`, the block's page, the line's words `16` to `32`, its
RBX and RBP. -/
structure LineG (x : Ctx) (t L : Nat) (g : Nat → BitVec 64) : Prop extends BlockG x t g where
  hL : L < 128
  g25 : g 25 = x.y.gp
  g29 : g 29 = x.pageW t
  g36 : g 36 = BitVec.ofNat 64 (lineOff t L)
  g37 : g 37 = BitVec.ofNat 64 (lineOff t L + 63)
  g38 : g 38 = BitVec.ofNat 64 (lineOff t L + 64)
  g39 : g 39 = BitVec.ofNat 64 (cellNo t L 7)
  g40 : g 40 = -BitVec.ofNat 64 (64 * L)

/-- **The line buffer's words** of cells below `j`: column `c`'s word of cell `i` the image's. -/
def BufG (x : Ctx) (t L j : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ c < 4, ∀ i < j, g (50 + 8 * c + i) = memVal x.mem x.gpow c (cellNo t L i)

end

/-! ## The ghosts an edge keeps -/

/-- A ghost the substitution does not give is kept. -/
theorem gOf_keep [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

/-- A ghost the substitution gives is its value. -/
theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {v : Sym}
    (h : σ.lookup j = some v) : gOf σ env j = v.eval env := by
  simp [gOf, sv, h]

/-! ## Regions -/

section
variable [Kraken.Labels] {x : Ctx}

/-- **Bytes off the claim's stack are apart from the frame's region.** -/
theorem Ok.apart_fr (hx : Ok x) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hn : 0 < n)
    (h : ∀ i < n, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i)) : Apart a n x.fr 488 := by
  have hl := hx.lo_toNat
  have hf := hx.fr_toNat
  have := hx.rsp
  have := hx.big
  unfold NoWrap at hnw
  have := apart_of_out (Y := x.rsp0 - BitVec.ofNat 64 x.S) (M := x.S + 8) (F := x.fr) (L := 488)
    (by rw [hl]; omega) hnw hn (by decide) (by rw [hl, hf]; omega) (by rw [hl, hf]; omega) h
  unfold Apart
  omega

/-- **A region in what the closure reads**: data memory, not wrapping, apart from the frame, off the
outer memory. -/
theorem Ok.readRegion (hx : Ok x) {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow)
    {o n : Nat} (hn : o + n ≤ N) (h0 : 0 < n) :
    NoWrap (a + BitVec.ofNat 64 o) n ∧ Apart (a + BitVec.ofNat 64 o) n x.fr 488 ∧
      ∀ i < n, ¬ x.Out (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hnw := hx.readNoWrap ha
  unfold NoWrap at hnw
  have hnw' : NoWrap (a + BitVec.ofNat 64 o) n := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine ⟨hnw', hx.apart_fr hnw' h0 fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [addr_add]; exact (hx.read ha (by omega)).2.1
  · rw [addr_add]; exact (hx.read ha (by omega)).2.2.2

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The regions new at an edge, read-only and in what the closure reads**: `B`'s regions from
`p` on are read-only, not born, data memory at the entry in a region the closure reads; `B`'s only
writable region is the frame. -/
theorem fresh_read (hx : Ok x) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {p : Nat}
    (hk : Kept x.m0.dmem d.dmem) (h0 : (B.regions g')[0]? = some (x.fr, 488))
    (hro : ∀ r, p ≤ r → r < B.rs.length → r ∈ B.ro ∧ r ∉ B.born)
    (hw : ∀ r, r < B.rs.length → r ∉ B.ro → r = 0)
    (hread : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → ∃ a N o,
      (a, N) ∈ memoryImageReads x.y x.mem x.gpow ∧ b = a + BitVec.ofNat 64 o ∧ o + n ≤ N ∧ 0 < n ∧
        Mapped x.m0.dmem b n) :
    Fresh2 x.m0 d x.Out B g' p := by
  intro r hr b n hb
  have hrl : r < B.rs.length := regions_lt (B := B.toCut) hb
  obtain ⟨a, N, o, ha, rfl, hn, hn0, hm⟩ := hread r hr b n hb
  obtain ⟨hnw, hap, hout⟩ := hx.readRegion ha hn hn0
  refine ⟨fun i hi ↦ hk _ (hm i hi), hnw, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun _ ↦ hout,
    fun h ↦ absurd h (hro r hr hrl).2⟩
  have hr2 : r2 = 0 := hw r2 (regions_lt (B := B.toCut) hb2)
    (hro2.resolve_left fun h ↦ h (hro r hr hrl).1)
  subst hr2
  rw [h0] at hb2
  cases hb2
  exact hap

/-- **A leaf at a cut by the literal check**: `At2.nextF` with the frame `covered`. -/
theorem edge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k x.m0 480 x.Out NoH A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B p S lim = true ∧ (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 x.m0 st'.data x.Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 480 x.Out NoH B P' (gOf σ (A.envAt k g st.data)) st' :=
  hA.nextF hm hpc hok.1 hfr hal hbd (covered_cov (fun _ _ ↦ rfl) hok.2 fun _ h ↦ h) hP

end


/-! ## Bounds, the columns at a leaf, the aliases -/


section
variable [Kraken.Labels] {x : Ctx}

/-- The columns' words: `8·cells` bytes from a column's address do not wrap. -/
theorem Ok.cells_le (hx : Ok x) : 8 * x.cells ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, hlen, -, -, -, -, -, hco⟩ := hx.inv
  have h0 : x.y.cols.getD 0 0 ∈ x.y.cols := getD_mem (by omega)
  have := (hco.1 _ h0).2
  unfold NoWrap at this
  omega

/-- Column `k < 4`'s address is one of the columns. -/
theorem Ok.col_mem (hx : Ok x) {k : Nat} (hk : k < 4) : x.col k ∈ x.y.cols := by
  obtain ⟨-, -, -, -, -, -, -, hlen, -⟩ := hx.inv
  exact getD_mem (by omega)

/-- Byte `o < 8·cells` of column `k`. -/
theorem Ok.colByte_in (hx : Ok x) {k : Nat} (hk : k < 4) {o : Nat} (ho : o < 8 * x.cells) :
    InColumns x.y.cols x.cells (x.col k + BitVec.ofNat 64 o) ∧
      (x.col k + BitVec.ofNat 64 o).toNat = (x.col k).toNat + o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hco⟩ := hx.inv
  have hnw := (hco.1 _ (hx.col_mem hk)).2
  unfold NoWrap at hnw
  have he : (x.col k + BitVec.ofNat 64 o).toNat = (x.col k).toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨_, hx.col_mem hk, ?_⟩, he⟩
  show ((x.col k + BitVec.ofNat 64 o) - x.col k).toNat < 8 * x.cells
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- A byte of a column is off the claim's stack. -/
theorem Ok.col_not_stack (hx : Ok x) {k : Nat} (hk : k < 4) {o : Nat} (ho : o < 8 * x.cells) :
    ¬ scratchRet x.m0 x.S (x.col k + BitVec.ofNat 64 o) :=
  fun h ↦ hx.offJ _ h (Ok.j_of_cols (hx.colByte_in hk ho).1)


end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A leaf that writes only the frame's scratch bytes** (region `0`, below `480`). -/
theorem leaf_scratch (hx : Ok x) {A : Cut2} (h0 : A.rs[0]? = some (17, 488))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k x.m0 480 x.Out NoH A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S d)
    (hlim : (limOf S).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true) :
    SameOutside st.data.dmem d.dmem (scratch x.m0 x.S) := by
  have hs := hm.sameOutside_within hA.wf (writesWithin_limOf S)
  have hf := hx.fr_toNat
  have := hx.rsp
  have := hx.big
  refine hs.mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  have hq' := List.all_eq_true.mp hlim q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hq'.1, frame_region h0 hA] at hb
  cases hb
  rw [hx.scratch_iff]
  omega

end

/-! ## The invariant's words, by name -/

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.wX (hx : Ok x) : WordAt x.m0.dmem x.y.data 8 x.y.x.toNat := hx.inv.1
theorem Ok.wPl (hx : Ok x) : WordAt x.m0.dmem (x.y.data + 8#64) 8 x.y.pl.toNat := hx.inv.2.1
theorem Ok.wQ (hx : Ok x) : WordAt x.m0.dmem (x.y.data + 16#64) 8 x.y.q.toNat := hx.inv.2.2.1
theorem Ok.wCp (hx : Ok x) : WordAt x.m0.dmem (x.y.data + 24#64) 8 x.y.cp.toNat := hx.inv.2.2.2.1
theorem Ok.pl16 (hx : Ok x) : WordAt x.m0.dmem x.y.pl 1 pageLog := hx.inv.2.2.2.2.1
theorem Ok.qPl (hx : Ok x) : WordAt x.m0.dmem x.y.q 8 x.y.pl.toNat := hx.inv.2.2.2.2.2.1
theorem Ok.qGp (hx : Ok x) : WordAt x.m0.dmem (x.y.q + 8#64) 8 x.y.gp.toNat := hx.inv.2.2.2.2.2.2.1
theorem Ok.ncols (hx : Ok x) : x.y.cols.length = 4 := hx.inv.2.2.2.2.2.2.2.1
theorem Ok.colW (hx : Ok x) {c : Nat} (hc : c < 4) :
    WordAt x.m0.dmem (x.y.cp + BitVec.ofNat 64 (8 * c)) 8 (x.col c).toNat := hx.inv.2.2.2.2.2.2.2.2.1 c hc
theorem Ok.cellsAt (hx : Ok x) : CellsAt x.m0.dmem x.y.x x.mem x.y.pages x.y.pb := hx.inv.2.2.2.2.2.2.2.2.2.1
theorem Ok.gpVec (hx : Ok x) : ProverAsm.Statement.Commit.VecAt x.m0.dmem x.y.gp x.y.gb x.gpow.size :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.1
theorem Ok.ks (hx : Ok x) : ProverAsm.Statement.Commit.KsAt x.m0.dmem x.y.gb x.gpow.toList :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.2.1
theorem Ok.unw (hx : Ok x) : BytesAt x.m0.dmem (addrOf unwrittenCellLabel) (List.replicate 32 0) :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem r_data : (x.y.data, 32) ∈ memoryImageReads x.y x.mem x.gpow := by simp [memoryImageReads]
theorem r_pl : (x.y.pl, 1) ∈ memoryImageReads x.y x.mem x.gpow := by simp [memoryImageReads]
theorem r_q : (x.y.q, 16) ∈ memoryImageReads x.y x.mem x.gpow := by simp [memoryImageReads]
theorem r_cp : (x.y.cp, 32) ∈ memoryImageReads x.y x.mem x.gpow := by simp [memoryImageReads]
theorem r_x : (x.y.x, 32) ∈ memoryImageReads x.y x.mem x.gpow := by simp [memoryImageReads]
theorem r_pb : (x.y.pb, 8 * x.mem.pages.size) ∈ memoryImageReads x.y x.mem x.gpow := by
  simp [memoryImageReads]
theorem r_gp : (x.y.gp, 24) ∈ memoryImageReads x.y x.mem x.gpow := by simp [memoryImageReads]
theorem r_gb : (x.y.gb, 8 * x.gpow.size) ∈ memoryImageReads x.y x.mem x.gpow := by
  simp [memoryImageReads]
theorem r_unw : (addrOf unwrittenCellLabel, 32) ∈ memoryImageReads x.y x.mem x.gpow := by
  simp [memoryImageReads]
theorem r_page {p : Nat} (hp : p < x.mem.pages.size) :
    (x.y.pages p, 32 * 2 ^ pageLog) ∈ memoryImageReads x.y x.mem x.gpow :=
  List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)

end

/-! ## Mapped bytes -/

theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ProverAsm.Statement.Commit.UsizeAt d a n) : Mapped d a 8 := fun i hi ↦ by
  rw [h.2 i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)]; rfl

theorem Mapped.join {d : DataMem} {a : BitVec 64} {m n : Nat} (h1 : Mapped d a m)
    (h2 : Mapped d (a + BitVec.ofNat 64 m) n) : Mapped d a (m + n) := fun i hi ↦ by
  by_cases h : i < m
  · exact h1 i h
  · have := h2 (i - m) (by omega)
    rwa [addr_add, Nat.add_sub_cancel' (by omega)] at this

theorem Mapped.zero' {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d (a + BitVec.ofNat 64 0) n) :
    Mapped d a n := by
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h


/-! ## Memory at the cuts -/

namespace Ctx
variable (x : Ctx)

/-- **Memory at a cut**: changed only where the claim may change it, the columns the image's up to
`hi`. -/
def MemAt (hi : Nat → Nat) (d : DataMem) : Prop := SameOutside x.m0.dmem d x.Mod ∧ x.ColsAt hi d

end Ctx

section

theorem memAt_entry (x : Ctx) : x.MemAt (fun _ ↦ 8192 * x.cl.start) x.m0.dmem := by
  refine ⟨SameOutside.refl _ _, fun k hk o ho ↦ ?_⟩
  have h1 : ¬(8192 * x.cl.start ≤ o ∧ o < 8192 * x.cl.start) := by omega
  simp only [h1, ite_false]

/-- `hi` may name the same bytes differently. -/
theorem Ctx.MemAt.congr {x : Ctx} {hi hi' : Nat → Nat} {d : DataMem} (h : x.MemAt hi d) (e : ∀ k < 4, hi k = hi' k) :
    x.MemAt hi' d :=
  ⟨h.1, fun k hk o ho ↦ by rw [h.2 k hk o ho, e k hk]⟩


end

section
variable [Kraken.Labels] {x : Ctx}

/-- Memory at a cut survives writes to the claim's stack. -/
theorem Ok.memAt_scratch (hx : Ok x) {hi : Nat → Nat} {d d' : DataMem} (h : x.MemAt hi d)
    (hs : SameOutside d d' (scratch x.m0 x.S)) : x.MemAt hi d' := by
  refine ⟨(h.1.trans hs).mono fun p hp ↦ hp.elim id (.inl), fun c hc o ho ↦ ?_⟩
  rw [← h.2 c hc o ho]
  refine hs _ fun h' ↦ hx.col_not_stack hc ho ?_
  rw [hx.scratch_iff] at h'
  exact hx.scratchRet_iff.mpr (by omega)


end


/-! ## Regions and aliases from the block's head on -/

section
variable [Kraken.Labels] {x : Ctx}

/-- The page log's byte, the pair, the columns' addresses, the memory's `32` bytes and `gpow`'s `Vec`
are data memory at the entry. -/
theorem Ok.mapped_pl (hx : Ok x) : Mapped x.m0.dmem x.y.pl 1 := hx.pl16.1

theorem Ok.mapped_q (hx : Ok x) : Mapped x.m0.dmem x.y.q 16 :=
  Mapped.join (m := 8) (n := 8) hx.qPl.1 hx.qGp.1

theorem Ok.mapped_cp (hx : Ok x) : Mapped x.m0.dmem x.y.cp 32 := by
  have h0 := hx.colW (c := 0) (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  exact mapped32 h0 (hx.colW (c := 1) (by decide)) (hx.colW (c := 2) (by decide)) (hx.colW (c := 3) (by decide))

theorem Ok.mapped_x (hx : Ok x) : Mapped x.m0.dmem x.y.x 32 := by
  obtain ⟨-, hlen, ⟨cap, hc, hp, hl, -⟩, -⟩ := hx.cellsAt
  have m8 : Mapped x.m0.dmem x.y.x 8 := UsizeAt.mapped hc
  have m16 := Mapped.join m8 (UsizeAt.mapped hp)
  have m24 := Mapped.join m16 (UsizeAt.mapped hl)
  exact Mapped.join m24 (UsizeAt.mapped hlen)

theorem Ok.mapped_gp (hx : Ok x) : Mapped x.m0.dmem x.y.gp 24 := by
  obtain ⟨cap, hc, hp, hl, -⟩ := hx.gpVec
  exact Mapped.join (Mapped.join (UsizeAt.mapped hc) (UsizeAt.mapped hp)) (UsizeAt.mapped hl)

/-- **Regions `4` to `8` of `rsB` are in what the closure reads**, at ghosts placing them. -/
theorem Ok.read_rsB (hx : Ok x) {g : Nat → BitVec 64} (hb : BaseG x g) {r j n : Nat} (h4 : 4 ≤ r)
    (h : rsB[r]? = some (j, n)) (h25 : r = 8 → g 25 = x.y.gp) :
    ∃ a N o, (a, N) ∈ memoryImageReads x.y x.mem x.gpow ∧ g j = a + BitVec.ofNat 64 o ∧
      o + n ≤ N ∧ 0 < n ∧ Mapped x.m0.dmem (g j) n := by
  have z : ∀ a : BitVec 64, a = a + BitVec.ofNat 64 0 := fun a ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  match r, h4, h with
  | 4, _, h => simp only [rsB] at h; cases h
               exact ⟨_, _, 0, r_pl, by rw [hb.g21]; exact z _, le_rfl, by decide, by rw [hb.g21]; exact hx.mapped_pl⟩
  | 5, _, h => simp only [rsB] at h; cases h
               exact ⟨_, _, 0, r_q, by rw [hb.g22]; exact z _, le_rfl, by decide, by rw [hb.g22]; exact hx.mapped_q⟩
  | 6, _, h => simp only [rsB] at h; cases h
               exact ⟨_, _, 0, r_cp, by rw [hb.g23]; exact z _, le_rfl, by decide, by rw [hb.g23]; exact hx.mapped_cp⟩
  | 7, _, h => simp only [rsB] at h; cases h
               exact ⟨_, _, 0, r_x, by rw [hb.g24]; exact z _, le_rfl, by decide, by rw [hb.g24]; exact hx.mapped_x⟩
  | 8, _, h => simp only [rsB] at h; cases h
               exact ⟨_, _, 0, r_gp, by rw [h25 rfl]; exact z _, le_rfl, by decide, by rw [h25 rfl]; exact hx.mapped_gp⟩
  | r + 9, _, h => simp [rsB] at h

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The regions of a cut from `c50` on within `Rd` and `Wr`**: the first of them `rsB`'s, the others by `h`. -/
theorem Runs.rsIn {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} (hx : Ok x)
    (hW : Runs x tr Rd Wr) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 480 x.Out
    NoH A P g st)
    (hb : BaseG x g) {p : Nat} (hrs : ∀ r < p, A.rs[r]? = rsB[r]?) (hro : ∀ r < p, r = 0 ∨ r ∈ A.ro) (h25 : 8 < p →
    g 25 = x.y.gp)
    (h : ∀ r, p ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → (r ∈ A.ro ∧ ∀ i < n, Rd (b + BitVec.ofNat 64 i)) ∨
      ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ Wr (b + BitVec.ofNat 64 i)) : A.In Rd Wr g := by
  refine hW.cutIn hx fun r b n hr ↦ ?_
  by_cases hrp : r < p
  swap
  · exact .inr (h r (by omega) b n hr)
  have hr' := hr
  rw [Cut.regions_get, hrs r hrp] at hr'
  obtain ⟨⟨j, n'⟩, hj, he⟩ := Option.map_eq_some_iff.mp hr'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  by_cases h4 : 4 ≤ r
  · obtain ⟨a, N, o, ha, he, hn, -, -⟩ := hx.read_rsB hb h4 hj (fun h8 ↦ h25 (by omega))
    refine .inr (.inl ⟨(hro r hrp).resolve_left (by omega), ?_⟩)
    rw [he]
    exact hW.sub hx ha hn
  have z : ∀ {a : BitVec 64} {N : Nat}, (a, N) ∈ memoryImageReads x.y x.mem x.gpow → ∀ i < N,
      Rd (a + BitVec.ofNat 64 i) := fun {a N} ha i hi ↦ by
    have := hW.sub hx (o := 0) (n := N) ha (by omega) i hi
    rwa [BitVec.add_zero] at this
  have hro' : r ≠ 0 → r ∈ A.ro := fun h ↦ (hro r hrp).resolve_left h
  match r, h4, hj, hro' with
  | 0, _, hj, _ => simp only [rsB] at hj; cases hj; exact .inl ⟨hA.fixed.base_eq, rfl⟩
  | 1, _, hj, hro' =>
    simp only [rsB] at hj; cases hj
    refine .inr (.inl ⟨hro' (by decide), ?_⟩)
    have e : g 5 = x.y.data := (hA.fixed.regs .rdi).trans hx.rdi
    rw [e]; exact z r_data
  | 2, _, hj, hro' =>
    simp only [rsB] at hj; cases hj
    exact .inr (.inl ⟨hro' (by decide), by rw [hb.g18]; exact hW.got⟩)
  | 3, _, hj, hro' =>
    simp only [rsB] at hj; cases hj
    exact .inr (.inl ⟨hro' (by decide), by rw [hb.g19]; exact z r_unw⟩)
  | r + 4, h4, _, _ => exact absurd (Nat.le_add_left 4 r) h4

omit [Host] in
/-- `rsB`'s regions but the frame are read-only. -/
theorem roB_lt {r : Nat} (hr : r < 9) : r = 0 ∨ r ∈ roB := by revert r; decide

/-- A cut with no region beside `rsB`'s nine. -/
theorem Runs.rsIn9 {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} (hx : Ok x)
    (hW : Runs x tr Rd Wr) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 480 x.Out
    NoH A P g st)
    (hb : BaseG x g) (h25 : g 25 = x.y.gp) (hrs : A.rs = rsB) (hro : A.ro = roB) : A.In Rd Wr g :=
  hW.rsIn hx hA hb (p := 9) (fun r _ ↦ by rw [hrs]) (fun r hr ↦ by rw [hro]; revert r; decide) (fun _ ↦ h25) fun r hr b
      n h ↦ by
    have := regions_lt (B := A.toCut) h
    rw [hrs] at this
    exact absurd this (by simp [rsB]; omega)

/-- A region's base, by the cut's region list. -/
theorem base_of {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat} (h : B.rs[r]? = some (j, n)) :
    (B.envAt k g d).base r = g j :=
  Env.base_eq (n := n) (by show (B.regions g)[r]? = _; rw [Cut.regions_get, h]; rfl)

/-- An alias `(var j, r, 0)` of a region whose base ghost is `j`. -/
theorem alias_var {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat} (h : B.rs[r]? = some (j, n)) :
    (Sym.var j).eval (B.envAt k g d) = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [base_of h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl

/-- An alias `(load 5 o 8, r, 0)`: the pair's word `o` is region `r`'s base. -/
theorem alias_load {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n o : Nat}
    (h5 : B.rs[5]? = some (22, 16)) (h : B.rs[r]? = some (j, n))
    (hw : WordAt d.dmem (g 22 + BitVec.ofNat 64 o) 8 (g j).toNat) :
    (Sym.load 5 o 8).eval (B.envAt k g d) = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [base_of h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show (B.envAt k g d).load 5 o 8 = g j
  rw [load_wordAt (env := B.envAt k g d) (by rw [base_of h5]; exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The aliases of a block's head**. -/
theorem aliases4_ok {B : Cut2} (hrs : B.rs.take 8 = rsB.take 8) {g : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ aliasesB.take 4, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hr : ∀ r, r < 8 → B.rs[r]? = (rsB.take 8)[r]? := fun r hr ↦ by
    rw [← hrs, List.getElem?_take_of_lt hr]
  intro q hq
  simp only [aliasesB, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact alias_var (n := 1) (hr 4 (by decide))
  · exact alias_var (n := 16) (hr 5 (by decide))
  · exact alias_var (n := 32) (hr 6 (by decide))
  · exact alias_var (n := 32) (hr 7 (by decide))

/-- **The aliases from the line's head on**: the pair's words are the page log's and `gpow`'s
`Vec`'s addresses. -/
theorem aliasesB_ok {B : Cut2} (hrs : B.rs.take 9 = rsB) {g : Nat → BitVec 64} {d : MachineData}
    (hq0 : WordAt d.dmem (g 22 + BitVec.ofNat 64 0) 8 (g 21).toNat)
    (hq8 : WordAt d.dmem (g 22 + BitVec.ofNat 64 8) 8 (g 25).toNat) :
    ∀ q ∈ aliasesB, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hr : ∀ r, r < 9 → B.rs[r]? = rsB[r]? := fun r hr ↦ by
    rw [← hrs, List.getElem?_take_of_lt hr]
  intro q hq
  simp only [aliasesB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact alias_var (n := 1) (hr 4 (by decide))
  · exact alias_var (n := 16) (hr 5 (by decide))
  · exact alias_var (n := 32) (hr 6 (by decide))
  · exact alias_var (n := 32) (hr 7 (by decide))
  · exact alias_load (n := 1) (hr 5 (by decide)) (hr 4 (by decide)) hq0
  · exact alias_load (n := 24) (hr 5 (by decide)) (hr 8 (by decide)) hq8

/-- The pair's words at a cut, its ghosts the environment's. -/
theorem Ok.pair_words (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod) :
    WordAt d (x.y.q + BitVec.ofNat 64 0) 8 x.y.pl.toNat ∧ WordAt d (x.y.q + BitVec.ofNat 64 8) 8 x.y.gp.toNat := by
  refine ⟨hx.word_in hs r_q (o := 0) (by decide) ?_, hx.word_in hs r_q (o := 8) (by decide) hx.qGp⟩
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hx.qPl

end


/-! ## Words of `usize`s and loads -/

theorem UsizeAt.wordAt {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ProverAsm.Statement.Commit.UsizeAt d a n) : WordAt d a 8 n := by
  have hw := wordAt_byteOf (d := d) (a := a) (x := n.toUInt64.toBitVec) fun i hi ↦ by
    rw [h.2 i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)]
    simp only [wordBytes_byteOf, List.getElem_map, List.getElem_range]
  have e : n.toUInt64.toBitVec.toNat = n := by
    simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h.1
  rwa [e] at hw

/-- A load of a `usize`. -/
theorem load_usize [Kraken.Labels] {env : Env} {r o n : Nat}
    (h : ProverAsm.Statement.Commit.UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) n) :
    env.load r o 8 = BitVec.ofNat 64 n := load_wordAt (UsizeAt.wordAt h)


/-! ## Ghosts an edge keeps -/

section
variable [Kraken.Labels] {x : Ctx}

/-- A ghost no entry of `σ` names. -/
theorem gOf_keep' {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g) {j : Nat}
    (h : (σ.lookup j).isNone = true) : gOf σ env j = g j := by
  rw [gOf_keep (Option.isNone_iff_eq_none.mp h), henv]

theorem BaseG.keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g)
    (h : ∀ j ∈ [18, 19, 21, 22, 23, 24], (σ.lookup j).isNone = true) (hb : BaseG x g) : BaseG x (gOf σ env) where
  g18 := by rw [gOf_keep' henv (h 18 (by simp))]; exact hb.g18
  g19 := by rw [gOf_keep' henv (h 19 (by simp))]; exact hb.g19
  g21 := by rw [gOf_keep' henv (h 21 (by simp))]; exact hb.g21
  g22 := by rw [gOf_keep' henv (h 22 (by simp))]; exact hb.g22
  g23 := by rw [gOf_keep' henv (h 23 (by simp))]; exact hb.g23
  g24 := by rw [gOf_keep' henv (h 24 (by simp))]; exact hb.g24

/-- The block's ghosts, kept by an edge that names none of them. -/
def blockKeys : List Nat := [18, 19, 21, 22, 23, 24, 28, 30, 31, 32, 33, 34, 35]

theorem BlockG.keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} {t : Nat} (henv : env.vars = g)
    (h : ∀ j ∈ blockKeys, (σ.lookup j).isNone = true) (hb : BlockG x t g) : BlockG x t (gOf σ env) where
  toBaseG := hb.toBaseG.keep henv fun j hj ↦ h j (by simp [blockKeys] at hj ⊢; omega)
  lo := hb.lo
  hi := hb.hi
  g28 := by rw [gOf_keep' henv (h 28 (by simp [blockKeys]))]; exact hb.g28
  g30 := by rw [gOf_keep' henv (h 30 (by simp [blockKeys]))]; exact hb.g30
  g31 := by rw [gOf_keep' henv (h 31 (by simp [blockKeys]))]; exact hb.g31
  g32 := by rw [gOf_keep' henv (h 32 (by simp [blockKeys]))]; exact hb.g32
  g33 := by rw [gOf_keep' henv (h 33 (by simp [blockKeys]))]; exact hb.g33
  g34 := by rw [gOf_keep' henv (h 34 (by simp [blockKeys]))]; exact hb.g34
  g35 := by rw [gOf_keep' henv (h 35 (by simp [blockKeys]))]; exact hb.g35

/-- The line's ghosts. -/
def lineKeys : List Nat := blockKeys ++ [25, 29, 36, 37, 38, 39, 40]

theorem LineG.keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} {t L : Nat} (henv : env.vars = g)
    (h : ∀ j ∈ lineKeys, (σ.lookup j).isNone = true) (hb : LineG x t L g) : LineG x t L (gOf σ env) where
  toBlockG := hb.toBlockG.keep henv fun j hj ↦ h j (List.mem_append_left _ hj)
  hL := hb.hL
  g25 := by rw [gOf_keep' henv (h 25 (by simp [lineKeys]))]; exact hb.g25
  g29 := by rw [gOf_keep' henv (h 29 (by simp [lineKeys]))]; exact hb.g29
  g36 := by rw [gOf_keep' henv (h 36 (by simp [lineKeys]))]; exact hb.g36
  g37 := by rw [gOf_keep' henv (h 37 (by simp [lineKeys]))]; exact hb.g37
  g38 := by rw [gOf_keep' henv (h 38 (by simp [lineKeys]))]; exact hb.g38
  g39 := by rw [gOf_keep' henv (h 39 (by simp [lineKeys]))]; exact hb.g39
  g40 := by rw [gOf_keep' henv (h 40 (by simp [lineKeys]))]; exact hb.g40

theorem BufG.keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} {t L j : Nat} (henv : env.vars = g)
    (h : ∀ c < 4, ∀ i < j, (σ.lookup (50 + 8 * c + i)).isNone = true) (hb : BufG x t L j g) :
    BufG x t L j (gOf σ env) :=
  fun c hc i hi ↦ by rw [gOf_keep' henv (h c hc i hi)]; exact hb c hc i hi

end

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
