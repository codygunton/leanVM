module

public import ProverX64V3Clmul.Shim.Start.Insert.Edge
public import ProverX64V3Clmul.Shim.Start.Insert.Vals
public import ProverX64V3Clmul.Shim.Start.Insert.Model
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Runtime.Bytes

/-!
# The hint map's `insert`: what the steps share

- the ghosts an edge gives or keeps (`gOf_keep`, `gOf_given`), a cut's environment (`envAt_base`);
- the windows into the table's block (`win_ctrl`, `win_bucket`), each cut's windows (`win_one`,
  `win_none`) and a single window's apartness (`app_one`);
- the table's bytes off the frame (`Facts.ctrlByte`, `Facts.bucket_same`), a load of the header;
- the table of cuts (`node`, `fact`), the measure `μ` and a step's goal (`Goal`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion BlocksLive NotOwned)
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverAsm.Model.End (fieldOf)

@[expose] public section

/-! ## Ghosts and environments -/

/-- A ghost an edge does not give keeps its value. -/
theorem gOf_keep [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none)
    {env : Env} : gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none, Sym.eval]

/-- A ghost an edge gives: its value in the source's environment. -/
theorem gOf_given [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} {v : Sym}
    (h : σ.lookup j = some v) {env : Env} : gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

variable [Host] {k : Nat}

theorem envAt_vars (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) :
    (A.envAt k g d).vars = g := rfl

theorem envAt_mem0 (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) :
    (A.envAt k g d).mem0 = d.dmem := rfl

/-- Region `r` of a cut's environment is based at its ghost. -/
theorem envAt_base {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r x n : Nat}
    (h : A.rs[r]? = some (x, n)) : (A.envAt k g d).base r = g x := by
  show (((A.regions g)[r]?).map (·.1)).getD 0 = g x
  rw [Cut.regions_get, h]
  rfl

theorem regions_none {A : Cut2} {g : Nat → BitVec 64} {r : Nat} (h : A.rs.length ≤ r) :
    (A.regions g)[r]? = none := by
  rw [Cut.regions_get, List.getElem?_eq_none h]
  rfl

theorem regions_some {A : Cut2} {g : Nat → BitVec 64} {r x n : Nat} (h : A.rs[r]? = some (x, n)) :
    (A.regions g)[r]? = some (g x, n) := by
  rw [Cut.regions_get, h]
  rfl

theorem edgeOk2_writes {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- A load of a word. -/
theorem load_word [Kraken.Labels] {env : Env} {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  show env.load r off n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

/-- A load of 8 bytes, as `wordOf`. -/
theorem load_wordOf [Kraken.Labels] (env : Env) (r off n : Nat) :
    (Sym.load r off n).eval env =
      BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) :=
  ProverX64V3Clmul.Pool.load_eq_wordOf env r off

theorem ofNat_and {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)]

/-! ## Windows -/

variable {c : Ctx}

/-- A cut with one window, region 5. -/
theorem win_one {A : Cut2} {x n : Nat} (hrs : A.rs = base5 ++ [(x, n)]) {g : Nat → BitVec 64}
    (h : InBlk c (g x) n) : ∀ r b n', 5 ≤ r → (A.regions g)[r]? = some (b, n') → InBlk c b n' := by
  intro r b n' hr hb
  rcases Nat.eq_or_lt_of_le hr with rfl | hr
  · rw [regions_some (by rw [hrs]; rfl)] at hb
    cases hb
    exact h
  · rw [regions_none (by rw [hrs]; simp [base5]; omega)] at hb
    cases hb

/-- A cut without a window. -/
theorem win_none {A : Cut2} (hrs : A.rs = base5) {g : Nat → BitVec 64} :
    ∀ r b n', 5 ≤ r → (A.regions g)[r]? = some (b, n') → InBlk c b n' := by
  intro r b n' hr hb
  rw [regions_none (by rw [hrs]; simp [base5]; omega)] at hb
  cases hb

/-- One window is apart from no other window. -/
theorem app_one {A : Cut2} {x n : Nat} (hrs : A.rs = base5 ++ [(x, n)] ∨ A.rs = base5)
    {g : Nat → BitVec 64} :
    ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 → (A.regions g)[r]? = some (b, n) →
      (A.regions g)[r2]? = some (b2, n2) → (r ∉ A.ro ∨ r2 ∉ A.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 h1 h2 hne hb hb2 _
  have hl : A.rs.length ≤ 6 := by rcases hrs with h | h <;> rw [h] <;> simp [base5]
  have hr : r = 5 := by
    by_contra h'
    rw [regions_none (by omega)] at hb
    cases hb
  have hr2 : r2 = 5 := by
    by_contra h'
    rw [regions_none (by omega)] at hb2
    cases hb2
  omega


/-- The control bytes from `j`, `n` of them, lie in the block. -/
theorem Facts.win_ctrl (he : Facts c) {j n : Nat} (hn : 0 < n) (h : j + n ≤ c.M + 17) :
    InBlk c (c.ctrl + BitVec.ofNat 64 j) n := by
  obtain ⟨hg1, hg2, -⟩ := he.geo
  unfold InBlk
  rw [toNat_add_ofNat _ _ (by simp only [Ctx.blkN] at hg2; omega)]
  simp only [Ctx.blkN] at hg2 ⊢
  omega

/-- The value of `ctrl - 32 (i + 1)`, bucket `i`'s address. -/
theorem Facts.bucket_toNat (he : Facts c) {i : Nat} (hi : i ≤ c.M) :
    (bucketAt c.ctrl 32 i).toNat = c.ctrl.toNat - 32 * (i + 1) := by
  obtain ⟨hg1, hg2, -⟩ := he.geo
  simp only [Ctx.blkN] at hg2
  have h32 : 32 * (i + 1) < 2 ^ 64 := by omega
  unfold bucketAt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
  have := c.ctrl.isLt
  rw [show 2 ^ 64 - 32 * (i + 1) + c.ctrl.toNat = (c.ctrl.toNat - 32 * (i + 1)) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Bucket `i`'s 32 bytes lie in the block. -/
theorem Facts.win_bucket (he : Facts c) {i : Nat} (hi : i ≤ c.M) :
    InBlk c (bucketAt c.ctrl 32 i) 32 := by
  obtain ⟨hg1, hg2, -⟩ := he.geo
  unfold InBlk
  rw [he.bucket_toNat hi]
  simp only [Ctx.blkN]
  omega

/-- The frame: its bytes are the stack's, apart from the block, the header, `out`, the value, the
pool. -/
theorem Facts.frW_iff (he : Facts c) (a : BitVec 64) :
    FrW c a ↔ c.fr.toNat ≤ a.toNat ∧ a.toNat < c.fr.toNat + 88 := by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp
  have hS := he.hS
  unfold FrW
  rw [inRange_iff (by rw [r4]; show _ - 88 + 88 ≤ _; omega)]

/-- An address of the block is not the frame's. -/
theorem Facts.blk_notFr (he : Facts c) {a : BitVec 64}
    (h1 : c.blkB.toNat ≤ a.toNat) (h2 : a.toNat < c.blkB.toNat + c.blkN) : ¬ FrW c a := by
  obtain ⟨n1, n2, n3, n4, n5, n6, a12, a13, a14, a15, a16, a23, a24, a25, a26, a34, a35, a36, a45,
    a46, a56⟩ := he.apart
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp
  have hS := he.hS
  rw [he.frW_iff]
  unfold Apart at a45
  rw [r3] at a45
  rw [r4]
  show ¬ (_ - 88 ≤ _ ∧ _ < _ - 88 + 88)
  have : frameSize = 88 := rfl
  omega

/-- An address of the value's 24 bytes is not the frame's. -/
theorem Facts.val_notFr (he : Facts c) {i : Nat} (hi : i < 24) :
    ¬ FrW c (c.val + BitVec.ofNat 64 i) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, a12, a13, a14, a15, a16, a23, a24, a25, a26, a34, a35, a36, a45,
    a46, a56⟩ := he.apart
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp
  have hS := he.hS
  rw [he.frW_iff, toNat_add_ofNat _ _ (by unfold NoWrap at n3; omega), r4]
  unfold Apart at a34
  rw [r3] at a34
  show ¬ (_ - 88 ≤ _ ∧ _ < _ - 88 + 88)
  have : frameSize = 88 := rfl
  omega

/-- An address of the header's 48 bytes is not the frame's. -/
theorem Facts.hdr_notFr (he : Facts c) {i : Nat} (hi : i < 48) :
    ¬ FrW c (c.hdr + BitVec.ofNat 64 i) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, a12, a13, a14, a15, a16, a23, a24, a25, a26, a34, a35, a36, a45,
    a46, a56⟩ := he.apart
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp
  have hS := he.hS
  rw [he.frW_iff, toNat_add_ofNat _ _ (by unfold NoWrap at n1; omega), r4]
  unfold Apart at a14
  rw [r3] at a14
  show ¬ (_ - 88 ≤ _ ∧ _ < _ - 88 + 88)
  have : frameSize = 88 := rfl
  omega

/-- **A control byte**, where memory is the entry's off the frame. -/
theorem Facts.ctrlByte (he : Facts c) {d : DataMem} (hs : SameOutside c.m0.dmem d (FrW c)) {j : Nat}
    (hj : j < c.M + 16) : d.get? (c.ctrl + BitVec.ofNat 64 j) = some (c.t.ctrl j) := by
  obtain ⟨hb1, hb2⟩ := he.win_ctrl (j := j) (n := 1) (by decide) (by omega)
  rw [hs _ (he.blk_notFr hb1 (by omega))]
  exact he.tab.ctrlBytes j hj

/-- Bucket `i`'s bytes, where memory is the entry's off the frame. -/
theorem Facts.bucket_same (he : Facts c) {d : DataMem} (hs : SameOutside c.m0.dmem d (FrW c))
    {i : Nat} (hi : i ≤ c.M) {o : Nat} (ho : o < 32) :
    d.get? (bucketAt c.ctrl 32 i + BitVec.ofNat 64 o) =
      c.m0.dmem.get? (bucketAt c.ctrl 32 i + BitVec.ofNat 64 o) := by
  obtain ⟨hb1, hb2⟩ := he.win_bucket hi
  obtain ⟨hg1, hg2, -⟩ := he.geo
  have hnw : (bucketAt c.ctrl 32 i).toNat + o < 2 ^ 64 := by
    rw [he.bucket_toNat hi]; simp only [Ctx.blkN] at hg2; omega
  refine hs _ (he.blk_notFr ?_ ?_) <;> rw [toNat_add_ofNat _ _ hnw] <;> omega

/-- The value's bytes, where memory is the entry's off the frame. -/
theorem Facts.val_same (he : Facts c) {d : DataMem} (hs : SameOutside c.m0.dmem d (FrW c))
    {i : Nat} (hi : i < 24) :
    d.get? (c.val + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.val + BitVec.ofNat 64 i) :=
  hs _ (he.val_notFr hi)

/-- The header's bytes, where memory is the entry's off the frame. -/
theorem Facts.hdr_same (he : Facts c) {d : DataMem} (hs : SameOutside c.m0.dmem d (FrW c))
    {i : Nat} (hi : i < 48) :
    d.get? (c.hdr + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.hdr + BitVec.ofNat 64 i) :=
  hs _ (he.hdr_notFr hi)

/-! ## Numbers -/

/-- The mask is below `2 ^ 63`. -/
theorem Facts.M_lt (he : Facts c) : c.M < 2 ^ 63 := by
  obtain ⟨-, -, h⟩ := he.geo
  simp only [Ctx.blkN] at h
  omega

theorem Facts.toNat_M (he : Facts c) : (BitVec.ofNat 64 c.M).toNat = c.M := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans he.M_lt (by decide))

/-- A bucket's index is its own `&&&` with the mask. -/
theorem Facts.and_le (he : Facts c) {x : Nat} (h : x ≤ c.M) : x &&& c.M = x :=
  (he.rep.shape.and_mask x).trans (Nat.mod_eq_of_lt (by simp only [Ctx.M] at h; omega))

/-- The hash's top 7 bits are `h2`. -/
theorem h2_toNat (h : Nat) (hh : h < 2 ^ 64) : (h2 h).toNat = h / 2 ^ 57 := by
  rw [h2, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))

/-- A word's `&&&` with the mask, as a number. -/
theorem Facts.and_mask (he : Facts c) (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 c.M).toNat = x.toNat &&& c.M := by
  rw [BitVec.toNat_and, he.toNat_M]

/-! ## An edge, its ghosts named -/

/-- `At2.edge` with the target's ghosts `g'` named. -/
theorem At2.edge' {k : Nat} (he : Facts c) {A B : Cut2} (hcA : CutOk A) (hcB : CutOk B)
    (hdB : B.dirty = [(0, 0, 88)])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 5 S lim = true)
    (h18 : σ.lookup 18 = none) {g' : Nat → BitVec 64} (hg' : gOf σ (A.envAt k g st.data) = g')
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 88) ∨ (5 ≤ q.1 ∧ q.2.2 ≤ sizeAt A.toCut q.1))
    (hwinA : ∀ r b n, 5 ≤ r → (A.regions g)[r]? = some (b, n) → InBlk c b n)
    (hwinB : ∀ r b n, 5 ≤ r → (B.regions g')[r]? = some (b, n) → InBlk c b n)
    (happ : ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 →
      (B.regions g')[r]? = some (b, n) → (B.regions g')[r2]? = some (b2, n2) →
      (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' st'.data) =
      (B.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' st'.data)).toNat < q.2)
    (hP : P' g' st'.data) :
    At2 k c.m0 frameSize (Out c) (Hp c) B P' g' st' := by
  subst hg'
  exact At2.edge he hcA hcB hdB hA hm hpc hok h18 hlim hwinA hwinB happ hal hbd hP

/-! ## Carrying facts -/

/-- A walk without writes leaves memory as it was. -/
theorem same_of_nil {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hwf : env.WFRo) (hw : writesWithin S [] = true) :
    SameOutside env.mem0 d.dmem (fun _ ↦ False) :=
  (hm.sameOutside_within hwf hw).mono fun _ ⟨_, hq, _⟩ ↦ by cases hq

theorem InBlk.mono {b : BitVec 64} {n m : Nat} (h : InBlk c b n) (hm : m ≤ n) : InBlk c b m :=
  ⟨h.1, by have := h.2; omega⟩

/-- The facts every cut knows, carried over a walk that writes nothing and keeps the ghosts. -/
theorem GB.carry {W : BitVec 64 → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : GB c W g d) (hdf : d'.df = d.df) (hs : SameOutside d.dmem d'.dmem (fun _ ↦ False))
    (h20 : g' 20 = g 20) (h21 : g' 21 = g 21) (h26 : g' 26 = g 26) (h31 : g' 31 = g 31) :
    GB c W g' d' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  exact ⟨hdf.trans e1, fun a ha ↦ (hs a id).trans (e2 a ha), h20.trans e3, h21.trans e4,
    h26.trans e5, fun q hq ↦ by rw [h31]; exact e6 q hq⟩

/-- The probe's state, carried where its ghosts are kept. -/
theorem Pos.congr {n : Nat} {g g' : Nat → BitVec 64} (h : Pos c n g) (h23 : g' 23 = g 23)
    (h24 : g' 24 = g 24) (h25 : g' 25 = g 25) : Pos c n g' := by
  unfold Pos SlotSt at *
  rw [h23, h24, h25]
  exact h

/-- **A group's byte**: byte `t` of the word at `o` of region 5, the group at `ctrl + p`. -/
theorem Facts.grpByte (he : Facts c) {env : Env} (hs : SameOutside c.m0.dmem env.mem0 (FrW c))
    {p : Nat} (hb : env.base 5 = c.ctrl + BitVec.ofNat 64 p) (hp : p ≤ c.M) {o t : Nat}
    (ho : o + t < 16) (ht : t < 8) :
    wbyte ((Sym.load 5 o 8).eval env) t = (c.t.ctrl (p + (o + t))).toNat := by
  rw [wbyte_eq]
  show (NativeRustcX64.Sym.byteOf (env.load 5 o 8) t).toNat = _
  rw [byteOf_load ht (Nat.le_refl 8), hb, BitVec.add_assoc, ← BitVec.ofNat_add,
    he.ctrlByte hs (by omega)]
  rfl

/-- **A group's byte**, as the mask lemmas read it. -/
theorem Facts.grpByteV (he : Facts c) {env : Env} (hs : SameOutside c.m0.dmem env.mem0 (FrW c))
    {p : Nat} (hb : env.base 5 = c.ctrl + BitVec.ofNat 64 p) (hp : p ≤ c.M) {q : Nat}
    (hq : q < 16) : ProverX64V3Clmul.Pool.Fixups.byteV env grpL q = (c.t.ctrl (p + q)).toNat := by
  rw [grpL, byteV_load5 hq, hb, BitVec.add_assoc, ← BitVec.ofNat_add, he.ctrlByte hs (by omega)]
  rfl

/-- The group's bytes in two ghosts, loaded from region 5. -/
theorem Facts.grp (he : Facts c) {env : Env} (hs : SameOutside c.m0.dmem env.mem0 (FrW c))
    {p : Nat} (hb : env.base 5 = c.ctrl + BitVec.ofNat 64 p) (hp : p ≤ c.M)
    {g' : Nat → BitVec 64} (h27 : g' 27 = (Sym.load 5 0 8).eval env)
    (h28 : g' 28 = (Sym.load 5 8 8).eval env) : Grp c p g' := by
  intro q hq
  rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h
  · rw [h, h27, he.grpByte hs hb hp (by omega) (Nat.mod_lt _ (by decide))]
    congr 3
    omega
  · rw [h, h28, he.grpByte hs hb hp (by omega) (Nat.mod_lt _ (by decide))]
    congr 3
    omega

/-- **Bucket `(x & mask)`'s address**, 32 below the code's `ctrl - 32 ((x & mask) + 1)`. -/
theorem Facts.bucket_sym (he : Facts c) (x : BitVec 64) :
    c.ctrl - ((x &&& BitVec.ofNat 64 c.M) <<< 5) - BitVec.ofNat 64 32 =
      bucketAt c.ctrl 32 (x.toNat &&& c.M) := by
  obtain ⟨-, hg2, -⟩ := he.geo
  simp only [Ctx.blkN] at hg2
  have hi : x.toNat &&& c.M ≤ c.M := Nat.and_le_right
  unfold bucketAt
  rw [BitVec.sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, he.and_mask, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : (x.toNat &&& c.M) * 2 ^ 5 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 32 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show 32 * ((x.toNat &&& c.M) + 1) < 2 ^ 64 by omega)]
  omega

/-- The address the code computes for a matching byte's bucket (`keyBase`). -/
theorem Facts.eval_keyBase (he : Facts c) {env : Env} {P m : Sym} (h20 : env.vars 20 = c.ctrl)
    (h21 : env.vars 21 = BitVec.ofNat 64 c.M) :
    (keyBase P m).eval env =
      bucketAt c.ctrl 32 ((P.eval env + (Sym.un .ctz .W32 m).eval env).toNat &&& c.M) := by
  rw [← he.bucket_sym]
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 20) (BinOp.apply .shl .W64
    (BinOp.apply .and .W64 (BinOp.apply .add .W64 (P.eval env) ((Sym.un .ctz .W32 m).eval env))
      (env.vars 21)) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 32) = _
  simp only [BinOp.apply, low_W64, ext_W64, h20, h21]
  rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (by decide)]

/-! ## The table of cuts -/

/-- The entry's facts: the entry's state. -/
def PE (c : Ctx) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

/-- The cuts: the entry, the probe's three, the slot's four, the write. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => c95
  | 2 => c102
  | 3 => c116
  | 4 => c149
  | 5 => c198
  | 6 => c202
  | 7 => c153
  | _ => c163

/-- Each cut's facts. -/
def fact (c : Ctx) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PE c
  | 1 => P95 c
  | 2 => P102 c
  | 3 => P116 c
  | 4 => P149 c
  | 5 => P198 c
  | 6 => P202 c
  | 7 => P153 c
  | _ => P163 c

/-- The probe's group: a quarter of the stride. -/
def grpN (g : Nat → BitVec 64) : Nat := (g 23).toNat / 16

/-- A group's level: `2 ^ 18` per group left, above the slot's cuts. -/
def lvl (c : Ctx) (g : Nat → BitVec 64) : Nat := (c.M + 1 - grpN g) * 262144 + 10

/-- **The measure**: the groups left, then the probe's cut (the head, a match, the group's end),
the matching bytes left; after the probe, the cuts in order. -/
def μ (c : Ctx) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => (c.M + 2) * 262144 + 10
  | 1, g, _ => lvl c g + 196608
  | 2, g, _ => lvl c g + 65536 + (g 29).toNat
  | 3, g, _ => lvl c g
  | 4, _, _ => 9
  | 5, _, _ => 8
  | 6, _, _ => 7
  | 7, _, _ => 6
  | _, _, _ => 5

/-- `insert`'s return: its postcondition. -/
def Done (c : Ctx) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    InsertPost sipU32 c.rt c.S c.σ c.k0 c.k1 c.ctrl c.t c.mp c.v c.m0 st.data

/-- A step from cut `j`: the return, or a cut of smaller measure. -/
def Goal (k : Nat) (c : Ctx) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Done c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize (Out c) (Hp c) (node j') (fact c j') g' st' ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.Shim.Start.Insert
