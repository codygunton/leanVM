module

public import ProverAsm.Model.End.Layout
public import ProverX64V3Clmul.Execute.ExecOnce.LoopNext
public import ProverX64V3Clmul.Execute.ExecOnce.NameHash
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a name's hash (595 to 670)

- `NmH`: what the steps ask of a name `s`: its entry at `e` in a block of the function's, its bytes at `p`, an area of
  the entry off the result and the `Vec` (producers: `EoHints.names`, and `ReadsOff.res`, `.vec` of `ExecOnce.Glue2`);
- `fresh_name`: the windows of a cut on the entry (region 12) and on some of the name's bytes (region 13);
- `edge_D`: an edge between two cuts past the dispatch whose leaf writes the frame alone;
- `name_hash`: from 595 to 670, the state at ghost 92 the hash of the `n` bytes xored with `0xff` (`bytesHash`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- A byte of the program at the entry: its 216 bytes or a block of its heap. -/
def ProgIn (c : Call) (a : BitVec 64) : Prop :=
  InRange c.prog 216 a ∨ ProverAsm.Statement.TranscriptTier.InRegions
    (ProverAsm.Model.End.programBlocks c.m0.dmem c.prog) a

/-- **A name `s`**: its 24-byte entry at `e`, byte `o` of the block `X` of the function's, its bytes at `p`. -/
structure NmH (c : Call) (bl : List Region) (M : DataMem → Prop) (X : Region) (o : Nat) (e p : BitVec 64)
    (s : String) : Prop where
  blk : X ∈ bl
  off : e = X.1 + BitVec.ofNat 64 o
  le : o + 24 ≤ X.2
  held : HeldM c bl M
  ref : ∀ d, M d → WordAt d e 8 p.toNat ∧ WordAt d (e + BitVec.ofNat 64 8) 8 s.utf8ByteSize ∧
    BytesAt d p s.toUTF8.toList
  lt : s.utf8ByteSize < 2 ^ 63
  area : 0 < s.utf8ByteSize → c.fr.Area p s.utf8ByteSize
  prog : ∀ i < s.utf8ByteSize, ProgIn c (p + BitVec.ofNat 64 i)
  res : 0 < s.utf8ByteSize → Apart p s.utf8ByteSize c.res 296
  vec : 0 < s.utf8ByteSize → Apart p s.utf8ByteSize c.vec 24

/-- **The ghosts of a name being hashed**, `g1` those at 595. -/
structure HshG (g1 : Nat → BitVec 64) (e p : BitVec 64) (n : Nat) (g : Nat → BitVec 64) : Prop where
  keep : ∀ j < 91, g j = g1 j
  fin : g 120 = g1 120
  ent : g 73 = e
  len : g 94 = BitVec.ofNat 64 n
  ptr : g 96 = p

/-- **At 647**: `j` bytes hashed, `j` even, two more there. -/
structure P647 [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (e p : BitVec 64) (s : String) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 bl M g d where
  gh : HshG g1 e p s.utf8ByteSize g
  even : j % 2 = 0
  lt : j + 2 ≤ s.utf8ByteSize
  cur : g 91 = p + BitVec.ofNat 64 j
  st : g 92 = BitVec.ofNat 64 (bytesHash s j)
  left : g 93 = BitVec.ofNat 64 (s.utf8ByteSize / 2 * 2 - j)

/-- **At 662**: the last byte of an odd count. -/
structure P662 [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (e p : BitVec 64) (s : String) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 bl M g d where
  gh : HshG g1 e p s.utf8ByteSize g
  pos : 0 < s.utf8ByteSize
  cur : g 95 = p + BitVec.ofNat 64 (s.utf8ByteSize - 1)
  st : g 92 = BitVec.ofNat 64 (bytesHash s (s.utf8ByteSize - 1))

/-- **At 670**: the bytes hashed. -/
structure P670 [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (e p : BitVec 64) (s : String) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 bl M g d where
  gh : HshG g1 e p s.utf8ByteSize g
  st : g 92 = BitVec.ofNat 64 (bytesHash s s.utf8ByteSize) ^^^ BitVec.ofNat 64 255

/-! ## The values -/

/-- `Fold`'s constant. -/
def fkS : Sym := .lit 11400714819323198485

/-- Byte `o` of the name's window. -/
def byS (o : Nat) : Sym := .un (.zext .W8) .W32 (.load 13 o 1)

/-- The first byte's input: `b ^ h`. -/
def in0S : Sym := .bin .xor .W64 (byS 0) (.var 92)

/-- The second byte's input: the first step's halves xored in. -/
def in1S : Sym := .bin .xor .W64 (.bin .xor .W64 (byS 1) (.bin .mul .W64 fkS in0S)) (.bin .mulhi .W64 fkS in0S)

/-- The state after two bytes. -/
def twoS : Sym := .bin .xor .W64 (.bin .mulhi .W64 fkS in1S) (.bin .mul .W64 fkS in1S)

/-- The state after one byte. -/
def oneS : Sym := .bin .xor .W64 (.bin .mulhi .W64 fkS in0S) (.bin .mul .W64 fkS in0S)

def σN0 : List (Nat × Sym) := [(92, .lit 255), (94, .load 12 8 8), (96, .load 12 0 8)]

def σN1 : List (Nat × Sym) :=
  [(91, .load 12 0 8), (92, .lit 0), (93, .bin .and .W64 (.load 12 8 8) (.lit 18446744073709551614)),
    (94, .load 12 8 8), (96, .load 12 0 8)]

def σN2 : List (Nat × Sym) := [(95, .load 12 0 8), (92, .lit 0), (94, .load 12 8 8), (96, .load 12 0 8)]

def σT0 : List (Nat × Sym) :=
  [(91, .bin .add .W64 (.lit 2) (.var 91)), (92, twoS),
    (93, .bin .add .W64 (.lit 18446744073709551614) (.var 93))]

def σT1 : List (Nat × Sym) := [(92, .bin .xor .W64 twoS (.lit 255))]

def σT2 : List (Nat × Sym) := [(95, .bin .add .W64 (.lit 2) (.var 91)), (92, twoS)]

def σO : List (Nat × Sym) := [(92, .bin .xor .W64 oneS (.lit 255))]

end

public section

theorem ok_N : edgeOk2 σN0 nm82 h670 12 wk595.S0 lim0 = true ∧ edgeOk2 σN1 nm82 h647 12 wk595.S1 lim0 = true ∧
    edgeOk2 σN2 nm82 h662 12 wk595.S2 lim0 = true := ok_nm82F

theorem ok_T : edgeOk2 σT0 h647 h647 12 wk647.S0 lim0 = true ∧ edgeOk2 σT1 h647 h670 12 wk647.S1 lim0 = true ∧
    edgeOk2 σT2 h647 h662 12 wk647.S2 lim0 = true := ok_h647F

theorem ok_O : edgeOk2 σO h662 h670 12 wk662.S0 lim0 = true := ok_h662F

theorem and_neg2 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 18446744073709551614 = BitVec.ofNat 64 (n / 2 * 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by decide : 18446744073709551614 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n / 2 * 2 < 2 ^ 64)]
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, show 18446744073709551614 % 2 = 0 from rfl,
      show n / 2 * 2 % 2 = 0 by omega]
    simp
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show 18446744073709551614 / 2 = 2 ^ 63 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      show n / 2 * 2 / 2 = n / 2 by omega]
    by_cases hi : i < 63
    · rw [decide_eq_true hi, Bool.and_true]
    · rw [decide_eq_false hi, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : n / 2 < 2 ^ 63)
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem add_neg2 {r : Nat} (h2 : 2 ≤ r) (hr : r < 2 ^ 64) :
    BitVec.ofNat 64 18446744073709551614 + BitVec.ofNat 64 r = BitVec.ofNat 64 (r - 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt (by decide : 18446744073709551614 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r - 2 < 2 ^ 64),
    show 18446744073709551614 + r = (r - 2) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : r - 2 < 2 ^ 64)]

theorem wordAt1 {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) : WordAt d a 1 b.toNat := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h]
    rfl
  · have h' : d[a]? = some b := h
    simp [wordOf, h']

theorem zext8 {b : Nat} (hb : b < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.toNat_ofNat]
  omega

section
variable [Kraken.Labels] {E : Env}

/-- The low bit of a count, tested on a byte. -/
theorem even8 {j n : Nat} (h : E.vars j = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval E = decide (n % 2 = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, h]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [show (1 % 2 ^ 64 % 2 ^ 8 : Nat) = 1 from rfl, Nat.and_one_is_mod]
  omega

/-- A byte of the window at region 13. -/
theorem byS_eval {d : DataMem} {a : BitVec 64} {o : Nat} {b : UInt8} (hb : E.base 13 = a) (hd : E.mem0 = d)
    (h : d.get? (a + BitVec.ofNat 64 o) = some b) : (byS o).eval E = BitVec.ofNat 64 b.toNat := by
  have hl : E.load 13 o 1 = BitVec.ofNat 64 b.toNat := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hd]
    exact congrArg _ (wordAt1 h).2
  show UnOp.apply (.zext .W8) .W32 (E.load 13 o 1) = _
  rw [hl, zext8 b.toNat_lt]

theorem oneS_eval {h : BitVec 64} {b : BitVec 64} (h92 : E.vars 92 = h) (h0 : (byS 0).eval E = b) :
    oneS.eval E = foldB h b := by
  have hi : in0S.eval E = b ^^^ h := by
    show BinOp.apply .xor .W64 ((byS 0).eval E) (E.vars 92) = _
    rw [h0, h92]
    simp only [BinOp.apply, low_W64, ext_W64]
  show BinOp.apply .xor .W64 (BinOp.apply .mulhi .W64 foldK (in0S.eval E))
    (BinOp.apply .mul .W64 foldK (in0S.eval E)) = _
  rw [hi]
  unfold foldB
  generalize BinOp.apply .mulhi .W64 foldK (b ^^^ h) = y
  simp only [BinOp.apply, low_W64, ext_W64]

theorem twoS_eval {h b0 b1 : BitVec 64} (h92 : E.vars 92 = h) (h0 : (byS 0).eval E = b0)
    (h1 : (byS 1).eval E = b1) : twoS.eval E = foldB (foldB h b0) b1 := by
  have hi : in0S.eval E = b0 ^^^ h := by
    show BinOp.apply .xor .W64 ((byS 0).eval E) (E.vars 92) = _
    rw [h0, h92]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hj : in1S.eval E = b1 ^^^ foldB h b0 := by
    show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 ((byS 1).eval E) (BinOp.apply .mul .W64 foldK (in0S.eval E)))
      (BinOp.apply .mulhi .W64 foldK (in0S.eval E)) = _
    rw [h1, hi]
    unfold foldB
    generalize BinOp.apply .mulhi .W64 foldK (b0 ^^^ h) = y
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.xor_assoc, BitVec.xor_comm y]
  show BinOp.apply .xor .W64 (BinOp.apply .mulhi .W64 foldK (in1S.eval E))
    (BinOp.apply .mul .W64 foldK (in1S.eval E)) = _
  rw [hj]
  generalize foldB h b0 = h'
  unfold foldB
  generalize BinOp.apply .mulhi .W64 foldK (b1 ^^^ h') = y
  simp only [BinOp.apply, low_W64, ext_W64]

end

theorem apart_sub {p b : BitVec 64} {n m o k : Nat} (h : Apart p n b m) (hnw : NoWrap p n) (hk : 0 < k)
    (ho : o + k ≤ n) : Apart (p + BitVec.ofNat 64 o) k b m := by
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## Edges -/

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState}

/-- **An edge between two cuts past the dispatch**, its leaf writing the frame alone: the windows of `B` and its aliases
are the caller's. -/
theorem edge_D (he : Entry c) {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0) (hbA : A.bounds = frameAl)
    (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (53 ≤ q.1 ∧ q.1 ≠ 156)) = true)
    {S : SState} (hk : edgeOk2 σ A B 12 S lim0 = true) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtD k c D A P g st) (hP : PAft c g0 bl M g st.data) (hM : HeldM c bl M) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hfr : PAft c g0 bl M (gOf σ (A.envAt k g st.data)) st'.data → c.fr.Keeps st'.data →
      Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtD k c D B (PAft c g0 bl M) (gOf σ (A.envAt k g st.data)) st' := by
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hrsA.trans (List.append_assoc _ _ _)
  have hrs' : B.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mB) := hrsB.trans (List.append_assoc _ _ _)
  have hall : ∀ q ∈ σ, 53 ≤ q.1 ∧ q.1 ≠ 156 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)
  have hlow : ∀ j < 53, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 53) (fun q hq ↦ (hall q hq).1) hj
  have h156 : gOf σ (A.envAt k g st.data) 156 = g 156 := gOf_off (List.lookup_eq_none_iff.mpr fun q hq ↦ by
    simp only [bne_iff_ne, ne_eq]
    exact fun h ↦ (hall q hq).2 h.symm)
  have hL := hP.leaf he hrs hA hM hm (edgeOk2_within hk) hlow
  exact At2.next hA hm hpc hk (hfr hL (hA.kept.trans (hm.kept_ro hA.wf))) hal
    (fun q hq ↦ frameAl_carry (A := A) (B := B) (g := g) (d := st.data) hrsA hrsB (hlow 17 (by decide)) h156
      (fun q hq ↦ hA.m.bounds q.1 q.2 (show q ∈ A.bounds by rw [hbA]; exact hq)) q (by rw [hbB] at hq; exact hq))
    (frame_covD (A := A) (B := B) hrs hrs' hdA hdB (hlow 17 (by decide))) hL

/-- **The windows of a cut on a name**: its entry (region 12, born) and `m` of its bytes from byte `b` (region 13). -/
theorem fresh_name (he : Entry c) (hl : EoLabs c) {X : Region} {o : Nat} {e p : BitVec 64} {s : String}
    (H : NmH c bl M X o e p s) {A B : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hlb : A.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {w v m : Nat}
    (hrsB : B.rs = rs2 ++ [(w, 24), (v, m)]) (hborn : B.born = [12]) (hro : B.ro = ro2 ++ [12, 13])
    {g' : Nat → BitVec 64} (hg : ∀ q ∈ rs2, g' q.1 = g q.1) {d : MachineData} (hL : PAft c g0 bl M g' d)
    (hkm : c.fr.Keeps d) (hw : g' w = e) {b : Nat} (hv : g' v = p + BitVec.ofNat 64 b) (hm : 0 < m)
    (hbm : b + m ≤ s.utf8ByteSize) : Fresh2 c.m0 d c.fr.Out B g' 12 := by
  obtain ⟨σ', hrt⟩ := hL.rt
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt H.blk (o := o) (n := 24) H.le (by decide)
  rw [← H.off] at w1 w2 w3
  have harea := H.area (by omega)
  have hcl := he.ok.clean_of_area harea
  have hnw : NoWrap p s.utf8ByteSize := harea.2.1
  have hpos : ∀ q ∈ rs2, 0 < q.2 := by decide
  -- the first twelve regions, as at `A`
  have old : ∀ r b2 n2, r < 12 → (B.regions g')[r]? = some (b2, n2) →
      (A.envAt k g st.data).regions[r]? = some (b2, n2) ∧ 0 < n2 := fun r b2 n2 hr hb2 ↦ by
    have hr2 : r < rs2.length := hr
    rw [Cut.regions_get, hrsB, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2] at hb2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
    rw [hg _ (List.getElem_mem hr2)] at hb2
    refine ⟨?_, hb2.2 ▸ hpos _ (List.getElem_mem hr2)⟩
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrsA, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2]
    simp only [Option.map_some, hb2.1, hb2.2]
  have hlen : ∀ r b2 n2, (B.regions g')[r]? = some (b2, n2) → r < 14 := fun r b2 n2 h ↦ by
    by_contra hc
    rw [Cut.regions_get, hrsB, List.getElem?_eq_none (show 14 ≤ r by omega)] at h
    cases h
  have h12 : (B.regions g')[12]? = some (e, 24) := by
    rw [Cut.regions_get, hrsB, ← hw]
    rfl
  have h13 : (B.regions g')[13]? = some (p + BitVec.ofNat 64 b, m) := by
    rw [Cut.regions_get, hrsB, ← hv]
    rfl
  have ro12 : (12 : Nat) ∈ B.ro := by rw [hro]; decide
  have ro13 : (13 : Nat) ∈ B.ro := by rw [hro]; decide
  intro r hr b2 n2 hb2
  have hr14 := hlen r b2 n2 hb2
  rcases (by omega : r = 12 ∨ r = 13) with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h12.symm.trans hb2))
    refine ⟨w2, w1, fun r2 b3 n3 hne hb3 hor ↦ ?_,
      fun h ↦ absurd (by rw [hborn]; exact List.mem_singleton_self _) h,
      fun _ i hi ↦ (w3 i hi).elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (Option.isNone_iff_eq_none.mp h)⟩
    have h2 := hlen r2 b3 n3 hb3
    rcases (by omega : r2 < 12 ∨ r2 = 13) with h | rfl
    · obtain ⟨h3, h4⟩ := old r2 b3 n3 h hb3
      exact Fr.apart_of_heapish (by decide) h4 w3 (rs2_base_clean he hl hrsA hlb hA h h3)
    · exact hor.elim (absurd ro12) (absurd ro13)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h13.symm.trans hb2))
    refine ⟨fun i hi ↦ ?_, ?_, fun r2 b3 n3 hne hb3 hor ↦ ?_, fun _ i hi ↦ ?_,
      fun h ↦ absurd h (by rw [hborn]; decide)⟩
    · rw [addr_add]
      exact harea.mapped hkm _ (by omega)
    · unfold NoWrap at hnw ⊢
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · have h2 := hlen r2 b3 n3 hb3
      rcases (by omega : r2 < 12 ∨ r2 = 12) with h | rfl
      · have hr2 : r2 ∉ ro2 := fun h' ↦ hor.elim (absurd ro13) fun h'' ↦ h'' (by
          rw [hro]
          exact List.mem_append_left _ h')
        obtain ⟨h3, -⟩ := old r2 b3 n3 h hb3
        have h3' : (A.regions g)[r2]? = some (b3, n3) := h3
        rw [Cut.regions_get, hrsA, List.getElem?_append_left (show r2 < rs2.length from h)] at h3'
        have hcs : ∀ r < 12, r ∉ ro2 → r = 0 ∨ r = 1 ∨ r = 4 := by decide
        rcases hcs r2 h hr2 with rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (show some (g 17, frameSize + 8) = some (b3, n3) from h3'))
          rw [show g 17 = c.fr.base from hA.fixed.base_eq.trans rfl]
          exact apart_sub (Or.symm (he.ok.area_frame harea)) hnw hm hbm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (show some (g Reg64.rdi.idx, 296) = some (b3, n3) from h3'))
          rw [hA.fixed.regs .rdi]
          exact apart_sub (H.res (by omega)) hnw hm hbm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (show some (g Reg64.r9.idx, 24) = some (b3, n3) from h3'))
          rw [hA.fixed.regs .r9]
          exact apart_sub (H.vec (by omega)) hnw hm hbm
      · exact hor.elim (absurd ro13) (absurd ro12)
    · rw [addr_add]
      exact hcl.2.2 _ (by omega)

/-- **The window of a cut on a name's entry alone.** -/
theorem fresh_ent (he : Entry c) (hl : EoLabs c) {X : Region} {o : Nat} {e p : BitVec 64} {s : String}
    (H : NmH c bl M X o e p s) {A B : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hlb : A.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {w : Nat}
    (hrsB : B.rs = rs2 ++ [(w, 24)]) (hborn : B.born = [12]) {g' : Nat → BitVec 64}
    (hg : ∀ q ∈ rs2, g' q.1 = g q.1) {d : MachineData} (hL : PAft c g0 bl M g' d) (hw : g' w = e) :
    Fresh2 c.m0 d c.fr.Out B g' 12 := by
  obtain ⟨σ', hrt⟩ := hL.rt
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt H.blk (o := o) (n := 24) H.le (by decide)
  rw [← H.off, ← hw] at w1 w2 w3
  exact fresh_blk he hl hrsA hlb hA hrsB hborn hg (by decide) w1 w2 w3

omit [Host] in
theorem HshG.of {g1 g g' : Nat → BitVec 64} {e p : BitVec 64} {n : Nat} (h : HshG g1 e p n g)
    (hg : ∀ j, j ≠ 91 → j ≠ 92 → j ≠ 93 → j ≠ 95 → g' j = g j) : HshG g1 e p n g' where
  keep := fun j hj ↦ (hg j (by omega) (by omega) (by omega) (by omega)).trans (h.keep j hj)
  fin := (hg 120 (by decide) (by decide) (by decide) (by decide)).trans h.fin
  ent := (hg 73 (by decide) (by decide) (by decide) (by decide)).trans h.ent
  len := (hg 94 (by decide) (by decide) (by decide) (by decide)).trans h.len
  ptr := (hg 96 (by decide) (by decide) (by decide) (by decide)).trans h.ptr

variable {X : Region} {o : Nat} {e p : BitVec 64} {s : String}

/-- **595's step**: the name loaded; empty, to the finish (670); one byte, to 662; else into the loop (647). -/
theorem nm82_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : NmH c bl M X o e p s)
    {P : (Nat → BitVec 64) → MachineData → Prop} (h73 : g 73 = e) (hA : AtD k c D nm82 P g st)
    (hP : PAft c g0 bl M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D h670 (P670 c g0 g bl M e p s) g' st') ∨
      (∃ g', AtD k c D h647 (P647 c g0 g bl M e p s 0) g' st') ∨
      ∃ g', AtD k c D h662 (P662 c g0 g bl M e p s) g' st') st := by
  obtain ⟨k0, k1, k2⟩ := ok_N
  obtain ⟨r0, r8, -⟩ := H.ref _ hP.mem
  have hnlt : s.utf8ByteSize < 2 ^ 64 := Nat.lt_trans H.lt (by decide)
  have hb12 : (nm82.envAt k g st.data).base 12 = e :=
    (Env.base_eq (show (nm82.envAt k g st.data).regions[12]? = some (g 73, 24) from rfl)).trans h73
  have l0 : (nm82.envAt k g st.data).load 12 0 8 = p := by
    rw [load12 hb12 rfl (v := p.toNat) (by rw [BitVec.add_zero]; exact r0), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l8 : (nm82.envAt k g st.data).load 12 8 8 = BitVec.ofNat 64 s.utf8ByteSize := load12 hb12 rfl r8
  have hz := nzE (E := nm82.envAt k g st.data) (x := .load 12 8 8) l8 hnlt
  have h1 : (SBool.not (.cmp .eq .W64 (.load 12 8 8) (.lit 1))).eval (nm82.envAt k g st.data) =
      !decide (s.utf8ByteSize = 1) := by
    show (!(low .W64 ((nm82.envAt k g st.data).load 12 8 8) == low .W64 (BitVec.ofNat 64 1))) = _
    rw [low_W64, low_W64, l8]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨ofNat_eq hnlt (by decide), fun h ↦ by rw [h]⟩
  have gh : ∀ σ : List (Nat × Sym), (σ.all fun q ↦ decide (91 ≤ q.1 ∧ q.1 ≠ 120)) = true →
      gOf σ (nm82.envAt k g st.data) 94 = BitVec.ofNat 64 s.utf8ByteSize →
      gOf σ (nm82.envAt k g st.data) 96 = p →
      HshG g e p s.utf8ByteSize (gOf σ (nm82.envAt k g st.data)) := fun σ hσ h94 h96 ↦ by
    have hall : ∀ q ∈ σ, 91 ≤ q.1 ∧ q.1 ≠ 120 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)
    have hlow : ∀ j < 91, gOf σ (nm82.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 91) (fun q hq ↦ (hall q hq).1) hj
    exact ⟨hlow, gOf_off (List.lookup_eq_none_iff.mpr fun q hq ↦ by
      simp only [bne_iff_ne, ne_eq]
      exact fun h ↦ (hall q hq).2 h.symm), (hlow 73 (by decide)).trans h73, h94, h96⟩
  refine At2.walk hp hA wk595 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the empty name
    have h0 : s.utf8ByteSize = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hB := edge_D he (A := nm82) (B := h670) (mA := [(73, 24)]) (mB := [(73, 24)]) rfl rfl rfl rfl rfl rfl
      (σ := σN0) (by decide) k0 hA hP H.held hm hpc
      (fun hL _ ↦ fresh_ent he hl H (w := 73) (A := nm82) (mA := [(73, 24)]) rfl rfl hA rfl rfl
        (rs2_gOf (by decide)) hL h73)
      (fun q hq ↦ by
        obtain rfl : q = (.var 73, 12, 0) := List.mem_singleton.mp hq
        exact (BitVec.add_zero _).symm)
    exact .done _ (.inl ⟨_, { hB with p :=
      { toPAft := hB.p
        gh := gh σN0 (by decide) l8 l0
        st := by
          rw [h0]
          show BitVec.ofNat 64 255 = BitVec.ofNat 64 0 ^^^ BitVec.ofNat 64 255
          decide } }⟩)
  · -- two bytes or more
    have h0 : s.utf8ByteSize ≠ 0 := of_decide_eq_false (hz.symm.trans hc.2.1)
    have hn1 : s.utf8ByteSize ≠ 1 := fun h ↦ by
      have := h1.symm.trans hc.1
      rw [h] at this
      exact absurd this (by decide)
    have hB := edge_D he (A := nm82) (B := h647) (mA := [(73, 24)]) (mB := [(73, 24), (91, 2)]) rfl rfl rfl rfl rfl
      rfl (σ := σN1) (by decide) k1 hA hP H.held hm hpc
      (fun hL hkm ↦ fresh_name he hl H (w := 73) (v := 91) (A := nm82) (mA := [(73, 24)]) rfl rfl hA rfl rfl rfl
        (rs2_gOf (by decide)) hL
        hkm h73 (b := 0) (l0.trans (BitVec.add_zero _).symm) (by decide) (by omega))
      (fun q hq ↦ by
        simp only [h647, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact (BitVec.add_zero _).symm)
    exact .done _ (.inr (.inl ⟨_, { hB with p :=
      { toPAft := hB.p
        gh := gh σN1 (by decide) l8 l0
        even := rfl
        lt := by omega
        cur := l0.trans (BitVec.add_zero _).symm
        st := rfl
        left := by
          show BinOp.apply .and .W64 ((nm82.envAt k g st.data).load 12 8 8) (BitVec.ofNat 64 18446744073709551614) = _
          rw [l8]
          simp only [BinOp.apply, low_W64, ext_W64]
          exact and_neg2 hnlt } }⟩))
  · -- one byte
    have hn1 : s.utf8ByteSize = 1 := by
      have := h1.symm.trans hc.1
      simpa using this
    have hB := edge_D he (A := nm82) (B := h662) (mA := [(73, 24)]) (mB := [(73, 24), (95, 1)]) rfl rfl rfl rfl rfl
      rfl (σ := σN2) (by decide) k2 hA hP H.held hm hpc
      (fun hL hkm ↦ fresh_name he hl H (w := 73) (v := 95) (A := nm82) (mA := [(73, 24)]) rfl rfl hA rfl rfl rfl
        (rs2_gOf (by decide)) hL
        hkm h73 (b := 0) (l0.trans (BitVec.add_zero _).symm) (by decide) (by omega))
      (fun q hq ↦ by
        simp only [h662, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact (BitVec.add_zero _).symm)
    exact .done _ (.inr (.inr ⟨_, { hB with p :=
      { toPAft := hB.p
        gh := gh σN2 (by decide) l8 l0
        pos := by omega
        cur := by
          rw [hn1]
          exact l0.trans (BitVec.add_zero _).symm
        st := by
          rw [hn1]
          rfl } }⟩))

/-- **662's step**: the last byte, to the finish (670). -/
theorem h662_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : NmH c bl M X o e p s)
    (hA : AtD k c D h662 (P662 c g0 g1 bl M e p s) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D h670 (P670 c g0 g1 bl M e p s) g' st') st := by
  have hP : P662 c g0 g1 bl M e p s g st.data := hA.p
  have hpos := hP.pos
  have hul := utf8_len s
  have hlt : s.utf8ByteSize - 1 < s.toUTF8.toList.length := by omega
  have hb13 : (h662.envAt k g st.data).base 13 = p + BitVec.ofNat 64 (s.utf8ByteSize - 1) :=
    (Env.base_eq (show (h662.envAt k g st.data).regions[13]? = some (g 95, 1) from rfl)).trans hP.cur
  have hb0 := byS_eval (E := h662.envAt k g st.data) (o := 0) hb13 rfl (by
    rw [BitVec.add_zero]
    exact (H.ref _ hP.mem).2.2 _ hlt)
  have hv := (oneS_eval (E := h662.envAt k g st.data) hP.st hb0).trans (foldB_byte hlt)
  rw [Nat.sub_add_cancel hpos] at hv
  refine At2.walk hp hA wk662 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hB := edge_D he (A := h662) (B := h670) (mA := [(73, 24), (95, 1)]) (mB := [(73, 24)]) rfl rfl rfl rfl rfl rfl
    (σ := σO) (by decide) ok_O hA hP.toPAft H.held hm hpc
    (fun hL _ ↦ fresh_ent he hl H (w := 73) (A := h662) (mA := [(73, 24), (95, 1)]) rfl rfl hA rfl rfl
      (rs2_gOf (by decide)) hL
      hP.gh.ent)
    (fun q hq ↦ by
      obtain rfl : q = (.var 73, 12, 0) := List.mem_singleton.mp hq
      exact (BitVec.add_zero _).symm)
  exact .done _ ⟨_, { hB with p :=
    { toPAft := hB.p
      gh := hP.gh.of fun j _ h2 _ _ ↦ gOf_off (by
        rw [σO, List.lookup_cons, beq_eq_false_iff_ne.mpr h2]
        rfl)
      st := by
        show BinOp.apply .xor .W64 (oneS.eval (h662.envAt k g st.data)) (BitVec.ofNat 64 255) = _
        rw [hv]
        simp only [BinOp.apply, low_W64, ext_W64] } }⟩

/-- **647's step**: two bytes hashed; more, again; else the odd byte (662) or the finish (670). -/
theorem h647_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : NmH c bl M X o e p s) {j : Nat}
    (hA : AtD k c D h647 (P647 c g0 g1 bl M e p s j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtD k c D h670 (P670 c g0 g1 bl M e p s) g' st') ∨
      (∃ g', AtD k c D h647 (P647 c g0 g1 bl M e p s (j + 2)) g' st') ∨
      ∃ g', AtD k c D h662 (P662 c g0 g1 bl M e p s) g' st') st := by
  have hP : P647 c g0 g1 bl M e p s j g st.data := hA.p
  obtain ⟨k0, k1, k2⟩ := ok_T
  have hj2 := hP.lt
  have hje := hP.even
  have hnl := H.lt
  have hul := utf8_len s
  have hnlt : s.utf8ByteSize < 2 ^ 64 := by omega
  have hj0 : j < s.toUTF8.toList.length := by omega
  have hj1 : j + 1 < s.toUTF8.toList.length := by omega
  have hb13 : (h647.envAt k g st.data).base 13 = p + BitVec.ofNat 64 j :=
    (Env.base_eq (show (h647.envAt k g st.data).regions[13]? = some (g 91, 2) from rfl)).trans hP.cur
  have hbs := (H.ref _ hP.mem).2.2
  have b0 := byS_eval (E := h647.envAt k g st.data) (o := 0) hb13 rfl (by
    rw [BitVec.add_zero]
    exact hbs _ hj0)
  have b1 := byS_eval (E := h647.envAt k g st.data) (o := 1) hb13 rfl (by
    rw [addr_add]
    exact hbs _ hj1)
  have hv : twoS.eval (h647.envAt k g st.data) = BitVec.ofNat 64 (bytesHash s (j + 2)) := by
    rw [twoS_eval (E := h647.envAt k g st.data) hP.st b0 b1, foldB_byte hj0, foldB_byte hj1]
  have hr2 : 2 ≤ s.utf8ByteSize / 2 * 2 - j := by omega
  have h93 : (Sym.bin .add .W64 (.lit 18446744073709551614) (.var 93)).eval (h647.envAt k g st.data) =
      BitVec.ofNat 64 (s.utf8ByteSize / 2 * 2 - (j + 2)) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (h647.envAt k g st.data).vars 93 = _ from hP.left, add_neg2 hr2 (by omega), Nat.sub_sub]
  have h91 : (Sym.bin .add .W64 (.lit 2) (.var 91)).eval (h647.envAt k g st.data) = p + BitVec.ofNat 64 (j + 2) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (h647.envAt k g st.data).vars 91 = _ from hP.cur, BitVec.add_comm, addr_add]
  have hmore : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551614) (.var 93)) (.lit 0))).eval
      (h647.envAt k g st.data) = !decide (s.utf8ByteSize / 2 * 2 - (j + 2) = 0) := by
    show (!(low .W64 ((Sym.bin .add .W64 (.lit 18446744073709551614) (.var 93)).eval (h647.envAt k g st.data)) ==
      low .W64 (BitVec.ofNat 64 0))) = _
    rw [h93, low_W64, low_W64]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨ofNat_eq (by omega) (by decide), fun h ↦ by rw [h]⟩
  have hev := even8 (E := h647.envAt k g st.data) (j := 94) hP.gh.len hnlt
  refine At2.walk hp hA wk647 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- two more
    have h0 : s.utf8ByteSize / 2 * 2 - (j + 2) ≠ 0 := by
      have := hmore.symm.trans hc.1
      simpa using this
    have hB := edge_D he (A := h647) (B := h647) (mA := [(73, 24), (91, 2)]) (mB := [(73, 24), (91, 2)]) rfl rfl rfl
      rfl rfl rfl (σ := σT0) (by decide) k0 hA hP.toPAft H.held hm hpc
      (fun hL hkm ↦ fresh_name he hl H (w := 73) (v := 91) (A := h647) (mA := [(73, 24), (91, 2)])
        rfl rfl hA rfl rfl rfl
        (rs2_gOf (by decide)) hL hkm hP.gh.ent (b := j + 2) h91 (by decide) (by omega))
      (fun q hq ↦ by
        simp only [h647, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact (BitVec.add_zero _).symm)
    exact .done _ (.inr (.inl ⟨_, { hB with p :=
      { toPAft := hB.p
        gh := hP.gh.of fun i h1 h2 h3 _ ↦ gOf_off (by
          rw [σT0, List.lookup_cons, beq_eq_false_iff_ne.mpr h1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2,
            List.lookup_cons, beq_eq_false_iff_ne.mpr h3]
          rfl)
        even := by omega
        lt := by omega
        cur := h91
        st := hv
        left := h93 } }⟩))
  · -- an even count, done
    have h0 : s.utf8ByteSize / 2 * 2 - (j + 2) = 0 := by
      have := hmore.symm.trans hc.2.1
      simpa using this
    have he2 : s.utf8ByteSize % 2 = 0 := of_decide_eq_true (hev.symm.trans hc.1)
    have hjn : j + 2 = s.utf8ByteSize := by omega
    have hB := edge_D he (A := h647) (B := h670) (mA := [(73, 24), (91, 2)]) (mB := [(73, 24)]) rfl rfl rfl
      rfl rfl rfl (σ := σT1) (by decide) k1 hA hP.toPAft H.held hm hpc
      (fun hL _ ↦ fresh_ent he hl H (w := 73) (A := h647) (mA := [(73, 24), (91, 2)]) rfl rfl hA rfl rfl
        (rs2_gOf (by decide))
        hL hP.gh.ent)
      (fun q hq ↦ by
        obtain rfl : q = (.var 73, 12, 0) := List.mem_singleton.mp hq
        exact (BitVec.add_zero _).symm)
    exact .done _ (.inl ⟨_, { hB with p :=
      { toPAft := hB.p
        gh := hP.gh.of fun i _ h2 _ _ ↦ gOf_off (by
          rw [σT1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2]
          rfl)
        st := by
          show BinOp.apply .xor .W64 (twoS.eval (h647.envAt k g st.data)) (BitVec.ofNat 64 255) = _
          rw [hv, hjn]
          simp only [BinOp.apply, low_W64, ext_W64] } }⟩)
  · -- the odd byte
    have h0 : s.utf8ByteSize / 2 * 2 - (j + 2) = 0 := by
      have := hmore.symm.trans hc.2.1
      simpa using this
    have he2 : s.utf8ByteSize % 2 ≠ 0 := of_decide_eq_false (hev.symm.trans hc.1)
    have hjn : j + 2 = s.utf8ByteSize - 1 := by omega
    have hB := edge_D he (A := h647) (B := h662) (mA := [(73, 24), (91, 2)]) (mB := [(73, 24), (95, 1)]) rfl rfl rfl
      rfl rfl rfl (σ := σT2) (by decide) k2 hA hP.toPAft H.held hm hpc
      (fun hL hkm ↦ fresh_name he hl H (w := 73) (v := 95) (A := h647) (mA := [(73, 24), (91, 2)])
        rfl rfl hA rfl rfl rfl
        (rs2_gOf (by decide)) hL hkm hP.gh.ent (b := j + 2) h91 (by decide) (by omega))
      (fun q hq ↦ by
        simp only [h662, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact (BitVec.add_zero _).symm)
    exact .done _ (.inr (.inr ⟨_, { hB with p :=
      { toPAft := hB.p
        gh := hP.gh.of fun i _ h2 _ h4 ↦ gOf_off (by
          rw [σT2, List.lookup_cons, beq_eq_false_iff_ne.mpr h4, List.lookup_cons, beq_eq_false_iff_ne.mpr h2]
          rfl)
        pos := by omega
        cur := by
          rw [← hjn]
          exact h91
        st := by
          rw [← hjn]
          exact hv } }⟩))

/-- **The hash's loop**, with at most `r` bytes left after the next two, to the finish (670). -/
theorem hash_loop (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : NmH c bl M X o e p s) :
    ∀ (r j : Nat) (g : Nat → BitVec 64) (st : MachineState), s.utf8ByteSize ≤ j + 2 + r →
      AtD k c D h647 (P647 c g0 g1 bl M e p s j) g st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D h670 (P670 c g0 g1 bl M e p s) g' st') st := by
  intro r
  induction r with
  | zero =>
    intro j g st hr hA
    exact (h647_step hp he hl H hA).bind fun st1 h ↦ h.elim (fun h ↦ .done _ h) fun h ↦ h.elim
      (fun ⟨g', h1⟩ ↦ absurd (show P647 c g0 g1 bl M e p s (j + 2) g' st1.data from h1.p).lt (by omega))
      fun ⟨_, h1⟩ ↦ h662_step hp he hl H h1
  | succ r ih =>
    intro j g st hr hA
    exact (h647_step hp he hl H hA).bind fun st1 h ↦ h.elim (fun h ↦ .done _ h) fun h ↦ h.elim
      (fun ⟨g', h1⟩ ↦ ih (j + 2) g' st1 (by omega) h1) fun ⟨_, h1⟩ ↦ h662_step hp he hl H h1

/-- **A name's hash**, from 595 to 670. -/
theorem name_hash (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : NmH c bl M X o e p s)
    {P : (Nat → BitVec 64) → MachineData → Prop} (h73 : g 73 = e) (hA : AtD k c D nm82 P g st)
    (hP : PAft c g0 bl M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D h670 (P670 c g0 g bl M e p s) g' st') st :=
  (nm82_step hp he hl H h73 hA hP).bind fun st1 h ↦ h.elim (fun h ↦ .done _ h) fun h ↦ h.elim
    (fun ⟨g', h1⟩ ↦ hash_loop hp he hl H s.utf8ByteSize 0 g' st1 (by omega) h1)
    fun ⟨_, h1⟩ ↦ h662_step hp he hl H h1

#guard_axioms name_hash

end

end ProverX64V3Clmul.Execute.ExecOnce
