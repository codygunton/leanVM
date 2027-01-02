module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Arith
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Held
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Merge
public import ProverX64V3Clmul.Field.Powers.Exec
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import ProverAsm.Whir.X64.Ring.Phi
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
import ProverAsm.Heavy

/-!
# Elements in a walk's words (x86-64)

How the walks of `prove_layer`'s arithmetic start and what their checks say.

- `arS`, `arS_match`, `arS_wf`: a walk over the frame and the reduction's table (region `1`), some vector registers with their own lanes;
- `regIs`, `laneIs`, `wordIs`: a check of the word that a register, a lane or a written word of the frame has at the end, and what it gives on the machine;
- `ranOk`: a walk and its leaves' check;
- `splL`, `karL`: an element's words in the frame as leaves of a walk, and that they are its limbs;
- `splIs_get`: the written limbs are the element.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi F192At)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Trace (eval_load wordAt_of_bytesAt)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverAsm.Whir.X64.Ring (sqRow uR spHi spLo sqRow_eval spHi_eval spLo_eval sqAsm_xor lw0_sq lw1_sq lw2_sq)
open ProverAsm.Whir.X64.FoldRows (xo)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- The label of the reduction's table. -/
abbrev redLbl : Label := ".LCPI228_3"

/-- The reduction's table as region `1`. -/
def redTab : List Write := [⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩]

/-- **A walk's start for arithmetic in the frame**: the frame, the reduction's table and read-only regions of `ss` bytes, the vector registers `vr` with their own lanes and `vs` with the given ones. -/
def arS (ss : List Nat) (kn : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (vr : List RegMm) (vs : List (RegMm × List Sym) := []) : SState :=
  wS (74480 :: 16 :: ss) ((List.range (ss.length + 1)).map (· + 1)) (fr16 :: kn) [(redLbl, 1)] [alignFact 0 16, alignFactAt 0 16 32, alignFact 1 16] al redTab (vr.map own ++ vs)

/-- The environment of `arS`, the regions past the table `rs`. -/
def arE [Kraken.Labels] (m : MachineData) (c : LCall) (rs : List (BitVec 64 × Nat)) (ret : BitVec 64) : Env :=
  LEnv m c.dc ((addrOf redLbl, 16) :: rs) ((List.range (rs.length + 1)).map (· + 1)) ret

/-- A word of the frame, by the code's offset. -/
abbrev fL (o : Nat) : Sym := .load 0 (o + 16) 8

/-- The register's value passes the check `p`. -/
def regIs (S : SState) (r : Reg64) (p : Sym → Bool) : Bool := match S.reg r with
  | some v => p v
  | none => false

/-- Lane `j` of the vector register passes the check `p`. -/
def laneIs (S : SState) (r : RegMm) (j : Nat) (p : Sym → Bool) : Bool := match S.vreg r with
  | some v => p (vlaneAt v j)
  | none => false

/-- The word written at the code's offset `o` of the frame passes the check `p`. -/
def wordIs (S : SState) (o : Nat) (p : Sym → Bool) : Bool := match findWrite 0 (o + 16) S.mem with
  | some (v, _) => wroteAt 0 (o + 16) 8 v S.mem && p v
  | none => false

/-- The square of the word `x`, and the sum of two squares, as the code has them. -/
def sqS (x : Sym) : Sym := sqRow (uR (spHi x)) (spLo x)
def sqS2 (x y : Sym) : Sym := sqRow (uR (xo (spHi x) (spHi y))) (xo (spLo x) (spLo y))

/-- The reduction's table in a vector register. -/
def litR (r : RegMm) : RegMm × List Sym := (r, .lit gSpillLo :: .lit gSpillHi :: (List.range 6).map fun j ↦ .vreg r (j + 2))

/-- The stops of the function's own walks. -/
def okStop : Stop → Bool
  | .at _ => true
  | .call _ _ => true
  | _ => false

/-- The label that a call returns to. -/
def retOk (j : Nat) : Stop → Bool
  | .call _ i => decide (i = j)
  | _ => true

/-- An element's operands for a product, element `x` of the walk, at the code's offsets. -/
def karL (x lo mid cr : Nat) : List (Sym × List Nat) :=
  [(fL lo, [3 * x]), (fL (lo + 8), [3 * x + 1]), (fL mid, [3 * x + 2]), (fL (mid + 8), [3 * x, 3 * x + 1]), (fL cr, [3 * x, 3 * x + 2]), (fL (cr + 8), [3 * x + 1, 3 * x + 2])]

/-- An element's three words, the last one elsewhere. -/
def splL (x lo hi : Nat) : List (Sym × List Nat) := [(fL lo, [3 * x]), (fL (lo + 8), [3 * x + 1]), (fL hi, [3 * x + 2])]

/-- The element `x`'s limbs are at `lo`, `lo + 8` and `hi` at the walk's end, each passing `isLimb`. -/
def splIs (S : SState) (at_ : List (Sym × List Nat)) (its : List It) (lo hi : Nat) : Bool :=
  wordIs S lo (isLimb at_ its 0) && wordIs S (lo + 8) (isLimb at_ its 1) && wordIs S hi (isLimb at_ its 2)

/-- **A walk and its leaves' check in one**: the walk's values share their subterms, which a literal list of leaves would not. -/
def ranOk (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState) (ok : Leaf → Bool) : Bool := match run code jt cuts i S with
  | some lv => lv.all ok
  | none => false

/-- A leaf's value is its name's. -/
def AtOk [Kraken.Labels] (env : Env) (el : Nat → F192) (at_ : List (Sym × List Nat)) : Prop := ∀ p ∈ at_, p.1.eval env = xorN (limbN el) p.2

end

public section

theorem ranOk_get {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S : SState} {ok : Leaf → Bool} (h : ranOk code jt cuts i S ok = true) :
    ∃ lv, run code jt cuts i S = some lv ∧ lv.all ok = true := by
  unfold ranOk at h
  split at h
  · rename_i lv e; exact ⟨lv, e, h⟩
  · cases h

/-! ## The walk's start -/

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m m' : MachineData}

omit [Kraken.Labels] in
/-- The reduction's table is one of the file's constants. -/
theorem red_mem : (redLbl, [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]) ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.tables := by decide +kernel

omit [Kraken.Labels] in
theorem red_align : (redLbl, 16) ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.aligns := by decide +kernel

theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.red (he : LEntry c) (h : Base c lines bl sp pf pv σ 16 m) : (addrOf redLbl).toNat % 16 = 0 ∧ Reg1 c.dc m (addrOf redLbl, 16) ∧
    WordAt m.dmem (addrOf redLbl) 8 gSpillLo ∧ WordAt m.dmem (addrOf redLbl + 8#64) 8 gSpillHi := by
  obtain ⟨hb, -, hk⟩ := h.run.tableAt he red_mem
  have ha : (addrOf redLbl).toNat % 16 = 0 := he.link.align _ red_align
  have hN : NoWrap (addrOf redLbl) 16 := by
    have := (addrOf redLbl).isLt
    unfold NoWrap
    omega
  refine ⟨ha, (h.run.lst he h.rsp h.df).regX (by decide) hN hk, ?_, ?_⟩
  · exact wordAt_of_bytesAt (x := BitVec.ofNat 64 gSpillLo) fun i hi ↦ by
      rw [List.length_map, List.length_range] at hi
      refine (hb i (show i < 16 by omega)).trans ?_
      interval_cases i <;> rfl
  · exact wordAt_of_bytesAt (x := BitVec.ofNat 64 gSpillHi) fun i hi ↦ by
      rw [List.length_map, List.length_range] at hi
      rw [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) from (BitVec.ofNat_add _ _).symm]
      refine (hb (8 + i) (show 8 + i < 16 by omega)).trans ?_
      interval_cases i <;> rfl

/-- The environment of a walk over the frame, the table and regions off the frame is well formed. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.arWf (he : LEntry c) (h : Base c lines bl sp pf pv σ 16 m) {rs : List (BitVec 64 × Nat)} (hrs : ∀ e ∈ rs, Reg1 c.dc m e) {ret : BitVec 64} : (arE m c rs ret).WFRo :=
  (h.run.lst he h.rsp h.df).wf (fun e he' ↦ (List.mem_cons.mp he').elim (fun e1 ↦ e1 ▸ (h.red he).2.1) (hrs e)) fun j hj ↦ by
    rw [List.length_cons] at hj
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem align_eval {env : Env} {r o n : Nat} {b : BitVec 64} {sz k : Nat} (hb : env.regions[r]? = some (b, sz)) (hn : n = 2 ^ k) (hk : k < 64) (h : (b + BitVec.ofNat 64 o).toNat % n = 0) :
    ((alignFactAt r o n).1.eval env).toNat < (alignFactAt r o n).2 := by
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 (n - 1))).toNat < 1
  rw [Env.base_eq hb, BitVec.ofInt_natCast]
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, ← hn, h]
  decide

/-- **The walk's start describes the machine.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.arMatch (he : LEntry c) (h : Base c lines bl sp pf pv σ 16 m) {rs : List (BitVec 64 × Nat)} {ss : List Nat} (hs : RegionsOk ss rs) (hl : ss.length = rs.length) {ret : BitVec 64}
    {kn : List (Reg64 × Sym)} (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (arE m c rs ret)) kn) {al : List (Sym × Nat × Int)}
    (hal : AllOf (fun p ↦ p.1.eval (arE m c rs ret) = (arE m c rs ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al) (vr : List RegMm)
    {vs : List (RegMm × List Sym)} (hv : AllOf (fun p ↦ VecOk (arE m c rs ret) p.2 (m.zmms.get512 p.1)) vs) : Match (arE m c rs ret) (arS ss kn al vr vs) m := by
  obtain ⟨ha, -, w1, w2⟩ := h.red he
  obtain ⟨l1, l2, -, -⟩ := he.l_ok
  unfold arS arE at *
  rw [hl]
  refine wS_match (rs := (addrOf redLbl, 16) :: rs) ⟨rfl, hs⟩ ⟨h.rsp, hk⟩ ⟨Env.base_eq (n := 16) rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ hal ⟨?_, ?_, trivial⟩ ?_
  · exact align_eval (o := 0) (k := 4) (b := c.l) (sz := 74480) rfl rfl (by decide) (by rw [BitVec.add_zero]; exact l1)
  · refine align_eval (o := 16) (k := 5) (b := c.l) (sz := 74480) rfl rfl (by decide) ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · exact align_eval (o := 0) (k := 4) (b := addrOf redLbl) (sz := 16) rfl rfl (by decide) (by rw [BitVec.add_zero]; exact ha)
  · intro i hi
    have := WordAt.byte w1 hi
    refine Eq.trans ?_ (this.trans ?_)
    · rw [Nat.zero_add]; rfl
    · rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul]; rfl
  · intro i hi
    have := WordAt.byte w2 hi
    refine Eq.trans ?_ (this.trans ?_)
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    · rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul]; rfl
  · induction vr with
    | nil => exact hv
    | cons x vr ih => exact ⟨vecOk_own x, ih⟩

end

/-! ## Reading a check -/

section
variable [Kraken.Labels] {c : LCall} {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}

theorem regIs_get {r : Reg64} {p : Sym → Bool} (h : regIs S r p = true) {env : Env} (hm : Match env S m') : ∃ v, p v = true ∧ reg m' r = v.eval env := by
  unfold regIs at h
  split at h
  · rename_i v hv; exact ⟨v, h, hm.regs _ _ hv⟩
  · cases h

theorem laneIs_get {r : RegMm} {j : Nat} {p : Sym → Bool} (h : laneIs S r j p = true) (hj : j < 8) {env : Env} (hm : Match env S m') :
    ∃ v, p v = true ∧ lane64 (m'.zmms.get512 r) j = v.eval env := by
  unfold laneIs at h
  split at h
  · rename_i v hv; exact ⟨_, h, hm.vregs _ _ hv j (show 64 * j < 512 by omega)⟩
  · cases h

theorem wordIs_get {o : Nat} {p : Sym → Bool} (h : wordIs S o p = true) (ho : o + 24 ≤ 74480) (hm : Match (arE m c rs ret) S m') :
    ∃ v, p v = true ∧ WordAt m'.dmem (lf c.m0 o) 8 (v.eval (arE m c rs ret)).toNat := by
  unfold wordIs at h
  split at h
  · rename_i v _ _
    rw [Bool.and_eq_true] at h
    refine ⟨v, h.2, ?_⟩
    rw [lf_eq]
    exact wordAt_of_bytesAt (hm.bytesAt_write (r := 0) (b := c.l) (sz := 74480) rfl (by omega) (wroteAt_get h.1))
  · cases h

/-- A word of the frame before the walk. -/
theorem fL_eval {o : Nat} {v : BitVec 64} (h : FW c.m0 m o v.toNat) : (fL o).eval (arE m c rs ret) = v :=
  eval_load64 (r := 0) (off := o + 16) (by
    have h' : WordAt m.dmem (lf c.m0 o) 8 _ := h
    rw [lf_eq] at h'
    exact h')

theorem fL_eval' {o v : Nat} (h : FW c.m0 m o v) : (fL o).eval (arE m c rs ret) = BitVec.ofNat 64 v :=
  eval_load (r := 0) (off := o + 16) (by
    have h' : WordAt m.dmem (lf c.m0 o) 8 _ := h
    rw [lf_eq] at h'
    exact h')

/-! ## Elements -/

omit [Kraken.Labels] in
theorem limbN_at (el : Nat → F192) (x k : Nat) (hk : k < 3) : limbN el (3 * x + k) = limb (el x) k := by
  unfold limbN
  rw [show (3 * x + k) / 3 = x by omega, show (3 * x + k) % 3 = k by omega]

theorem AtOk.append {env : Env} {el : Nat → F192} {l l' : List (Sym × List Nat)} (h : AtOk env el l) (h' : AtOk env el l') : AtOk env el (l ++ l') := fun p hp ↦
  (List.mem_append.mp hp).elim (h p) (h' p)

theorem AtOk.cons {env : Env} {el : Nat → F192} {p : Sym × List Nat} {l : List (Sym × List Nat)} (h : p.1.eval env = xorN (limbN el) p.2) (h' : AtOk env el l) : AtOk env el (p :: l) := fun q hq ↦
  (List.mem_cons.mp hq).elim (fun e ↦ e ▸ h) (h' q)

theorem AtOk.nil {env : Env} {el : Nat → F192} : AtOk env el [] := fun _ h ↦ absurd h List.not_mem_nil

omit [Kraken.Labels] in
theorem xorN_one (el : Nat → F192) (i : Nat) : xorN (limbN el) [i] = limbN el i := BitVec.xor_zero

omit [Kraken.Labels] in
theorem xorN_two (el : Nat → F192) (i j : Nat) : xorN (limbN el) [i, j] = limbN el i ^^^ limbN el j := by
  show limbN el i ^^^ (limbN el j ^^^ 0#64) = _
  rw [BitVec.xor_zero]

omit [Kraken.Labels] in
theorem lf8 (m0 : MachineData) (o : Nat) : lf m0 o + 8#64 = lf m0 (o + 8) := lf_add m0 o 8

theorem splL_ok {el : Nat → F192} {x lo hi : Nat} {y : E} (hy : el x = toF y) (h : SplitAt m.dmem (lf c.m0 lo) (lf c.m0 hi) y) : AtOk (arE m c rs ret) el (splL x lo hi) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [lf8] at h2
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · rw [fL_eval h1, xorN_one]; exact ((limbN_at el x 0 (by decide)).trans (by rw [hy]; rfl)).symm
  · rw [fL_eval h2, xorN_one, limbN_at el x 1 (by decide), hy]; rfl
  · rw [fL_eval h3, xorN_one, limbN_at el x 2 (by decide), hy]; rfl

theorem karL_ok {el : Nat → F192} {x lo mid cr : Nat} {y : E} (hy : el x = toF y) (h : KarAt m.dmem (lf c.m0 lo) (lf c.m0 mid) (lf c.m0 cr) y) : AtOk (arE m c rs ret) el (karL x lo mid cr) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [lf8] at h2 h4 h6
  have e0 : limbN el (3 * x) = (toF y).c0 := (limbN_at el x 0 (by decide)).trans (by rw [hy]; rfl)
  have e1 : limbN el (3 * x + 1) = (toF y).c1 := (limbN_at el x 1 (by decide)).trans (by rw [hy]; rfl)
  have e2 : limbN el (3 * x + 2) = (toF y).c2 := (limbN_at el x 2 (by decide)).trans (by rw [hy]; rfl)
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
  · rw [fL_eval h1, xorN_one, e0]
  · rw [fL_eval h2, xorN_one, e1]
  · rw [fL_eval h3, xorN_one, e2]
  · rw [fL_eval h4, xorN_two, e0, e1]
  · rw [fL_eval h5, xorN_two, e0, e2]
  · rw [fL_eval h6, xorN_two, e1, e2]

omit [Kraken.Labels] in
theorem toF_toE (z : F192) : toF z.toE = z := by cases z; rfl

/-- **The limbs written at the walk's end are the element.** -/
theorem splIs_get {el : Nat → F192} {at_ : List (Sym × List Nat)} {its : List It} {lo hi : Nat} (h : splIs S at_ its lo hi = true) (h1 : lo + 32 ≤ 74480) (h2 : hi + 24 ≤ 74480)
    (ha : AtOk (arE m c rs ret) el at_) (hm : Match (arE m c rs ret) S m') {y : E} (hy : (valE el its).toE = y) : SplitAt m'.dmem (lf c.m0 lo) (lf c.m0 hi) y := by
  simp only [splIs, Bool.and_eq_true] at h
  obtain ⟨⟨w0, w1⟩, w2⟩ := h
  have hz : toF y = valE el its := by rw [← hy, toF_toE]
  obtain ⟨v0, p0, w0⟩ := wordIs_get w0 (by omega) hm
  obtain ⟨v1, p1, w1⟩ := wordIs_get w1 (by omega) hm
  obtain ⟨v2, p2, w2⟩ := wordIs_get w2 (by omega) hm
  rw [isLimb_sound ha (by decide) p0] at w0
  rw [isLimb_sound ha (by decide) p1] at w1
  rw [isLimb_sound ha (by decide) p2] at w2
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]; exact w0
  · rw [hz, lf8]; exact w1
  · rw [hz]; exact w2

omit [Kraken.Labels] in
theorem word_kw {d : DataMem} {p v : BitVec 64} (h : WordAt d p 8 v.toNat) : KeccakF.WordAt d p v := fun i hi ↦ by
  have hi : i < 8 := by simpa using hi
  refine (WordAt.byte h hi).trans ?_
  simp only [List.getElem_map, List.getElem_range, NativeRustcX64.Sym.byteOf]
  rw [Nat.pow_mul]

omit [Kraken.Labels] in
/-- Three words in a row are an element. -/
theorem elem_of_split {d : DataMem} {m0 : MachineData} {o : Nat} {x : E} (h : SplitAt d (lf m0 o) (lf m0 (o + 16)) x) : ElemAt d (lf m0 o) x := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [← lf_add m0 o 16] at h3
  exact ⟨word_kw h1, word_kw h2, word_kw h3⟩

omit [Kraken.Labels] in
/-- `F192At`'s words, as `WordAt`. -/
theorem wordAt_of_kw {d : DataMem} {p v : BitVec 64} (h : KeccakF.WordAt d p v) : WordAt d p 8 v.toNat := wordAt_of_bytesAt h

omit [Kraken.Labels] in
/-- A zero byte as a word of one byte. -/
theorem zero_byte {d : DataMem} {p : BitVec 64} (h : d.get? p = some 0) : WordAt d p 1 0 := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, h]
    rfl
  · show ((List.range 1).map fun i ↦ ((d.get? (p + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum = 0
    rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, BitVec.add_zero, h]
    rfl

/-! ## Squares -/

theorem sqS_eval {env : Env} {x s : Sym} (h : Layer.RoundAdd.XorForm.check (sqS x) s = true) : s.eval env = square64 (x.eval env) := by
  rw [← Layer.RoundAdd.XorForm.eval_eq_of_check env h, sqS, sqRow_eval, spLo_eval, spHi_eval, ← ProverX64V3Clmul.Pool.GPowers.sqAsm_eq]

theorem sqS2_eval {env : Env} {x y s : Sym} (h : Layer.RoundAdd.XorForm.check (sqS2 x y) s = true) : s.eval env = square64 (x.eval env) ^^^ square64 (y.eval env) := by
  rw [← Layer.RoundAdd.XorForm.eval_eq_of_check env h, sqS2, sqRow_eval, ← sqAsm_xor]
  simp only [xo, Sym.eval, ProverAsm.Whir.X64.FoldRows.xor64, spLo_eval, spHi_eval]

omit [Kraken.Labels] in
/-- The square's limbs. -/
theorem sq_limbs (v : E) : (toF (v * v)).c0 = square64 (toF v).c0 ∧ (toF (v * v)).c1 = square64 (toF v).c2 ∧ (toF (v * v)).c2 = square64 (toF v).c1 ^^^ square64 (toF v).c2 :=
  ⟨lw0_sq v, lw1_sq v, lw2_sq v⟩

end

/-! ## Walks that write the frame alone -/

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

omit [Host] in
/-- The reduction's table in a vector register, for a walk's start. -/
theorem vecOk_lit [Kraken.Labels] {env : Env} {m : MachineData} {r : RegMm} (hr : ∀ j < 8, (Sym.vreg r j).eval env = lane64 (m.zmms.get512 r) j)
    (h : lane64 (m.zmms.get512 r) 0 = BitVec.ofNat 64 gSpillLo ∧ lane64 (m.zmms.get512 r) 1 = BitVec.ofNat 64 gSpillHi) : VecOk env (litR r).2 (m.zmms.get512 (litR r).1) := by
  intro j hj
  have hj : 64 * j < 512 := hj
  have : j < 8 := by omega
  interval_cases j
  · exact h.1
  · exact h.2
  all_goals exact (hr _ (by decide)).symm

/-- **A walk of the function that writes its frame alone**: every leaf is at one of `Ts`, with the run. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.walkF (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {st : MachineState} (h : Base c lines bl sp pf pv σ 16 st.data) {i : Nat} (hpc : st.pc = Host.addrOf (k + i))
    {cuts : List Nat} (j : Nat) {rs : List (BitVec 64 × Nat)} {ss : List Nat} {kn : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} {vr : List RegMm} {vs : List (RegMm × List Sym)} {Ts : List To}
    (hw : ∃ lv, run ProverProveLayer.code jumpTargets cuts i (arS ss kn al vr vs) = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true) (hl : ss.length = rs.length) (hT : Ts.all (fun T ↦ T.hp.isEmpty && okStop T.stop && retOk j T.stop) = true)
    (hs : RegionsOk ss rs) (hrs : ∀ e ∈ rs, Reg1 c.dc st.data e) (hk : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (arE st.data c rs (Host.addrOf (k + j)).toBitVec)) kn)
    (hal : AllOf (fun p ↦ p.1.eval (arE st.data c rs (Host.addrOf (k + j)).toBitVec) = (arE st.data c rs (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hv : AllOf (fun p ↦ VecOk (arE st.data c rs (Host.addrOf (k + j)).toBitVec) p.2 (st.data.zmms.get512 p.1)) vs) {R : MachineState → Prop}
    (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp pf pv σ (arE st.data c rs (Host.addrOf (k + j)).toBitVec) T st st' → Base c lines bl sp pf pv σ T.rsp st'.data →
      LSt c.dc T.rsp (Keep c σ st.data.dmem) ((0, 16) :: T.fr) st.data σ st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hT' := fun T h ↦ List.all_eq_true.mp hT T h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hT'
  have hH : ∀ T ∈ Ts, ∀ q, ¬T.Heap (arE st.data c rs (Host.addrOf (k + j)).toBitVec) q := fun T h q ⟨x, hx, _⟩ ↦ by
    rw [(hT' T h).1.1] at hx
    cases hx
  refine h.run.go hp he h.rsp h.df hpc (h.arWf he hrs) (h.arMatch he hs hl hk hal vr hv) hw (fun T h ↦ ?_) (fun T h q hq ↦ absurd hq (hH T h q)) fun T h' st' W ↦ cont T h' st' W (W.base he h fun q hq ↦ absurd hq (hH T h' q))
    (W.lst.sub fun q hq ↦ ⟨hq, id, hH T h' q⟩)
  obtain ⟨⟨-, h2⟩, h3⟩ := hT' T h
  cases e : T.stop with
  | «at» _ => trivial
  | call l i =>
    rw [e] at h3
    rw [show i = j from of_decide_eq_true h3]
    rfl
  | _ => rw [e] at h2; cases h2

/-- Registers that a walk keeps. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.kept {T : To} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {st st' : MachineState} (W : Went k c lines bl sp pf pv σ (arE st.data c rs ret) T st st') {r : Reg64}
    (h : (r, Sym.reg r) ∈ T.regs) : reg st'.data r = reg st.data r := W.regs _ h

end

end

#guard_axioms Base.arMatch
#guard_axioms Base.arWf
#guard_axioms splIs_get
#guard_axioms karL_ok

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
