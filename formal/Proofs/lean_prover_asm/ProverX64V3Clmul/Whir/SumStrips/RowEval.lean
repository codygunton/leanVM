module

public import ProverX64V3Clmul.Whir.SumStrips.Sum

/-!
# The sparse transform's second pass: a row's numbers

The code copies row `r` of the sum, `384` bytes, to its strip of `kept`: `memcpy` up to a multiple of `64`, lines of `64` bytes that it streams, and `memcpy`.

- `RowG`, `CopyG`: what the ghosts are in a row, and at its copies. `dstS_eval`, `headS_eval` and the others: the code's numbers.
- `rb`: the row's bytes. `new_byte`: they are the new elements'. `Cop`: the memory while a row is copied. `Rd`: between the rows. `Rd.next`: after the copy.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr add64 sub64 mul64 and64 or64 shl64 limb byte_toBytes byte_of_word)
open ProverX64V3Clmul.Whir.RunReplica (tw noOwn at_of sCut reg_sub)

@[expose] public section

/-- The first element of strip `s` in row `r` of `kept`. -/
abbrev el0 (r s : Nat) : Nat := 1024 * r + 16 * s
/-- Its place. -/
def dst (A : SumAt) (r s : Nat) : BitVec 64 := A.kept + BitVec.ofNat 64 (24 * el0 r s)
/-- Row `r` of the sum. -/
def src (b1 : BitVec 64 × Nat) (r : Nat) : BitVec 64 := b1.1 + BitVec.ofNat 64 (384 * r)
/-- The bytes up to a multiple of `64`. -/
def hd (a : BitVec 64) : Nat := (64 - a.toNat % 64) % 64
/-- The bytes that are streamed. -/
abbrev ln (h : Nat) : Nat := (384 - h) / 64 * 64

/-- **The ghosts of row `r`.** -/
structure RowG (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s r : Nat) (g : Nat → BitVec 64) : Prop extends Buf c b1 b2 g where
  g53 : g 53 = BitVec.ofNat 64 s
  ge : c.start ≤ s
  lt : s < c.stop
  hr : r < D.rows
  g62 : g 62 = BitVec.ofNat 64 r
  g63 : g 63 = src b1 r
  g64 : g 64 = BitVec.ofNat 64 ((D.rows - r) * 16)
  g65 : g 65 = BitVec.ofNat 64 (24 * r)
  g78 : g 78 = src b1 r + BitVec.ofNat 64 32

/-- **The ghosts at a row's copies.** -/
structure CopyG (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s r : Nat) (g : Nat → BitVec 64) : Prop extends RowG A D c b1 b2 s r g where
  g66 : g 66 = dst A r s
  g67 : g 67 = BitVec.ofNat 64 (hd (dst A r s))
  g68 : g 68 = BitVec.ofNat 64 (384 - hd (dst A r s))
  g69 : g 69 = BitVec.ofNat 64 (16 * s)

/-- **The bytes of row `r` of the sum.** -/
def rb (D : SumData) (s r i : Nat) : UInt8 := byteOf (sw D s (2 ^ D.R - 1) (48 * r + i / 8)) (i % 8)

/-- **The memory between the rows**: `r` rows of strip `s` are copied. -/
structure Rd (A : SumAt) (D : SumData) (c : Claim) (b1 : BitVec 64 × Nat) (s r : Nat) (d : DataMem) : Prop where
  done : Kd A D c s d
  sum : BW b1 (sw D s (2 ^ D.R - 1)) (48 * D.rows) d
  rows : ∀ r' < r, ∀ i < 384, d.get? (dst A r' s + BitVec.ofNat 64 i) = some (rb D s r' i)

/-- **The memory when `n` bytes of row `r` are copied**, from `d0`. -/
structure Cop (A : SumAt) (D : SumData) (m : MachineData) (S s r : Nat) (d0 : DataMem) (n : Nat) (d : DataMem) : Prop where
  off : ∀ q, ¬ scratchRet m S q → ¬ InRange (dst A r s) 384 q → d.get? q = d0.get? q
  copied : ∀ i < n, d.get? (dst A r s + BitVec.ofNat 64 i) = some (rb D s r i)

end

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d d0 : DataMem} {b1 b2 b : BitVec 64 × Nat} {s r : Nat}

/-! ## The numbers -/

theorem subNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.isLt
  rw [BitVec.toNat_sub]; omega

theorem and_m64 (v : BitVec 64) : (v &&& BitVec.ofNat 64 (2 ^ 64 - 64)).toNat = v.toNat / 64 * 64 := by
  have h : ∀ i : Fin 64, (BitVec.ofNat 64 (2 ^ 64 - 64)).getLsbD i.val = decide (6 ≤ i.val) := by decide +kernel
  have e : v &&& BitVec.ofNat 64 (2 ^ 64 - 64) = (v >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, h ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h5 : 6 ≤ i
    · simp [hi, h5, show ¬ i < 6 by omega, Nat.add_sub_cancel' h5]
    · simp [h5, show i < 6 by omega]
  have := v.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem hd_lt (a : BitVec 64) : hd a < 64 := Nat.mod_lt _ (by decide)

section
variable [Kraken.Labels] {env : Env}

/-- `gapS` and `gap2S`, and the smaller of them and the row's bytes. -/
theorem head_eval {ds rw : Sym} {a : BitVec 64} (h : ds.eval env = a) (hw : rw.eval env = BitVec.ofNat 64 384) (ha : a.toNat + 64 ≤ 2 ^ 64) :
    (Sym.ite (.cmp .ult .W64 rw (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) ds) (.lit (2 ^ 64 - 64))) ds)) rw
      (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) ds) (.lit (2 ^ 64 - 64))) ds)).eval env = BitVec.ofNat 64 (hd a) := by
  have e : (Sym.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) ds) (.lit (2 ^ 64 - 64))) ds).eval env = BitVec.ofNat 64 (hd a) := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 63) (ds.eval env)) (BitVec.ofNat 64 (2 ^ 64 - 64))) (ds.eval env) = _
    rw [h, sub64, and64, add64]
    have e1 : (BitVec.ofNat 64 63 + a).toNat = a.toNat + 63 := by rw [BitVec.toNat_add, toNat_ofNat_of (by decide)]; omega
    have e2 := and_m64 (BitVec.ofNat 64 63 + a)
    rw [e1] at e2
    have hl := hd_lt a
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, e2, toNat_ofNat_of (by omega)]
    unfold hd; omega
  have hl := hd_lt a
  show (if (SBool.cmp .ult .W64 _ _).eval env = true then _ else _) = _
  rw [ev_ult, hw, e, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), ite_eq_right (by simp; omega)]

theorem rowS_eval (h36 : env.vars 36 = BitVec.ofNat 64 16) : rowS.eval env = BitVec.ofNat 64 384 := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.vars 36) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.vars 36) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h36, mul64, mul64, add64]; decide

theorem tri_eval {q : Sym} {n : Nat} (h : q.eval env = BitVec.ofNat 64 n) : (dstS.tri q).eval env = BitVec.ofNat 64 (3 * n) := by
  show BinOp.apply .add .W64 (q.eval env) (BinOp.apply .mul .W64 (q.eval env) (BitVec.ofNat 64 2)) = _
  rw [h, mul64, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; omega

theorem mulS_eval {p q : Sym} {a b : Nat} (h1 : p.eval env = BitVec.ofNat 64 a) (h2 : q.eval env = BitVec.ofNat 64 b) : (Sym.bin .mul .W64 p q).eval env = BitVec.ofNat 64 (a * b) := by
  show BinOp.apply .mul .W64 (p.eval env) (q.eval env) = _
  rw [h1, h2, mul64, ← BitVec.ofNat_mul]

theorem dstS_eval (h36 : env.vars 36 = BitVec.ofNat 64 16) (h38 : env.vars 38 = A.kept) (h39 : env.vars 39 = BitVec.ofNat 64 1024) (h53 : env.vars 53 = BitVec.ofNat 64 s)
    (h62 : env.vars 62 = BitVec.ofNat 64 r) : dstS.eval env = dst A r s := by
  have e1 := mulS_eval (tri_eval (mulS_eval (p := .var 39) (q := .var 62) h39 h62)) (q := .lit 8) rfl
  have e2 := mulS_eval (tri_eval (mulS_eval (p := .var 36) (q := .var 53) h36 h53)) (q := .lit 8) rfl
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 38) ((Sym.bin .mul .W64 (dstS.tri (.bin .mul .W64 (.var 39) (.var 62))) (.lit 8)).eval env))
    ((Sym.bin .mul .W64 (dstS.tri (.bin .mul .W64 (.var 36) (.var 53))) (.lit 8)).eval env) = _
  rw [e1, e2, h38, add64, add64, add_ofNat_add]
  unfold dst el0; congr 2; omega

theorem shl3_eval {q : Sym} {n : Nat} (h : q.eval env = BitVec.ofNat 64 n) : (Sym.bin .shl .W64 q (.lit 3)).eval env = BitVec.ofNat 64 (8 * n) := by
  show BinOp.apply .shl .W64 (q.eval env) (BitVec.ofNat 64 3) = _
  rw [h, shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The strip's place, as the code computes it again. -/
theorem dst2_eval (h38 : env.vars 38 = A.kept) (h39 : env.vars 39 = BitVec.ofNat 64 1024) (h65 : env.vars 65 = BitVec.ofNat 64 (24 * r)) (h69 : env.vars 69 = BitVec.ofNat 64 (16 * s)) :
    (env.vars 38 + (dstS.tri (.bin .shl .W64 (.var 69) (.lit 3))).eval env) + (Sym.bin .mul .W64 (.var 39) (.var 65)).eval env = dst A r s := by
  have e1 := tri_eval (shl3_eval (q := .var 69) h69)
  have e2 := mulS_eval (p := .var 39) (q := .var 65) h39 h65
  rw [e1, e2, h38, add_ofNat_add]
  unfold dst el0; congr 2; omega

end

/-! ## The bytes -/

/-- **A row's bytes are the new elements'.** -/
theorem new_byte (f : D.Fit) (hr : r < D.rows) (hs : s < 64) {e o : Nat} (he : e < 16) (ho : o < 24) : (D.new (el0 r s + e)).toBytes.getD o 0 = rb D s r (24 * e + o) := by
  have e1 : SumData.strip (el0 r s + e) = s := by show (1024 * r + 16 * s + e) % 1024 / 16 = s; omega
  have e2 : (el0 r s + e) / 1024 * 16 + (el0 r s + e) % 16 = r * 16 + e := by show (1024 * r + 16 * s + e) / 1024 * 16 + (1024 * r + 16 * s + e) % 16 = _; omega
  rw [byte_toBytes _ ho]
  unfold SumData.new rb
  rw [e1, e2, ← sum_words f s _ (by omega)]
  unfold tw
  rw [show (48 * r + (24 * e + o) / 8) / 3 = r * 16 + e by omega, show (48 * r + (24 * e + o) / 8) % 3 = o / 8 by omega, show (24 * e + o) % 8 = o % 8 by omega]

section
variable [Kraken.Labels]

/-- **The place of a row's strip.** -/
theorem dst_in (h : Clm A D c m S) (hr : r < D.rows) (hs1 : c.start ≤ s) (hs2 : s < c.stop) : (dst A r s).toNat = A.kept.toNat + 24 * el0 r s ∧
    (dst A r s).toNat + 384 < 2 ^ 64 ∧ NoWrap (dst A r s) 384 ∧ ∀ q, InRange (dst A r s) 384 q → sumW A D c q := by
  have hk := h.inv.place.kept
  have hle := h.le
  have e : D.keep = D.rows * 1024 := rfl
  have hel : el0 r s + 16 ≤ D.keep := by show 1024 * r + 16 * s + 16 ≤ _; omega
  have e1 : (dst A r s).toNat = A.kept.toNat + 24 * el0 r s := toNat_off (n := 24 * D.keep) (by unfold NoWrap; omega) (by omega)
  have hN : NoWrap (dst A r s) 384 := by unfold NoWrap; omega
  refine ⟨e1, by omega, hN, fun q hq ↦ ?_⟩
  rw [inRange_iff hN] at hq
  have ex : (q - A.kept).toNat = q.toNat - A.kept.toNat := subNat (by omega)
  have hst : SumData.strip ((q - A.kept).toNat / 24) = s := by
    rw [ex]; show (q.toNat - A.kept.toNat) / 24 % 1024 / 16 = s
    have hel' : el0 r s = 1024 * r + 16 * s := rfl
    omega
  exact ⟨by rw [ex]; omega, by rw [hst]; exact hs1, by rw [hst]; exact hs2⟩

/-- Its bytes are the claim's own. -/
theorem dst_reg (h : Clm A D c m S) (hr : r < D.rows) (hs1 : c.start ≤ s) (hs2 : s < c.stop) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ 384) :
    Reg (CX A D c m S bs d).Own (dst A r s + BitVec.ofNat 64 o) n := by
  obtain ⟨-, -, hN, hW⟩ := dst_in h hr hs1 hs2
  exact reg_sub hN ho hn fun q hq ↦ .inl (hW q hq)

/-- **The row of the sum**, in its block. -/
theorem src_in (hsg : Sg A D c m S bs d) (hb : b1 ∈ bs) (hbn : b1.2 = 24 * El D) (hr : r < D.rows) : (src b1 r).toNat = b1.1.toNat + 384 * r ∧
    (src b1 r).toNat + 384 ≤ 2 ^ 64 ∧ NoWrap (src b1 r) 384 ∧ ∀ q, InRange (src b1 r) 384 q → InRange b1.1 b1.2 q := by
  have hN := (hsg.blk b1 hb).1
  have hN' : b1.1.toNat + b1.2 ≤ 2 ^ 64 := hN
  have e : El D = D.rows * 16 := rfl
  have e1 : (src b1 r).toNat = b1.1.toNat + 384 * r := toNat_off hN (by omega)
  have hN1 : NoWrap (src b1 r) 384 := by unfold NoWrap; omega
  refine ⟨e1, by omega, hN1, fun q hq ↦ ?_⟩
  rw [inRange_iff hN1] at hq
  rw [inRange_iff hN]; omega

theorem row_apart (h : Clm A D c m S) (hsg : Sg A D c m S bs d) (hb : b1 ∈ bs) (hbn : b1.2 = 24 * El D) (hr : r < D.rows) (hs1 : c.start ≤ s) (hs2 : s < c.stop) :
    Apart (dst A r s) 384 (src b1 r) 384 := by
  obtain ⟨-, -, hN, hW⟩ := dst_in h hr hs1 hs2
  obtain ⟨-, -, hN1, hB⟩ := src_in hsg hb hbn hr
  refine ChunkWalk.apart_of (by decide) (by decide) fun i hi j hj e ↦ ?_
  have a1 : InRange (dst A r s) 384 (dst A r s + BitVec.ofNat 64 i) := by rw [inRange_iff hN, toNat_off hN hi]; omega
  have a2 : InRange (src b1 r) 384 (src b1 r + BitVec.ofNat 64 j) := by rw [inRange_iff hN1, toNat_off hN1 hj]; omega
  exact ((hsg.blk b1 hb).2 _ (hB _ a2)).2.2.1 (e ▸ hW _ a1)

/-- **A byte of the sum's row**, in the memory of the copy. -/
theorem src_byte (h : Clm A D c m S) (hsg : Sg A D c m S bs d) (hb : b1 ∈ bs) (hbn : b1.2 = 24 * El D) (hr : r < D.rows) (hs1 : c.start ≤ s) (hs2 : s < c.stop)
    (hR : Rd A D c b1 s r d0) {n : Nat} {d' : DataMem} (hc : Cop A D m S s r d0 n d') {i : Nat} (hi : i < 384) :
    d'.get? (src b1 r + BitVec.ofNat 64 i) = some (rb D s r i) := by
  obtain ⟨e1, -, hN1, hB⟩ := src_in hsg hb hbn hr
  obtain ⟨-, -, hN, hW⟩ := dst_in h hr hs1 hs2
  have a2 : InRange (src b1 r) 384 (src b1 r + BitVec.ofNat 64 i) := by rw [inRange_iff hN1, toNat_off hN1 hi]; omega
  have hq := (hsg.blk b1 hb).2 _ (hB _ a2)
  rw [hc.off _ hq.2.2.2 fun h ↦ hq.2.2.1 (hW _ h)]
  have := byte_of_word (hR.sum (48 * r + i / 8) (by omega)) rfl (Nat.mod_lt i (show 0 < 8 by decide))
  rw [add_ofNat_add] at this
  unfold src rb
  rw [add_ofNat_add, show 384 * r + i = 8 * (48 * r + i / 8) + i % 8 by omega]
  exact this

/-- **After a row's copy.** -/
theorem Rd.next (h : Clm A D c m S) (hsg : Sg A D c m S bs d) (hb : b1 ∈ bs) (hbn : b1.2 = 24 * El D) (hr : r < D.rows) (hs1 : c.start ≤ s) (hs2 : s < c.stop)
    (hR : Rd A D c b1 s r d0) {d' : DataMem} (hc : Cop A D m S s r d0 384 d') : Rd A D c b1 s (r + 1) d' := by
  have hk := h.inv.place.kept
  have hle := h.le
  have e : D.keep = D.rows * 1024 := rfl
  have eE : El D = D.rows * 16 := rfl
  obtain ⟨d1, -, hN, hW⟩ := dst_in h hr hs1 hs2
  have hkN : NoWrap A.kept (24 * D.keep) := by unfold NoWrap; omega
  -- a byte of an element of a strip that is not this row's
  have keep : ∀ x < 24 * D.keep, (c.start ≤ SumData.strip (x / 24) ∧ SumData.strip (x / 24) < c.stop) → ¬ (24 * el0 r s ≤ x ∧ x < 24 * el0 r s + 384) →
      d'.get? (A.kept + BitVec.ofNat 64 x) = d0.get? (A.kept + BitVec.ofNat 64 x) := fun x hx hst hn ↦ by
    have ex := toNat_off hkN hx
    refine hc.off _ (fun hsc ↦ (h.fix_stk hsc).2 ?_) fun hi ↦ hn ?_
    · have e2 : (A.kept + BitVec.ofNat 64 x - A.kept).toNat = x := by rw [subNat (by omega)]; omega
      exact ⟨by rw [e2]; exact hx, by rw [e2]; exact hst.1, by rw [e2]; exact hst.2⟩
    · rw [inRange_iff hN] at hi; omega
  refine ⟨fun u hu h1 h2 o ho ↦ ?_, hR.sum.keep (hsg.blk b1 hb).1 (by omega) fun q hq ↦ ?_, fun r' hr' i hi ↦ ?_⟩
  · have e1 : (24 * u + o) / 24 = u := by omega
    rw [keep _ (by omega) (by rw [e1]; exact ⟨h1, by omega⟩) fun hx ↦ ?_]
    · exact hR.done u hu h1 h2 o ho
    · have h2 : u % 1024 / 16 < s := h2
      have hx : 24 * (1024 * r + 16 * s) ≤ 24 * u + o ∧ 24 * u + o < 24 * (1024 * r + 16 * s) + 384 := hx
      omega
  · have hq' := (hsg.blk b1 hb).2 q hq
    exact hc.off q hq'.2.2.2 fun h ↦ hq'.2.2.1 (hW q h)
  · by_cases hlt : r' < r
    · have e1 : dst A r' s + BitVec.ofNat 64 i = A.kept + BitVec.ofNat 64 (24 * el0 r' s + i) := add_ofNat_add ..
      have e2 : el0 r' s = 1024 * r' + 16 * s := rfl
      have e3 : el0 r s = 1024 * r + 16 * s := rfl
      have e4 : SumData.strip ((24 * el0 r' s + i) / 24) = s := by show (24 * el0 r' s + i) / 24 % 1024 / 16 = s; omega
      have := hR.rows r' hlt i hi
      rw [e1] at this ⊢
      rw [keep _ (by omega) (by rw [e4]; exact ⟨hs1, hs2⟩) (by omega), this]
    · obtain rfl : r' = r := by omega
      exact hc.copied i hi

/-- **Between the rows, when the stack changes.** -/
theorem Rd.stk (h : Clm A D c m S) (hsg : Sg A D c m S bs d) (hb : b1 ∈ bs) (hbn : b1.2 = 24 * El D) (hs2 : s < c.stop) {d1 d2 : DataMem} {r : Nat} (hR : Rd A D c b1 s r d1)
    (hr : r ≤ D.rows) (hs1 : c.start ≤ s) (e : ∀ q, ¬ scratchRet m S q → d2.get? q = d1.get? q) : Rd A D c b1 s r d2 := by
  have eE : El D = D.rows * 16 := rfl
  refine ⟨h.keep hR.done (Nat.le_of_lt hs2) fun q hq ↦ e q fun hsc ↦ (h.fix_stk hsc).2 hq, hR.sum.keep (hsg.blk b1 hb).1 (by omega) fun q hq ↦ e q ((hsg.blk b1 hb).2 q hq).2.2.2,
    fun r' hr' i hi ↦ ?_⟩
  obtain ⟨-, -, hN, hW⟩ := dst_in h (show r' < D.rows by omega) hs1 hs2
  exact (e _ fun hsc ↦ (h.fix_stk hsc).2 (hW _ (by rw [inRange_iff hN, toNat_off hN hi]; omega))).trans (hR.rows r' hr' i hi)

/-- **After the last row the strip is done.** -/
theorem Rd.last (h : Clm A D c m S) (hs2 : s < c.stop) {d' : DataMem} (hR : Rd A D c b1 s D.rows d') : Kd A D c (s + 1) d' := fun u hu h1 h2 o ho ↦ by
  by_cases hs : SumData.strip u < s
  · exact hR.done u hu h1 hs o ho
  have hs' : u % 1024 / 16 = s := by have h2 : u % 1024 / 16 < s + 1 := h2; have hs : ¬ u % 1024 / 16 < s := hs; omega
  have e : D.keep = D.rows * 1024 := rfl
  have hr : u / 1024 < D.rows := by omega
  have eu : u = el0 (u / 1024) s + u % 16 := by show u = 1024 * (u / 1024) + 16 * s + u % 16; omega
  have hle := h.le
  have := hR.rows (u / 1024) hr (24 * (u % 16) + o) (by omega)
  rw [← new_byte h.inv.fit hr (by omega) (Nat.mod_lt u (show 0 < 16 by decide)) ho, ← eu] at this
  rw [← this]
  show _ = d'.get? (A.kept + BitVec.ofNat 64 (24 * el0 (u / 1024) s) + BitVec.ofNat 64 (24 * (u % 16) + o))
  rw [add_ofNat_add]; congr 3; omega

end

end

end ProverX64V3Clmul.Whir.SumStrips
