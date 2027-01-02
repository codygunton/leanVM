module

public import ProverX64V3Clmul.Whir.JoinBytes.Edges
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# `Vec<u8>::from_iter` of the opening's tokens: what holds at the cuts

- `tk`, `old`: a token, and the blocks that the call still holds when `i` tokens are left. `done i`: the bytes of the tokens from `i` on, the last first; `part i j`: these of `i + 1` on, and `j` bytes of token `i`.
- `Ok'`: what the call finds. `Co`: the new vector and the blocks at a cut, which all cuts of the loop share. `Co.keep`: after a step.
- `F160` to `F194`: the cuts' facts, and `F160.good` to `F194.good` their regions.
-/

namespace ProverX64V3Clmul.Whir.JoinBytes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Statement.TranscriptTier (VecHdr)

set_option Elab.async false

@[expose] public section

/-- Token `i`. -/
def tk (a : Args) (i : Nat) : VecHdr × List UInt8 := a.toks.getD i (⟨0, 0⟩, [])

def blk (t : VecHdr × List UInt8) : BitVec 64 × Nat := (t.1.ptr, t.1.cap.toNat)

/-- The blocks of the tokens' vector and of the first `i` tokens. -/
def old (a : Args) (i : Nat) : List (BitVec 64 × Nat) := (a.buf.ptr, 24 * a.buf.cap.toNat) :: (a.toks.take i).map blk

def done (a : Args) (i : Nat) : List UInt8 := (a.toks.drop i).reverse.flatMap (·.2)
def part (a : Args) (i j : Nat) : List UInt8 := done a (i + 1) ++ (tk a i).2.take j

/-- The call: what it takes, the result's address and the iterator's. -/
structure Cx where
  a : Args
  r : BitVec 64
  it : BitVec 64

/-- The place of token `i`'s header. -/
def Cx.hd (v : Cx) (i : Nat) : BitVec 64 := v.a.buf.ptr + BitVec.ofNat 64 (24 * i)

/-- **What the call finds.** -/
structure Ok' [Kraken.Labels] (x : Fx) (v : Cx) : Prop where
  ok : Ok x
  F : x.F = 256
  gv : x.gv = old v.a v.a.toks.length
  gm : In x.Rd (gotAddr "malloc") 8
  gf : In x.Rd (gotAddr "free") 8
  res : In x.Wr v.r 24
  it : In x.Wr v.it 96
  n0 : 0 < v.a.toks.length
  len : v.a.toks.length ≤ v.a.buf.cap.toNat
  buf0 : v.a.buf.ptr ≠ 0
  toks : ∀ i < v.a.toks.length, (tk v.a i).1.ptr ≠ 0 ∧ 0 < (tk v.a i).2.length ∧ (tk v.a i).2.length ≤ (tk v.a i).1.cap.toNat ∧ (tk v.a i).1.cap.toNat < 2 ^ 63
  hdr : ∀ i < v.a.toks.length, WordAt x.m0.dmem (v.hd i) 8 (tk v.a i).1.cap.toNat ∧ WordAt x.m0.dmem (v.hd i + BitVec.ofNat 64 8) 8 (tk v.a i).1.ptr.toNat ∧
    WordAt x.m0.dmem (v.hd i + BitVec.ofNat 64 16) 8 (tk v.a i).2.length
  data : ∀ i < v.a.toks.length, BytesAt x.m0.dmem (tk v.a i).1.ptr (tk v.a i).2
  nd : (old v.a v.a.toks.length).Nodup
  few : v.a.bytes.length < 2 ^ 51

/-- **What the cuts of the loop share**: the new vector has the bytes `xs` in the block `p` of `c` bytes, and the blocks `Bs` of the call are as at the entry. -/
structure Co [Kraken.Labels] (x : Fx) (v : Cx) (Bs : List (BitVec 64 × Nat)) (p : BitVec 64) (c : Nat) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g5 : g 5 = v.r
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = v.a.buf.ptr
  g21 : g 21 = v.a.buf.cap
  g23 : g 23 = p
  g24 : g 24 = BitVec.ofNat 64 c
  g25 : g 25 = BitVec.ofNat 64 xs.length
  ne : ∀ y ∈ Bs, y ≠ (p, c)
  held : ∀ y ∈ Bs, ∀ q, InRange y.1 y.2 q → d.dmem.get? q = x.m0.dmem.get? q
  out : BytesAt d.dmem p xs
  le : xs.length ≤ c

structure F160 [Kraken.Labels] (x : Fx) (v : Cx) (i j : Nat) (p : BitVec 64) (c : Nat) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Co x v (old v.a (i + 1)) p c xs g d where
  hi : i < v.a.toks.length
  hj : j ≤ (tk v.a i).2.length
  g30 : g 30 = v.hd i
  g26 : g 26 = (tk v.a i).1.ptr
  g27 : g 27 = (tk v.a i).1.ptr + BitVec.ofNat 64 j
  g29 : g 29 = (tk v.a i).1.ptr + BitVec.ofNat 64 (tk v.a i).2.length
  g28 : g 28 = (tk v.a i).1.cap

/-- The byte `j` of token `i` is in a register. -/
structure F259 [Kraken.Labels] (x : Fx) (v : Cx) (i j : Nat) (p : BitVec 64) (c : Nat) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F160 x v i (j + 1) p c xs g d where
  g36 : byteOf (g 36) 0 = (tk v.a i).2.getD j 0
  lt : xs.length < c

structure F152 [Kraken.Labels] (x : Fx) (v : Cx) (i j : Nat) (p : BitVec 64) (c : Nat) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F259 x v i j p c xs g d where
  g37 : g 37 = p + BitVec.ofNat 64 xs.length

structure F175 [Kraken.Labels] (x : Fx) (v : Cx) (i : Nat) (p : BitVec 64) (c : Nat) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Co x v (old v.a i) p c xs g d where
  hi : i < v.a.toks.length
  g30 : g 30 = v.hd i
  g38 : g 38 = v.hd i - BitVec.ofNat 64 24

structure F178 [Kraken.Labels] (x : Fx) (v : Cx) (i : Nat) (p : BitVec 64) (c : Nat) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Co x v (old v.a (i + 1)) p c xs g d where
  hi : i < v.a.toks.length
  g38 : g 38 = v.hd i

structure F194 [Kraken.Labels] (x : Fx) (v : Cx) (p : BitVec 64) (c : Nat) (xs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Co x v (old v.a 0) p c xs g d where
  g30 : g 30 = v.a.buf.ptr

end

public section

/-! ## The tokens -/

section
variable {a : Args} {i j : Nat}

theorem tk_eq (h : i < a.toks.length) : tk a i = a.toks[i] := List.getD_eq_getElem _ _ h

theorem done_succ (h : i < a.toks.length) : done a i = done a (i + 1) ++ (tk a i).2 := by
  unfold done
  rw [List.drop_eq_getElem_cons h, List.reverse_cons, List.flatMap_append, tk_eq h]
  simp

theorem part_len (h : i < a.toks.length) : part a i (tk a i).2.length = done a i := by
  unfold part
  rw [List.take_length, done_succ h]

theorem part_zero : part a i 0 = done a (i + 1) := by simp [part]

theorem part_succ (h : j < (tk a i).2.length) : part a i (j + 1) = part a i j ++ [(tk a i).2.getD j 0] := by
  unfold part
  rw [List.append_assoc, List.getD_eq_getElem _ _ h, List.take_append_getElem h]

theorem done_zero : done a 0 = a.bytes := rfl

theorem done_le : (done a i).length ≤ a.bytes.length := by
  have : a.bytes = done a i ++ (a.toks.take i).reverse.flatMap (·.2) := by
    unfold Args.bytes done
    conv_lhs => rw [← List.take_append_drop i a.toks, List.reverse_append, List.flatMap_append]
  rw [this, List.length_append]
  omega

theorem part_le (h : i < a.toks.length) (hj : j ≤ (tk a i).2.length) : (part a i j).length + ((tk a i).2.length - j) ≤ a.bytes.length := by
  have h1 := congrArg List.length (done_succ h)
  have h2 := done_le (a := a) (i := i)
  unfold part
  rw [List.length_append] at h1 ⊢
  rw [List.length_take]
  omega

theorem old_succ (h : i < a.toks.length) : old a (i + 1) = old a i ++ [blk (tk a i)] := by
  unfold old
  rw [List.take_succ_eq_append_getElem h, List.map_append, tk_eq h]
  rfl

theorem old_sub {i' : Nat} (h : i ≤ i') : ∀ y ∈ old a i, y ∈ old a i' := fun y hy ↦ by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.map_subset _ (List.take_subset_take_left _ h) hy)

theorem buf_mem : (a.buf.ptr, 24 * a.buf.cap.toNat) ∈ old a i := List.mem_cons_self

theorem tk_mem (h : i < a.toks.length) : blk (tk a i) ∈ old a (i + 1) := by rw [old_succ h]; simp

end

section
variable [Kraken.Labels] {x : Fx} {v : Cx} {i j c c' : Nat} {p p' : BitVec 64} {xs : List UInt8} {g g' : Nat → BitVec 64} {d d' : MachineData} {Bs Bs' : List (BitVec 64 × Nat)}

/-- **After a step** that leaves the blocks as they are. -/
theorem Co.keep (h : Co x v Bs p c xs g d) (hB : ∀ y ∈ Bs', y ∈ Bs) (hs : ∀ y ∈ (p, c) :: Bs', ∀ q, InRange y.1 y.2 q → d'.dmem.get? q = d.dmem.get? q)
    (hg : g' 5 = g 5 ∧ g' 18 = g 18 ∧ g' 19 = g 19 ∧ g' 20 = g 20 ∧ g' 21 = g 21 ∧ g' 23 = g 23 ∧ g' 24 = g 24 ∧ g' 25 = g 25) : Co x v Bs' p c xs g' d' := by
  obtain ⟨e5, e18, e19, e20, e21, e23, e24, e25⟩ := hg
  exact ⟨e5.trans h.g5, e18.trans h.g18, e19.trans h.g19, e20.trans h.g20, e21.trans h.g21, e23.trans h.g23, e24.trans h.g24, e25.trans h.g25, fun y hy ↦ h.ne y (hB y hy),
    fun y hy q hq ↦ (hs y (List.mem_cons_of_mem _ hy) q hq).trans (h.held y (hB y hy) q hq),
    fun t ht ↦ (hs _ List.mem_cons_self _ (inRange_lt (by show t < c; have := h.le; omega))).trans (h.out t ht), h.le⟩

/-- A header's word, as at the entry. -/
theorem Co.hdr (hv : Ok' x v) (h : Co x v Bs p c xs g d) (hb : (v.a.buf.ptr, 24 * v.a.buf.cap.toNat) ∈ Bs) (hi : i < v.a.toks.length) {o n : Nat} (ho : o + 8 ≤ 24)
    (hw : WordAt x.m0.dmem (v.hd i + BitVec.ofNat 64 o) 8 n) : WordAt d.dmem (v.hd i + BitVec.ofNat 64 o) 8 n := by
  refine hw.of_agree fun t ht ↦ h.held _ hb _ ?_
  have := hv.len
  rw [Cx.hd, shift_add, shift_add]
  exact inRange_lt (by show 24 * i + (o + t) < 24 * v.a.buf.cap.toNat; omega)

/-- A region of the caller's that the function writes is apart from a block's part. -/
theorem wr_apart {new : List (BitVec 64 × Nat)} (hx : Ok x) (hp : Hp x new d) {a b : BitVec 64} {n k : Nat} (ha : In x.Wr a n) (hb : Bl new b k) : Apart a n b k := by
  obtain ⟨y, hy, hpt⟩ := hb
  refine ChunkWalk.apart_of ha.2.1 hpt.choose_spec.2.2 fun s hs t ht e ↦ ?_
  exact (hx.base_off (hp.byte hy (hpt.in_ ht)).2).1 (.inr (e ▸ ha.2.2 s hs))

/-- The regions of a cut without one of its own. -/
theorem Co.regs (hv : Ok' x v) (h : Co x v Bs p c xs g d) (hp : Hp x ((p, c) :: Bs) d) {i ret : Nat} {rb ow : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)}
    (h2 : AllOf (fun q ↦ Bl ((p, c) :: Bs) (g q.1) q.2) rb) (h3 : AllOf (fun q ↦ In x.Wr (g q.1) q.2 ∨ Bl ((p, c) :: Bs) (g q.1) q.2) ow)
    (h4 : ow.Pairwise fun q q' ↦ Apart (g q.1) q.2 (g q'.1) q'.2) (h5 : AllOf (fun q ↦ AllOf (fun q' ↦ Apart (g q.1) q.2 (g q'.1) q'.2) rb) ow) :
    Regs x (L.cut i [] rb ow regs words [] al ret) ((p, c) :: Bs) g :=
  (L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨by show In x.Rd (g 18) 8; rw [h.g18]; exact hv.gm, by show In x.Rd (g 19) 8; rw [h.g19]; exact hv.gf, trivial⟩ h2 h3 h4 h5

/-- An address in a token's block. -/
theorem tk_bound (hv : Ok' x v) (hp : Hp x ((p, c) :: old v.a (i + 1)) d) (hi : i < v.a.toks.length) : (tk v.a i).1.ptr.toNat + (tk v.a i).2.length < 2 ^ 64 := by
  have h1 := (hp.size (List.mem_cons_of_mem _ (tk_mem hi))).2.2.2
  have h2 := (hv.toks i hi).2.2.1
  simp only [blk] at h1
  omega

/-- The next byte's region. -/
theorem byte_bl (hv : Ok' x v) (hi : i < v.a.toks.length) (hj : j < (tk v.a i).2.length) : Bl ((p, c) :: old v.a (i + 1)) ((tk v.a i).1.ptr + BitVec.ofNat 64 j) 1 :=
  Bl.part (c := blk (tk v.a i)) (List.mem_cons_of_mem _ (tk_mem hi)) (by have := (hv.toks i hi).2.2.1; show j + 1 ≤ (tk v.a i).1.cap.toNat; omega) (by decide)

/-- A token's header's region. -/
theorem hd_bl (hv : Ok' x v) (hi : i < v.a.toks.length) (hb : (v.a.buf.ptr, 24 * v.a.buf.cap.toNat) ∈ Bs) : Bl ((p, c) :: Bs) (v.hd i) 24 :=
  Bl.part (c := (v.a.buf.ptr, 24 * v.a.buf.cap.toNat)) (List.mem_cons_of_mem _ hb) (by have := hv.len; show 24 * i + 24 ≤ 24 * v.a.buf.cap.toNat; omega) (by decide)

theorem alias0 {B : Cut2} {j r n : Nat} (hb : (B.regions g)[r]? = some (g j, n)) {k : Nat} [Host] : (Sym.var j).eval (B.envAt k g d) = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [show (B.envAt k g d).base r = g j from Env.base_eq hb]
  exact (BitVec.add_zero _).symm

/-! ## Values -/

theorem ev0 {E : Env} (a : Sym) : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = decide (a.eval E = 0) := by
  rw [ChunkWalk.ev_eq]
  show decide (BinOp.apply .and .W64 (a.eval E) (a.eval E) = 0#64) = _
  rw [ChunkWalk.and64, BitVec.and_self]
  rfl

omit [Kraken.Labels] in
theorem trunc_byte (y : BitVec 64) : byteOf (UnOp.apply .trunc .W8 y) 0 = byteOf y 0 := by
  unfold byteOf
  apply UInt8.toNat_inj.mp
  simp [UnOp.apply, low, ext]

/-- No carry from a sum with `0`. -/
theorem carry0 {E : Env} (a : Sym) : (SBool.cmp .addC .W64 (.lit 0) a).eval E = false := by
  show CmpOp.apply .addC .W64 (BitVec.ofNat 64 0) (a.eval E) = false
  have := (a.eval E).isLt
  simp [CmpOp.apply, low]
  rfl

/-- The distance of two addresses. -/
theorem sub_addr {E : Env} {a b : Sym} {q : BitVec 64} {m n : Nat} (ha : a.eval E = q + BitVec.ofNat 64 m) (hb : b.eval E = q + BitVec.ofNat 64 n) (h : n ≤ m) :
    (Sym.bin .sub .W64 a b).eval E = BitVec.ofNat 64 (m - n) := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  rw [ChunkWalk.sub64, ha, hb, show m = n + (m - n) by omega, ← shift_add, Nat.add_sub_cancel_left]
  generalize q + BitVec.ofNat 64 n = y
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- **The byte that a walk read.** -/
theorem read_byte {A : Cut2} {ret b : BitVec 64} {r : Nat} {u : UInt8} (hb : (A.regions g)[r]? = some (b, 1)) (h : d.dmem.get? b = some u) : byteOf ((byS r).eval (A.env g d ret)) 0 = u := by
  have e : (A.env g d ret).base r + BitVec.ofInt 64 ((0 : Nat) : Int) = b := by rw [Env.base_eq hb]; exact BitVec.add_zero b
  show byteOf (UnOp.apply (.zext .W8) .W32 ((A.env g d ret).load r 0 1)) 0 = u
  have h1 : ((A.env g d ret).load r 0 1).toNat = u.toNat := by
    have e0 : (A.env g d ret).base r + BitVec.ofNat 64 (0 + 0) = b := e
    simp only [Env.load, List.range_one, List.map_cons, List.map_nil, show (A.env g d ret).mem0 = d.dmem from rfl, e0, h, Option.getD_some]
    have hu := u.toNat_lt
    simp [Int.ofBytes]
  unfold byteOf
  apply UInt8.toNat_inj.mp
  simp [UnOp.apply, low, ext, h1]

/-- The byte that is there to read. -/
theorem token_byte (hv : Ok' x v) (h : Co x v (old v.a (i + 1)) p c xs g d) (hi : i < v.a.toks.length) (hj : j < (tk v.a i).2.length) :
    d.dmem.get? ((tk v.a i).1.ptr + BitVec.ofNat 64 j) = some ((tk v.a i).2.getD j 0) := by
  have := (hv.toks i hi).2.2.1
  refine (h.held _ (tk_mem hi) _ (inRange_lt (a := (tk v.a i).1.ptr) (by show j < (tk v.a i).1.cap.toNat; omega))).trans ((hv.data i hi j hj).trans ?_)
  rw [List.getD_eq_getElem _ _ hj]

omit [Kraken.Labels] in
/-- **The bytes after a push.** -/
theorem push_bytes {d d' : DataMem} {u : UInt8} (h : BytesAt d p xs) (hs : ∀ t < xs.length, d'.get? (p + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) (hu : d'.get? (p + BitVec.ofNat 64 xs.length) = some u) :
    BytesAt d' p (xs ++ [u]) := fun t ht ↦ by
  rw [List.length_append, List.length_singleton] at ht
  by_cases e : t < xs.length
  · rw [List.getElem_append_left e]
    exact (hs t e).trans (h t e)
  · obtain rfl : t = xs.length := by omega
    simpa using hu

end

/-! ## The cuts' regions -/

section
variable [Host] {x : Fx} {v : Cx} {i j c k : Nat} {p : BitVec 64} {xs : List UInt8} (hv : Ok' x v)
include hv

theorem F160.good : Good x k c160 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c xs) := fun _ _ h hp ↦ ⟨h.toCo.regs hv hp trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem F217.good (hj : j < (tk v.a i).2.length) : Good x k c217 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c xs) := fun g _ h hp ↦
  ⟨h.toCo.regs hv hp ⟨by show Bl _ (g 27) 1; rw [h.g27]; exact byte_bl hv h.hi hj, trivial⟩ trivial .nil trivial, aliasOk ⟨alias0 rfl, trivial⟩⟩

theorem F259.good : Good x k c259 ((p, c) :: old v.a (i + 1)) (F259 x v i j p c xs) := fun _ _ h hp ↦ ⟨h.toCo.regs hv hp trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem F152.good : Good x k c152 ((p, c) :: old v.a (i + 1)) (F152 x v i j p c xs) := fun g d h hp ↦
  ⟨h.toCo.regs hv hp trivial ⟨.inr (by show Bl _ (g 37) 1; rw [h.g37]; exact Bl.part (c := (p, c)) List.mem_cons_self (by have := h.lt; show xs.length + 1 ≤ c; omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨by
      show BinOp.apply .add .W64 (g 23) (g 25) = _
      rw [ChunkWalk.add64, show (c152.envAt k g d).base 3 = g 37 from Env.base_eq rfl, h.g23, h.g25, h.g37]
      exact (BitVec.add_zero _).symm, trivial⟩⟩

theorem F175.good : Good x k c175 ((p, c) :: old v.a i) (F175 x v i p c xs) := fun _ _ h hp ↦ ⟨h.toCo.regs hv hp trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem F178.good : Good x k c178 ((p, c) :: old v.a (i + 1)) (F178 x v i p c xs) := fun g _ h hp ↦
  ⟨h.toCo.regs hv hp ⟨by show Bl _ (g 38) 24; rw [h.g38]; exact hd_bl hv h.hi buf_mem, trivial⟩ trivial .nil trivial, aliasOk ⟨alias0 rfl, trivial⟩⟩

theorem F194.good : Good x k c194 ((p, c) :: old v.a 0) (F194 x v p c xs) := fun g _ h hp ↦
  ⟨h.toCo.regs hv hp trivial ⟨.inl (by show In x.Wr (g 5) 24; rw [h.g5]; exact hv.res), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨alias0 rfl, trivial⟩⟩

theorem F421.good : Good x k c421 [(p, c)] (Co x v [] p c xs) := fun g _ h hp ↦
  ⟨h.regs hv hp trivial ⟨.inl (by show In x.Wr (g 5) 24; rw [h.g5]; exact hv.res), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨alias0 rfl, trivial⟩⟩

end

end

end ProverX64V3Clmul.Whir.JoinBytes
