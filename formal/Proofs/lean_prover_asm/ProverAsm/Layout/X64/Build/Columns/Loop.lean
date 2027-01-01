module

public import ProverAsm.Layout.X64.Build.Columns.Copy
import Elf.X64.Sym.Cfg.Acc
import ProverAsm.Commit.X64.Arith
import ProverAsm.Heavy

/-!
# `Witness::columns` inlined into `cpu::prove_execution`: the loop over the placements

**`loop_run`**: from 4625 to 4661 the code writes one slice for each of the 210 columns (`sliceOf`): a slot of
`q_keccak`, the stack's words at the column's placement, or the empty slice at the address `8`. The bounds of `LoopMem`
keep it from the four panics of a slice out of range.
-/

namespace ProverAsm.Layout.X64.Columns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (WordAt)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- The slot of `q_keccak` that the code gives the column `i`. -/
def slotOf (i : Nat) : Option Nat :=
  if 73 ≤ i ∧ i < 87 then some (i - 23) else if 91 ≤ i ∧ i < 116 then some (i - 91) else none

/-- What the loop reads: the stack's address `q` and length `len`, the index `ix` of `q_keccak`, the logarithm `tau` of
a slot's length, and the placements, each its logarithm and its index. -/
structure LoopArgs where
  q : BitVec 64
  len : Nat
  ix : Nat
  tau : Nat
  pl : Nat → Option (Nat × Nat)

/-- **Column `i`'s slice**: its address and its length. -/
def sliceOf (a : LoopArgs) (i : Nat) : BitVec 64 × Nat :=
  match slotOf i with
  | some s => (a.q + BitVec.ofNat 64 ((a.ix + s * 2 ^ a.tau) * 8), 2 ^ a.tau)
  | none => match a.pl i with
    | none => (8, 0)
    | some (v, x) => (a.q + BitVec.ofNat 64 (x * 8), 2 ^ v)

/-- **The memory of the loop** at its start: the frame, the placements' 5040 bytes at `P` and the result's 3360 at `B`
are
data memory that does not wrap around, pairwise apart; the count of the columns is in the frame; each placement is in
the stack, and so is each slot. -/
structure LoopMem (a : LoopArgs) (P B : BitVec 64) (m : MachineData) : Prop where
  mem : CopyMem P B 210 m
  count : WordAt m.dmem (frameAt m 144) 8 210
  tag : ∀ i < 210, WordAt m.dmem (P + BitVec.ofNat 64 (24 * i)) 8 (if (a.pl i).isSome then 1 else 0)
  word : ∀ i < 210, ∀ v x, a.pl i = some (v, x) → WordAt m.dmem (P + BitVec.ofNat 64 (24 * i + 8)) 8 v ∧
    WordAt m.dmem (P + BitVec.ofNat 64 (24 * i + 16)) 8 x ∧ v < 64 ∧ x + 2 ^ v ≤ a.len
  slots : ∀ s < 64, a.ix + s * 2 ^ a.tau + 2 ^ a.tau ≤ a.len
  tau : a.tau < 64
  len : a.len < 2 ^ 61

/-- **The state before column `i`** (4625), and after the last one (4661). -/
structure LoopAt (a : LoopArgs) (P B : BitVec 64) (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  df : d.df = m.df
  rsp : rspOf d = rspOf m
  r8 : reg d .r8 = BitVec.ofNat 64 1
  r9 : reg d .r9 = a.q
  r10 : reg d .r10 = B + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8
  r11 : reg d .r11 = BitVec.ofNat 64 a.len
  r12 : reg d .r12 = BitVec.ofNat 64 a.tau
  r14 : reg d .r14 = P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16
  r15 : reg d .r15 = BitVec.ofNat 64 a.ix
  rbx : reg d .rbx = BitVec.ofNat 64 (2 ^ a.tau)
  rbp : reg d .rbp = BitVec.ofNat 64 i
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem fun q => B.toNat ≤ q.toNat ∧ q.toNat < B.toNat + 16 * i
  done : ∀ j < i, WordAt d.dmem (B + BitVec.ofNat 64 (16 * j)) 8 (sliceOf a j).1.toNat ∧
    WordAt d.dmem (B + BitVec.ofNat 64 (16 * j + 8)) 8 (sliceOf a j).2

/-! ## The values -/

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]
  simp [BinOp.apply]

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  rw [BitVec.ofNat_mul]
  simp [BinOp.apply]

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply]

theorem sub_toNat (x y : BitVec 64) :
    (BinOp.apply .sub .W64 x y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := by
  rw [← BitVec.toNat_sub]
  simp [BinOp.apply]

theorem shl_ofNat {a b : Nat} (hb : b < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * 2 ^ b) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 b) = b := by
    show ((BitVec.ofNat 64 b).setWidth 8).toNat &&& 63 = b
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem low_byte : ∀ v < 64, UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 v)) =
    BitVec.ofNat 64 v := by
  decide +kernel

/-- The test of a placement's tag. -/
theorem tag_byte : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 0)) (BitVec.ofNat 64 0) = true ∧
    CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false := by
  decide +kernel

/-- A slot's column, as the code computes it. -/
theorem wrap_sub {i K c : Nat} (hc : c ≤ i) (hK : K + c = 2 ^ 64) :
    BitVec.ofNat 64 (i + K) = BitVec.ofNat 64 (i - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section
variable [Host] {k : Nat} {a : LoopArgs} {P B : BitVec 64} {m d d' : MachineData} {i : Nat}

/-- The ghosts of a turn: region 1 is the column's placement, region 2 its slice. -/
def gT (d : MachineData) (P B : BitVec 64) (i : Nat) (j : Nat) : BitVec 64 :=
  gC d (P + BitVec.ofNat 64 (24 * i)) (B + BitVec.ofNat 64 (16 * i))
    (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d.dmem (P + BitVec.ofNat 64 (24 * i)) 8))
    (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d.dmem (P + BitVec.ofNat 64 (24 * i + 8)) 8))
    (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d.dmem (P + BitVec.ofNat 64 (24 * i + 16)) 8)) j

omit [Host] in
theorem addr_toNat {A : BitVec 64} {n o : Nat} (h : NoWrap A n) (ho : o < n) :
    (A + BitVec.ofNat 64 o).toNat = A.toNat + o := by
  unfold NoWrap at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The placements are as at the start. -/
theorem LoopAt.src (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i ≤ 210) {o : Nat} (ho : o < 5040) :
    d.dmem.get? (P + BitVec.ofNat 64 o) = m.dmem.get? (P + BitVec.ofNat 64 o) := h.same _ fun hq => by
  have h1 := addr_toNat hm.mem.srcNoWrap ho
  have h2 := hm.mem.outSrc
  unfold Apart at h2
  dsimp only at hq
  rw [h1] at hq
  omega

omit [Host] in
theorem LoopAt.srcWord (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i ≤ 210) {o v : Nat} (ho : o + 8 ≤ 5040)
    (hw : WordAt m.dmem (P + BitVec.ofNat 64 o) 8 v) : WordAt d.dmem (P + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.src hm hi (by omega)

theorem turn_regions : (cR.envAt k (gT d P B i) d).regions =
    [(rspOf d, 2888), (P + BitVec.ofNat 64 (24 * i), 24), (B + BitVec.ofNat 64 (16 * i), 16)] := rfl

theorem turn_wf (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210) :
    (cR.envAt k (gT d P B i) d).WFRo := by
  obtain ⟨n1, m1, n2, m2, n3, m3, a1, a2, a3⟩ := hm.mem
  have hP := addr_toNat n2 (o := 24 * i) (by omega)
  have hB := addr_toNat n3 (o := 16 * i) (by omega)
  unfold NoWrap at n1 n2 n3
  unfold Apart at a1 a2 a3
  have hc : (cR.envAt k (gT d P B i) d).roRegions = [1] := rfl
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hr hne hb hb' => ?_⟩
  · rw [turn_regions] at hb
    match r, hb with
    | 0, hb => cases hb; rw [h.rsp]; exact n1
    | 1, hb => cases hb; rw [hP]; omega
    | 2, hb => cases hb; rw [hB]; omega
    | _ + 3, hb => cases hb
  · rw [turn_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact fun j hj => h.kept _ (by rw [h.rsp]; exact m1 j hj)
    | 1, hb =>
      cases hb
      exact fun j hj => h.kept _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact m2 _ (by omega))
    | 2, hb =>
      cases hb
      exact fun j hj => h.kept _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact m3 _ (by omega))
    | _ + 3, hb => cases hb
  · rw [hc] at hr
    rw [turn_regions, h.rsp] at hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hP]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hB]; omega
    | 0, _ + 3, _, hb' => cases hb'
    | 1, _, _, _ => exact absurd (List.mem_singleton_self _) hr
    | 2, 0, hb, hb' => cases hb; cases hb'; rw [hB]; omega
    | 2, 1, hb, hb' => cases hb; cases hb'; rw [hB, hP]; omega
    | 2, 2, _, _ => exact absurd rfl hne
    | 2, _ + 3, _, hb' => cases hb'
    | _ + 3, _, hb, _ => cases hb

theorem turn_match (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210) :
    Match (cR.envAt k (gT d P B i) d) cR.S d := by
  have hsrc : ∀ o, o + 8 ≤ 5040 → ∀ j < 8, d.dmem.get? (P + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      some (byteOf (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d.dmem (P + BitVec.ofNat 64 o) 8)) j) := fun o ho j hj =>
    word_byte ⟨fun t ht => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.src hm (by omega) (by omega)]
      exact hm.mem.src _ (by omega), rfl⟩ hj
  refine Cut2.match_of (fun q hq => ?_) (fun q hq => ?_) (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
    (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
  · rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (BitVec.add_zero _).symm
      · exact h.r14
      · exact h.r10
      · exact h.r8
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
      exact (gC_reg r).symm
  · simp only [cR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · intro j (hj : j < 8)
      show d.dmem.get? (rspOf d + BitVec.ofNat 64 (144 + j)) = _
      have hw := word_byte hm.count hj
      rw [h.rsp, BitVec.ofNat_add, ← BitVec.add_assoc]
      refine (h.same _ fun hq => ?_).trans hw
      have h1 := addr_toNat hm.mem.frameNoWrap (o := 144 + j) (by omega)
      have h2 := hm.mem.outFrame
      unfold Apart at h2
      dsimp only at hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h1] at hq
      omega
    · intro j (hj : j < 8)
      show d.dmem.get? (P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (0 + j)) = _
      rw [Nat.zero_add]
      exact hsrc (24 * i) (by omega) j hj
    · intro j (hj : j < 8)
      show d.dmem.get? (P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 + j)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc P, ← BitVec.ofNat_add]
      exact hsrc (24 * i + 8) (by omega) j hj
    · intro j (hj : j < 8)
      show d.dmem.get? (P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (16 + j)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc P, ← BitVec.ofNat_add]
      exact hsrc (24 * i + 16) (by omega) j hj

/-- **A turn's end**, for the column's slice. -/
theorem turn_end (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210) {S : SState} {sa sl : Sym}
    (hS : turnOk S sa sl = true) (hM : Match (cR.envAt k (gT d P B i) d) S d')
    (ha : sa.eval (cR.envAt k (gT d P B i) d) = (sliceOf a i).1)
    (hl : sl.eval (cR.envAt k (gT d P B i) d) = BitVec.ofNat 64 (sliceOf a i).2) (hlt : (sliceOf a i).2 < 2 ^ 64) :
    LoopAt a P B m (i + 1) d' := by
  have hwf := turn_wf (k := k) h hm hi
  simp only [turnOk, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6, s7, s8, s9, s10⟩, hmem⟩ := hS
  have own : ∀ r : Reg64, S.reg r = some (.var r.idx) → reg d' r = reg d r := fun r hr =>
    (hM.regs _ _ hr).trans (gC_reg r)
  have hsame : SameOutside d.dmem d'.dmem fun q =>
      B.toNat + 16 * i ≤ q.toNat ∧ q.toNat < B.toNat + 16 * (i + 1) := by
    refine (hM.sameOutside_within hwf (lim := [(2, 0, 16)]) (by rw [writesWithin, hmem]; rfl)).mono fun q hq => ?_
    obtain ⟨p, hp, b, sz, hb, h8, h9⟩ := hq
    obtain rfl := List.mem_singleton.mp hp
    rw [turn_regions] at hb
    cases hb
    dsimp only at h8 h9
    have := addr_toNat hm.mem.outNoWrap (o := 16 * i) (by omega)
    omega
  have hget : ∀ j < 16, d'.dmem.get? (B + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) =
      some (byteOf (if j < 8 then (sliceOf a i).1 else BitVec.ofNat 64 (sliceOf a i).2) (j % 8)) := fun j hj => by
    have hx := hM.mem 2 (B + BitVec.ofNat 64 (16 * i)) 16 rfl j hj
    rw [hx, hmem]
    unfold memByte
    by_cases h8 : j < 8
    · rw [show findWrite 2 j [⟨2, 8, 8, sl⟩, ⟨2, 0, 8, sa⟩] = some (sa, j) by
        simp [findWrite, h8, show ¬ 8 ≤ j by omega]]
      show some (byteOf (sa.eval _) j) = _
      rw [ha, ite_eq_left h8, Nat.mod_eq_of_lt h8]
    · rw [show findWrite 2 j [⟨2, 8, 8, sl⟩, ⟨2, 0, 8, sa⟩] = some (sl, j - 8) by
        simp [findWrite, hj, show 8 ≤ j by omega]]
      show some (byteOf (sl.eval _) (j - 8)) = _
      rw [hl, ite_eq_right_of_eq_false _ _ (eq_false h8), show j % 8 = j - 8 by omega]
  have hold : ∀ {o v : Nat}, o + 8 ≤ 16 * i → WordAt d.dmem (B + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (B + BitVec.ofNat 64 o) 8 v := fun ho hw => hw.of_agree fun j hj => hsame _ fun hq => by
    dsimp only at hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr_toNat hm.mem.outNoWrap (by omega)] at hq
    omega
  refine ⟨hM.df.trans h.df, ((hM.regs _ _ s1).trans (BitVec.add_zero _)).trans h.rsp, hM.regs _ _ s2,
    (own _ s7).trans h.r9, (hM.regs _ _ s3).trans ?_, (own _ s8).trans h.r11, (own _ s9).trans h.r12,
    (hM.regs _ _ s4).trans ?_, (own _ s10).trans h.r15, (own _ s6).trans h.rbx, (hM.regs _ _ s5).trans ?_,
    fun q hq => hM.kept_ro hwf q (h.kept q hq), fun q hq => ?_, fun j hj => ?_⟩
  · show B + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 24 = _
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
  · show P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 40 = _
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
  · show BinOp.apply .add .W64 (gT d P B i Reg64.rbp.idx) (BitVec.ofNat 64 1) = _
    rw [show gT d P B i Reg64.rbp.idx = reg d .rbp from gC_reg .rbp, h.rbp, add_ofNat]
  · exact (hsame q fun hx => hq (by omega)).trans (h.same q fun hx => hq (by omega))
  · by_cases hji : j < i
    · exact ⟨hold (by omega) (h.done j hji).1, hold (by omega) (h.done j hji).2⟩
    · obtain rfl : j = i := by omega
      refine ⟨ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun t ht => ?_,
        ProverAsm.Runtime.wordAt_of_digits (by omega) fun t ht => ?_⟩
      · rw [hget t (by omega), ite_eq_left ht, Nat.mod_eq_of_lt ht, byteOf, Nat.pow_mul]
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc _ (BitVec.ofNat 64 8), ← BitVec.ofNat_add,
          hget (8 + t) (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          show (8 + t) % 8 = t by omega, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.pow_mul]

/-- The end of a turn. -/
abbrev TurnEnd (k : Nat) (a : LoopArgs) (P B : BitVec 64) (m : MachineData) (i : Nat) (st : MachineState) : Prop :=
  LoopAt a P B m (i + 1) st.data ∧ st.pc = Host.addrOf (k + if i + 1 = 210 then 4661 else 4625)

theorem turn_fin (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210) {S : SState} {sa sl : Sym}
    {st : MachineState} (hS : turnOk S sa sl = true) {r : BitVec 64 × Nat} (hr : sliceOf a i = r)
    (ha : sa.eval (cR.envAt k (gT d P B i) d) = r.1) (hl : sl.eval (cR.envAt k (gT d P B i) d) = BitVec.ofNat 64 r.2)
    (hlt : r.2 < 2 ^ 64) (hM : Match (cR.envAt k (gT d P B i) d) S st.data) {n : Nat}
    (hpc : st.pc = Host.addrOf (k + n))
    (hn : n = if i + 1 = 210 then 4661 else 4625) : Eventually (step1 Host.exe) (TurnEnd k a P B m i) st := by
  subst hr
  exact .done _ ⟨turn_end h hm hi hS hM ha hl hlt, by rw [hpc, hn]⟩

omit [Host] in
/-- The ghosts of the registers, and of the placement's tag. -/
theorem turn_ghosts (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210) :
    gT d P B i 1 = BitVec.ofNat 64 (2 ^ a.tau) ∧ gT d P B i 7 = BitVec.ofNat 64 i ∧ gT d P B i 9 = a.q ∧
      gT d P B i 11 = BitVec.ofNat 64 a.len ∧ gT d P B i 12 = BitVec.ofNat 64 a.tau ∧
      gT d P B i 15 = BitVec.ofNat 64 a.ix ∧
      gT d P B i 21 = BitVec.ofNat 64 (if (a.pl i).isSome then 1 else 0) :=
  ⟨(gC_reg .rbx).trans h.rbx, (gC_reg .rbp).trans h.rbp, (gC_reg .r9).trans h.r9, (gC_reg .r11).trans h.r11,
    (gC_reg .r12).trans h.r12, (gC_reg .r15).trans h.r15,
    congrArg (BitVec.ofNat 64) (h.srcWord hm (by omega) (by omega) (hm.tag i hi)).2⟩

omit [Host] in
theorem turns_ok : (turnOk wR.S2 (slotS 18446744073709551593) (.var 1) = true ∧
    turnOk wR.S3 (.lit 8) (.lit 0) = true) ∧ turnOk wR.S5 placeS lenS = true ∧
    turnOk wR.S9 (slotS 18446744073709551525) (.var 1) = true := by
  have h := wR_turn
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A slot's address. -/
theorem slot_eval (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210) {K c : Nat} (hc : c ≤ i)
    (hK : K + c = 2 ^ 64) : (slotS K).eval (cR.envAt k (gT d P B i) d) =
      a.q + BitVec.ofNat 64 ((a.ix + (i - c) * 2 ^ a.tau) * 8) := by
  obtain ⟨-, g7, g9, -, g12, g15, -⟩ := turn_ghosts h hm hi
  show BinOp.apply .add .W64 (gT d P B i 9) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gT d P B i 15)
    (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (gT d P B i 7) (BitVec.ofNat 64 _)) (gT d P B i 12)))
    (BitVec.ofNat 64 8)) = _
  rw [g7, g9, g12, g15, add_ofNat, wrap_sub hc hK, shl_ofNat hm.tau, add_ofNat, mul_ofNat, add64]

theorem env_vars (j : Nat) : (cR.envAt k (gT d P B i) d).vars j = gT d P B i j := rfl

/-- **A column at a slot of `q_keccak`**, 73 to 86. -/
theorem turn_slotA (hp : Placed code k) (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hA : 73 ≤ i ∧ i < 87) :
    Eventually (step1 Host.exe) (TurnEnd k a P B m i) ⟨d, Host.addrOf (k + 4625)⟩ := by
  have hi : i < 210 := by omega
  obtain ⟨g1, g7, -, g11, g12, g15, -⟩ := turn_ghosts h hm hi
  have ht := hm.tau
  have hlen := hm.len
  have hs := hm.slots (i - 23) (by omega)
  have hpos := Nat.two_pow_pos a.tau
  have e := wrap_sub (i := i) (K := 18446744073709551593) (c := 23) (by omega) (by decide)
  have hsl : sliceOf a i = (a.q + BitVec.ofNat 64 ((a.ix + (i - 23) * 2 ^ a.tau) * 8), 2 ^ a.tau) := by
    simp only [sliceOf, slotOf, ite_eq_left hA]
  have ha := slot_eval (k := k) h hm hi (K := 18446744073709551593) (c := 23) (by omega) (by decide)
  have hE := env_vars (k := k) (d := d) (P := P) (B := B) (i := i)
  refine walk_then hp wR (turn_wf (k := k) h hm hi)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl (turn_match h hm hi)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    intro st ⟨hM, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hE, g1, g7, g11, g12, g15, ult_toNat, eq_toNat, add_ofNat, e,
      shl_ofNat ht, sub_toNat, BitVec.toNat_ofNat, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true,
      Bool.and_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hc <;>
    first
      | exact absurd hc (by omega)
      | exact turn_fin h hm hi turns_ok.1.1 hsl ha g1 (Nat.pow_lt_pow_right (by decide) ht) hM hpc (by
          split <;> omega)

/-- **A column at a slot of `q_keccak`**, 91 to 115. -/
theorem turn_slotB (hp : Placed code k) (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hA : 91 ≤ i ∧ i < 116) :
    Eventually (step1 Host.exe) (TurnEnd k a P B m i) ⟨d, Host.addrOf (k + 4625)⟩ := by
  have hi : i < 210 := by omega
  obtain ⟨g1, g7, -, g11, g12, g15, -⟩ := turn_ghosts h hm hi
  have ht := hm.tau
  have hlen := hm.len
  have hs := hm.slots (i - 91) (by omega)
  have hpos := Nat.two_pow_pos a.tau
  have e := wrap_sub (i := i) (K := 18446744073709551525) (c := 91) (by omega) (by decide)
  have hsl : sliceOf a i = (a.q + BitVec.ofNat 64 ((a.ix + (i - 91) * 2 ^ a.tau) * 8), 2 ^ a.tau) := by
    simp only [sliceOf, slotOf, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (73 ≤ i ∧ i < 87) by omega)),
      ite_eq_left hA]
  have ha := slot_eval (k := k) h hm hi (K := 18446744073709551525) (c := 91) (by omega) (by decide)
  have hE := env_vars (k := k) (d := d) (P := P) (B := B) (i := i)
  refine walk_then hp wR (turn_wf (k := k) h hm hi)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl (turn_match h hm hi)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    intro st ⟨hM, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hE, g1, g7, g11, g12, g15, ult_toNat, eq_toNat, add_ofNat, e,
      shl_ofNat ht, sub_toNat, BitVec.toNat_ofNat, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true,
      Bool.and_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hc <;>
    first
      | exact absurd hc (by omega)
      | exact turn_fin h hm hi turns_ok.2.2 hsl ha g1 (Nat.pow_lt_pow_right (by decide) ht) hM hpc (by
          split <;> omega)

/-- **A column with no placement**, or at one. -/
theorem turn_place (hp : Placed code k) (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210)
    (hA : ¬ (73 ≤ i ∧ i < 87)) (hB : ¬ (91 ≤ i ∧ i < 116)) :
    Eventually (step1 Host.exe) (TurnEnd k a P B m i) ⟨d, Host.addrOf (k + 4625)⟩ := by
  obtain ⟨-, g7, g9, g11, -, -, g21⟩ := turn_ghosts h hm hi
  have hlen := hm.len
  have hE := env_vars (k := k) (d := d) (P := P) (B := B) (i := i)
  have hno : slotOf i = none := by
    simp only [slotOf, ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hB)]
  cases hpl : a.pl i with
  | none =>
    have g21 : gT d P B i 21 = BitVec.ofNat 64 0 := by rw [g21, hpl]; rfl
    have hsl : sliceOf a i = (8, 0) := by simp only [sliceOf, hno, hpl]
    refine walk_then hp wR (turn_wf (k := k) h hm hi)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl (turn_match h hm hi)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals
      intro st ⟨hM, hc, hpc⟩
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hE, g7, g21, tag_byte.1, ult_toNat,
        eq_toNat, add_ofNat, BitVec.toNat_ofNat, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true,
        Bool.and_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
        and_true, reduceCtorEq, and_false, false_and, true_and] at hc <;>
      first
        | exact absurd hc (by omega)
        | exact turn_fin h hm hi turns_ok.1.2 hsl rfl rfl (by decide) hM hpc (by split <;> omega)
  | some r =>
    obtain ⟨v, x⟩ := r
    obtain ⟨w1, w2, hv64, hle⟩ := hm.word i hi v x hpl
    have g21 : gT d P B i 21 = BitVec.ofNat 64 1 := by rw [g21, hpl]; rfl
    have g22 : gT d P B i 22 = BitVec.ofNat 64 v :=
      congrArg (BitVec.ofNat 64) (h.srcWord hm (by omega) (by omega) w1).2
    have g23 : gT d P B i 23 = BitVec.ofNat 64 x :=
      congrArg (BitVec.ofNat 64) (h.srcWord hm (by omega) (by omega) w2).2
    have hv0 := Nat.two_pow_pos v
    have hsl : sliceOf a i = (a.q + BitVec.ofNat 64 (x * 8), 2 ^ v) := by simp only [sliceOf, hno, hpl]
    have ha : placeS.eval (cR.envAt k (gT d P B i) d) = a.q + BitVec.ofNat 64 (x * 8) := by
      show BinOp.apply .add .W64 (gT d P B i 9) (BinOp.apply .mul .W64 (gT d P B i 23) (BitVec.ofNat 64 8)) = _
      rw [g9, g23, mul_ofNat, add64]
    have hl : lenS.eval (cR.envAt k (gT d P B i) d) = BitVec.ofNat 64 (2 ^ v) := by
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64
        (gT d P B i 22))) = _
      rw [g22, low_byte v hv64, shl_ofNat hv64, Nat.one_mul]
    refine walk_then hp wR (turn_wf (k := k) h hm hi)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl (turn_match h hm hi)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals
      intro st ⟨hM, hc, hpc⟩
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hE, g7, g11, g21, g22, g23, tag_byte.2,
        low_byte v hv64, shl_ofNat hv64, Nat.one_mul, sub_toNat, ult_toNat, eq_toNat, add_ofNat, BitVec.toNat_ofNat,
        Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff,
        Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, and_true, reduceCtorEq,
        and_false, false_and, true_and] at hc <;>
      first
        | exact absurd hc (by omega)
        | exact turn_fin h hm hi turns_ok.2.1 hsl ha hl (Nat.pow_lt_pow_right (by decide) hv64) hM hpc (by
            split <;> omega)

/-- **One column.** -/
theorem turn_run (hp : Placed code k) (h : LoopAt a P B m i d) (hm : LoopMem a P B m) (hi : i < 210) :
    Eventually (step1 Host.exe) (TurnEnd k a P B m i) ⟨d, Host.addrOf (k + 4625)⟩ := by
  by_cases hA : 73 ≤ i ∧ i < 87
  · exact turn_slotA hp h hm hA
  by_cases hB : 91 ≤ i ∧ i < 116
  · exact turn_slotB hp h hm hB
  exact turn_place hp h hm hi hA hB

/-- **The loop**, from column `i` on. -/
theorem loop_from (hp : Placed code k) (hm : LoopMem a P B m) : ∀ (n i : Nat) (d : MachineData), i + n = 210 → 0 < n →
    LoopAt a P B m i d → Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 4661) ∧
      LoopAt a P B m 210 st.data) ⟨d, Host.addrOf (k + 4625)⟩ := by
  intro n
  induction n with
  | zero => intro _ _ _ h0; omega
  | succ n ih =>
    intro i d hin _ h
    refine (turn_run hp h hm (by omega)).bindR fun st ⟨h1, hpc⟩ => ?_
    by_cases h0 : i + 1 = 210
    · rw [ite_eq_left h0] at hpc
      exact .done _ ⟨hpc, h0 ▸ h1⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hpc
      obtain ⟨d1, pc⟩ := st
      subst hpc
      exact ih (i + 1) d1 (by omega) (by omega) h1

/-- **The loop over the placements.** -/
theorem loop_run (hp : Placed code k) (hm : LoopMem a P B m) (h : LoopAt a P B m 0 d) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 4661) ∧ LoopAt a P B m 210 st.data)
      ⟨d, Host.addrOf (k + 4625)⟩ := loop_from hp hm 210 0 d rfl (by decide) h

end

end

#guard_axioms loop_run

end ProverAsm.Layout.X64.Columns
