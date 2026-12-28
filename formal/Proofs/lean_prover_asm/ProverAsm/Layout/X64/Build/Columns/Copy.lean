module

public import ProverAsm.Layout.X64.Build.Columns.Walks
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym.Cfg.Frame
import ProverAsm.Heavy

/-!
# `Witness::columns` inlined into `cpu::prove_execution`: the two copies

**`copies_run`**: from 4661 to 4831 the code writes the slices of `KECCAK`'s 25 output words and 17 input words over the
result's columns from 116 and from 152. It writes nothing else (`Copied`), and calls nothing.
-/

namespace ProverAsm.Layout.X64.Columns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (WordAt)
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- The ghosts of a cut in `d`: the registers, the regions' bases `V` and `B`, and three words. -/
def gC (d : MachineData) (V B x y z : BitVec 64) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG d 0 j else
  match j with
  | 18 => rspOf d
  | 19 => V
  | 20 => B
  | 21 => x
  | 22 => y
  | 23 => z
  | _ => 0

/-- **The memory of a copy**: the frame, the `n` headers at `V` and the result's 3360 bytes at `B` are data memory that
does not wrap around, and pairwise apart. -/
structure CopyMem (V B : BitVec 64) (n : Nat) (d : MachineData) : Prop where
  frameNoWrap : NoWrap (rspOf d) 2888
  frame : Mapped d.dmem (rspOf d) 2888
  srcNoWrap : NoWrap V (24 * n)
  src : Mapped d.dmem V (24 * n)
  outNoWrap : NoWrap B 3360
  out : Mapped d.dmem B 3360
  srcFrame : Apart V (24 * n) (rspOf d) 2888
  outFrame : Apart B 3360 (rspOf d) 2888
  outSrc : Apart B 3360 V (24 * n)

/-- **What a copy of `n` words does**, from `m` to `d`: the slices from byte `lo` of the result are the address and the
length of the `Vec`s at `V`, and all other memory is as it was. -/
structure Copied (V B : BitVec 64) (lo n : Nat) (x : BitVec 64) (m d : MachineData) : Prop where
  df : d.df = m.df
  rsp : rspOf d = rspOf m
  r12 : reg d .r12 = B
  r14 : reg d .r14 = x
  r15 : reg d .r15 = frameAt m 1264
  rbx : reg d .rbx = BitVec.ofNat 64 2305843009213693951
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem fun q => B.toNat + lo ≤ q.toNat ∧ q.toNat < B.toNat + (lo + 16 * n)
  bytes : ∀ i < 16 * n, d.dmem.get? (B + BitVec.ofNat 64 (lo + i)) =
    m.dmem.get? (V + BitVec.ofNat 64 (24 * (i / 16) + 8 + i % 16))

/-- A word's bytes. -/
theorem word_byte {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i) := by
  have hv : v < 2 ^ 64 := by
    have := ProverAsm.Runtime.wordOf_lt_pow d a 8
    rw [h.2] at this
    exact Nat.lt_of_lt_of_le this (by decide)
  have h256 : 2 ^ (8 * i) = 256 ^ i := Nat.pow_mul 2 8 i
  rw [h.byte hi]
  show some (UInt8.ofNat _) = some (UInt8.ofNat _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, h256]

/-- **`bzhi` at a count whose low byte is `61`** cuts a value to 61 bits. -/
theorem bz61 (x y : BitVec 64) :
    BinOp.apply .bzhi .W64 x (BinOp.apply .merge .W8 y (BitVec.ofNat 64 61)) = BitVec.ofNat 64 (x.toNat % 2 ^ 61) := by
  have hlow : ∀ z : BitVec 8, low .W8 (y.replaceLow z) = z := fun z => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi8 : i < 8 := hi
    simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
    change (decide (i < 8) && (decide (i < 64) && ((y.drop 8) ++ z).getLsbD i)) = _
    rw [BitVec.getLsbD_append]
    simp [hi8, show i < 64 by omega]
  show ext .W64 (((low .W64 x).setWidth (low .W8 (y.replaceLow (low .W8 (BitVec.ofNat 64 61)))).toNat).setWidth 64) = _
  rw [hlow, show (low .W8 (BitVec.ofNat 64 61)).toNat = 61 from rfl, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- A word is its two halves. -/
theorem halves (x : BitVec 64) : BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
    (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  have h1 : UnOp.apply .trunc .W32 x = (x.setWidth 32).setWidth 64 := rfl
  have h2 : BinOp.apply .shr .W64 x (BitVec.ofNat 64 32) = x >>> 32 := by
    show ext .W64 ((low .W64 x).ushiftRight 32) = _
    rw [low_W64, ext_W64]
    rfl
  have h3 : ∀ y, BinOp.apply .shl .W64 y (BitVec.ofNat 64 32) = y <<< 32 := fun y => by
    show ext .W64 (low .W64 y <<< 32) = _
    rw [low_W64, ext_W64]
  have h4 : ∀ a b, BinOp.apply .or .W64 a b = a ||| b := fun a b => by
    show ext .W64 (low .W64 a ||| low .W64 b) = _
    rw [low_W64, low_W64, ext_W64]
  rw [h4, h3, h2, h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

theorem whole_eval [Kraken.Labels] (env : Env) (s : Sym) : (whole s).eval env = s.eval env := by
  unfold whole
  split
  · split
    · rename_i h
      subst h
      exact (halves _).symm
    · rfl
  · rfl

section
variable [Host] {k : Nat} {V B x y z : BitVec 64} {n : Nat} {d d' : MachineData}

omit [Host] in
theorem gC_reg (r : Reg64) : gC d V B x y z r.idx = reg d r := by
  unfold gC
  rw [ite_eq_left (by cases r <;> decide)]
  exact fixedG_reg d 0 r

/-- The regions of a copy's cut. -/
theorem copy_wf (h : CopyMem V B n d) {c : Cut2} (hr : c.rs = [(18, 2888), (19, 24 * n), (20, 3360)])
    (hro : c.ro = [1]) :
    (c.envAt k (gC d V B x y z) d).WFRo := by
  obtain ⟨n1, m1, n2, m2, n3, m3, a1, a2, a3⟩ := h
  have he : (c.envAt k (gC d V B x y z) d).regions = [(rspOf d, 2888), (V, 24 * n), (B, 3360)] := by
    show c.rs.map _ = _
    rw [hr]
    rfl
  have hc : (c.envAt k (gC d V B x y z) d).roRegions = [1] := hro
  unfold NoWrap at n1 n2 n3
  unfold Apart at a1 a2 a3
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hr hne hb hb' => ?_⟩
  · rw [he] at hb
    match r, hb with
    | 0, hb => cases hb; exact n1
    | 1, hb => cases hb; exact n2
    | 2, hb => cases hb; exact n3
    | _ + 3, hb => cases hb
  · rw [he] at hb
    match r, hb with
    | 0, hb => cases hb; exact m1
    | 1, hb => cases hb; exact m2
    | 2, hb => cases hb; exact m3
    | _ + 3, hb => cases hb
  · rw [hc] at hr
    rw [he] at hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, _ + 3, _, hb' => cases hb'
    | 1, _, _, _ => exact absurd (List.mem_singleton_self _) hr
    | 2, 0, hb, hb' => cases hb; cases hb'; omega
    | 2, 1, hb, hb' => cases hb; cases hb'; omega
    | 2, 2, _, _ => exact absurd rfl hne
    | 2, _ + 3, _, hb' => cases hb'
    | _ + 3, _, hb, _ => cases hb

/-- **The end of a copy.** -/
theorem copy_leaf (h : CopyMem V B n d) {c : Cut2} (hr : c.rs = [(18, 2888), (19, 24 * n), (20, 3360)])
    (hro : c.ro = [1]) {S : SState} {lo : Nat} (hlo : lo + 16 * n ≤ 3360) (hS : copyOk S lo n = true)
    (hm : Match (c.envAt k (gC d V B x y z) d) S d') : Copied V B lo n x d d' := by
  have hwf := copy_wf (k := k) (x := x) (y := y) (z := z) h hr hro
  have he : (c.envAt k (gC d V B x y z) d).regions = [(rspOf d, 2888), (V, 24 * n), (B, 3360)] := by
    show c.rs.map _ = _
    rw [hr]
    rfl
  have b0 : (c.envAt k (gC d V B x y z) d).base 0 = rspOf d := by simp [Env.base, he]
  have b1 : (c.envAt k (gC d V B x y z) d).base 1 = V := by simp [Env.base, he]
  have b2 : (c.envAt k (gC d V B x y z) d).base 2 = B := by simp [Env.base, he]
  simp only [copyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hS
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hS
  have ptr : ∀ {r : Reg64} {i : Nat} {o : Nat} {b : BitVec 64}, S.reg r = some (.ptr i o) →
      (c.envAt k (gC d V B x y z) d).base i = b → reg d' r = b + BitVec.ofNat 64 o := fun hr hb => by
    refine (hm.regs _ _ hr).trans ?_
    show (c.envAt k (gC d V B x y z) d).base _ + BitVec.ofInt 64 _ = _
    rw [hb, BitVec.ofInt_natCast]
  refine ⟨hm.df, (ptr (o := 0) h1 b0).trans (BitVec.add_zero _), (ptr (o := 0) h2 b2).trans (BitVec.add_zero _),
    hm.regs _ _ h3, ptr (o := 1264) h4 b0, hm.regs _ _ h5, hm.kept_ro hwf,
    (hm.sameOutside_within hwf h6).mono fun q hq => ?_, fun i hi => ?_⟩
  · obtain ⟨p, hp, b, sz, hb, h8, h9⟩ := hq
    obtain rfl := List.mem_singleton.mp hp
    rw [he] at hb
    cases hb
    exact ⟨h8, h9⟩
  · have hb : (c.envAt k (gC d V B x y z) d).regions[2]? = some (B, 3360) := by rw [he]; rfl
    rw [hm.mem 2 B 3360 hb (lo + i) (by omega)]
    unfold memByte
    have h7' := h7 i hi
    rw [Option.map_eq_some_iff] at h7'
    obtain ⟨⟨v, t⟩, hf, hv⟩ := h7'
    obtain ⟨hv, rfl⟩ := Prod.mk.inj hv
    rw [hf]
    show some (byteOf (v.eval _) (i % 8)) = _
    rw [← whole_eval, hv]
    show some (byteOf ((c.envAt k (gC d V B x y z) d).load 1 _ 8) (i % 8)) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (Nat.le_refl _), b1,
      show 24 * (i / 16) + 8 + 8 * (i % 16 / 8) + i % 8 = 24 * (i / 16) + 8 + i % 16 by omega]
    have hs := h.src (24 * (i / 16) + 8 + i % 16) (by omega)
    show some ((d.dmem.get? _).getD 0) = _
    revert hs
    cases d.dmem.get? (V + BitVec.ofNat 64 (24 * (i / 16) + 8 + i % 16)) <;> simp

/-- **The state at a copy's second cut.** -/
theorem copy_mid (h : CopyMem V B n d) {c c2 : Cut2} (hr : c.rs = [(18, 2888), (19, 24 * n), (20, 3360)])
    (hro : c.ro = [1]) (hr2 : c2.rs = c.rs) {S : SState} {lo r : Nat} (hn : n - 1 < r) (h0 : 0 < n)
    (hr32 : r < 2 ^ 32) (hS : midOk S lo n r = true) (hm : Match (c.envAt k (gC d V B x y z) d) S d')
    (hregs : c2.regs = [(.rsp, .ptr 0 0), (.r12, .ptr 2 0), (.r14, .var 21), (.r15, .ptr 0 1264),
      (.rbx, .lit 2305843009213693951), (.rax, .ptr 1 0), (.rcx, .lit (3 * n)), (.rsi, .ptr 1 0),
      (.r8, .lit (2305843009213693951 + n)), (.r9, .lit (n - 1)), (.r10, .lit r), (.rdx, .lit (n - 1)),
      (.rdi, .ptr 2 lo)]) (hw : c2.words = [⟨0, 144, 8, .lit 210⟩]) (hv : c2.vregs = []) (hl : c2.labels = [])
    (ha : c2.aliases = []) (hb : c2.bounds = []) (h210 : WordAt d.dmem (frameAt d 144) 8 210) :
    CopyMem V B n d' ∧ rspOf d' = rspOf d ∧ d'.df = d.df ∧ (∀ q, d'.dmem.get? q = d.dmem.get? q) ∧
      Match (c2.envAt k (gC d' V B x y z) d') c2.S d' := by
  have hwf := copy_wf (k := k) (x := x) (y := y) (z := z) h hr hro
  have he : ∀ d, (c.envAt k (gC d V B x y z) d).regions = [(rspOf d, 2888), (V, 24 * n), (B, 3360)] := fun d => by
    show c.rs.map _ = _
    rw [hr]
    rfl
  have he2 : (c2.envAt k (gC d' V B x y z) d').regions = [(rspOf d', 2888), (V, 24 * n), (B, 3360)] := by
    show c2.rs.map _ = _
    rw [hr2, hr]
    rfl
  simp only [midOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hS
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hmem⟩ := hS
  have hq : ∀ q, d'.dmem.get? q = d.dmem.get? q := fun q => by
    refine (hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem])) q ?_
    rintro ⟨p, hp, _⟩
    cases hp
  have hsp : rspOf d' = rspOf d := by
    refine (hm.regs _ _ s1).trans ?_
    show (c.envAt k (gC d V B x y z) d).base 0 + BitVec.ofInt 64 0 = _
    simp [Env.base, he]
  have hbase : ∀ i, (c2.envAt k (gC d' V B x y z) d').base i = (c.envAt k (gC d V B x y z) d).base i := fun i => by
    unfold Env.base
    rw [he2, he, hsp]
  have hbz : (bzS (2305843009213693951 + n)).eval (c.envAt k (gC d V B x y z) d) = BitVec.ofNat 64 (n - 1) := by
    show BinOp.apply .bzhi .W64 (BitVec.ofNat 64 _) (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 61)) = _
    rw [bz61, BitVec.toNat_ofNat, show (2305843009213693951 + n) % 2 ^ 64 % 2 ^ 61 = n - 1 by omega]
  have hmin : (minS (bzS (2305843009213693951 + n)) r).eval (c.envAt k (gC d V B x y z) d) =
      BitVec.ofNat 64 (n - 1) := by
    show (if (!(CmpOp.apply .ult .W64 ((bzS _).eval _) (BitVec.ofNat 64 r))) then BitVec.ofNat 64 r else
      (bzS _).eval _) = _
    rw [hbz, show CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n - 1)) (BitVec.ofNat 64 r) = true by
      rw [show CmpOp.apply .ult .W64 _ _ = BitVec.ult (BitVec.ofNat 64 (n - 1)) (BitVec.ofNat 64 r) by
        simp [CmpOp.apply],
        BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega]
    rfl
  refine ⟨⟨by rw [hsp]; exact h.frameNoWrap, fun i hi => by rw [hsp, hq]; exact h.frame i hi, h.srcNoWrap,
    fun i hi => by rw [hq]; exact h.src i hi, h.outNoWrap, fun i hi => by rw [hq]; exact h.out i hi,
    by rw [hsp]; exact h.srcFrame, by rw [hsp]; exact h.outFrame, h.outSrc⟩, hsp, hm.df, hq, ?_⟩
  have ptr : ∀ {q : Reg64 × Sym} {i : Nat} {o : Int}, q.2 = .ptr i o → S.reg q.1 = some (.ptr i o) →
      reg d' q.1 = q.2.eval (c2.envAt k (gC d' V B x y z) d') := fun hq' hs => by
    rw [hq']
    refine (hm.regs _ _ hs).trans ?_
    show (c.envAt k (gC d V B x y z) d).base _ + _ = (c2.envAt k (gC d' V B x y z) d').base _ + _
    rw [hbase]
  refine Cut2.match_of (fun q hq' => ?_) (fun q hq' => ?_) (by rw [hl]; exact fun _ h => by cases h)
    (by rw [ha]; exact fun _ h => by cases h) (by rw [hv]; exact fun _ h => by cases h)
    (by rw [hb]; exact fun _ h => by cases h)
  · rw [hregs] at hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ptr rfl s1
    · exact ptr rfl s2
    · exact hm.regs _ _ s3
    · exact ptr rfl s4
    · exact hm.regs _ _ s5
    · exact ptr rfl s6
    · exact hm.regs _ _ s7
    · exact ptr rfl s8
    · exact hm.regs _ _ s9
    · exact (hm.regs _ _ s10).trans hmin
    · exact hm.regs _ _ s11
    · exact (hm.regs _ _ s12).trans hbz
    · exact ptr rfl s13
  · rw [hw] at hq'
    obtain rfl := List.mem_singleton.mp hq'
    intro i hi
    have h0' : (c2.envAt k (gC d' V B x y z) d').base 0 = rspOf d := by
      rw [hbase]
      simp [Env.base, he]
    show d'.dmem.get? ((c2.envAt k (gC d' V B x y z) d').base 0 + BitVec.ofNat 64 (144 + i)) = _
    rw [h0', hq, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact word_byte h210 hi

/-- **The frame's words that the copies read**: the result's address and the count of the columns, the word at
`224(%rsp)`, and the two `Vec`s of `KECCAK`'s virtual columns. -/
structure CopyWords (V1 V2 B x : BitVec 64) (d : MachineData) : Prop where
  out : WordAt d.dmem (frameAt d 120) 8 B.toNat
  count : WordAt d.dmem (frameAt d 144) 8 210
  keep : WordAt d.dmem (frameAt d 224) 8 x.toNat
  outPtr : WordAt d.dmem (frameAt d 1856) 8 V1.toNat
  outLen : WordAt d.dmem (frameAt d 1864) 8 25
  inPtr : WordAt d.dmem (frameAt d 1880) 8 V2.toNat
  inLen : WordAt d.dmem (frameAt d 1888) 8 17

/-- A known word of the frame at a cut. -/
theorem frame_word {c : Cut2} (hr : c.rs = [(18, 2888), (19, 24 * n), (20, 3360)]) {o v : Nat} {s : Sym}
    (h : WordAt d.dmem (frameAt d o) 8 v) (hs : s.eval (c.envAt k (gC d V B x y z) d) = BitVec.ofNat 64 v) :
    ∀ i < (⟨0, o, 8, s⟩ : Write).n, d.dmem.get? ((c.envAt k (gC d V B x y z) d).base 0 + BitVec.ofNat 64 (o + i)) =
      some (byteOf (s.eval (c.envAt k (gC d V B x y z) d)) i) := fun i hi => by
  have h0 : (c.envAt k (gC d V B x y z) d).base 0 = rspOf d := by
    show (((c.rs.map _)[0]?).map _).getD _ = _
    rw [hr]
    rfl
  rw [h0, hs, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact word_byte h hi

/-- An address, at its region. -/
theorem base_word {c : Cut2} (hr : c.rs = [(18, 2888), (19, 24 * n), (20, 3360)]) :
    (Sym.ptr 1 0).eval (c.envAt k (gC d V B x y z) d) = BitVec.ofNat 64 V.toNat ∧
      (Sym.ptr 2 0).eval (c.envAt k (gC d V B x y z) d) = BitVec.ofNat 64 B.toNat ∧
      (Sym.ptr 0 0).eval (c.envAt k (gC d V B x y z) d) = rspOf d := by
  have he : (c.envAt k (gC d V B x y z) d).regions = [(rspOf d, 2888), (V, 24 * n), (B, 3360)] := by
    show c.rs.map _ = _
    rw [hr]
    rfl
  refine ⟨?_, ?_, ?_⟩ <;> show Env.base _ _ + BitVec.ofInt 64 0 = _ <;> simp [Env.base, he]

/-- **The output words' copy.** -/
theorem copyO_run (hp : Placed code k) {V2 : BitVec 64} (h : CopyMem V B 25 d) (hw : CopyWords V V2 B x d) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 4748) ∧ Copied V B 1856 25 x d st.data)
      ⟨d, Host.addrOf (k + 4661)⟩ := by
  have hr : cO.rs = [(18, 2888), (19, 24 * 25), (20, 3360)] := rfl
  have hr2 : cO2.rs = [(18, 2888), (19, 24 * 25), (20, 3360)] := rfl
  obtain ⟨e1, e2, e0⟩ := base_word (k := k) (V := V) (B := B) (x := x) (y := 0) (z := 0) (d := d) hr
  have hM : Match (cO.envAt k (gC d V B x 0 0) d) cO.S d := by
    refine Cut2.match_of (fun q hq => ?_) (fun q hq => ?_) (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
      (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
    · obtain rfl := List.mem_singleton.mp hq
      exact e0.symm
    · simp only [cO, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact frame_word hr hw.count rfl
      · exact frame_word hr hw.out e2
      · exact frame_word hr hw.keep (BitVec.ofNat_toNat 64 x ▸ BitVec.setWidth_eq x).symm
      · exact frame_word hr hw.outPtr e1
      · exact frame_word hr hw.outLen rfl
  refine walk_then hp wO (copy_wf h hr rfl) ⟨trivial, trivial, trivial⟩ rfl hM
    ⟨fun st ⟨hm, _, hpc⟩ => .done _ ⟨hpc, copy_leaf h hr rfl (by decide) wO_copy hm⟩,
      fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h', hsp, hdf, hq, hM2⟩ := copy_mid (c2 := cO2) h hr rfl rfl (by decide) (by decide) (by decide) wO_mid hm
    rfl rfl rfl rfl rfl rfl hw.count
  have back : ∀ {d2 : MachineData}, Copied V B 1856 25 x st.data d2 → Copied V B 1856 25 x d d2 := fun c =>
    ⟨c.df.trans hdf, c.rsp.trans hsp, c.r12, c.r14, by rw [c.r15]; unfold frameAt; rw [hsp], c.rbx,
      fun q hs => c.kept q (by rw [hq]; exact hs), fun q hn => (c.same q hn).trans (hq q),
      fun i hi => (c.bytes i hi).trans (hq _)⟩
  have hc := wO2_copy
  simp only [Bool.and_eq_true] at hc
  refine walk_then hp wO2 (copy_wf h' hr2 rfl) ⟨trivial, trivial, trivial, trivial⟩ hpc hM2
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨hpc, back (copy_leaf h' hr2 rfl (by decide) hc.1.1 hm)⟩,
      fun st' ⟨hm, _, hpc⟩ => .done _ ⟨hpc, back (copy_leaf h' hr2 rfl (by decide) hc.1.2 hm)⟩,
      fun st' ⟨hm, _, hpc⟩ => .done _ ⟨hpc, back (copy_leaf h' hr2 rfl (by decide) hc.2 hm)⟩, trivial⟩

/-- **The input words' copy.** -/
theorem copyI_run (hp : Placed code k) (h : CopyMem V B 17 d) (h12 : reg d .r12 = B) (h14 : reg d .r14 = x)
    (h15 : reg d .r15 = frameAt d 1264) (hbx : reg d .rbx = BitVec.ofNat 64 2305843009213693951)
    (h210 : WordAt d.dmem (frameAt d 144) 8 210) (hvp : WordAt d.dmem (frameAt d 1880) 8 V.toNat)
    (hvl : WordAt d.dmem (frameAt d 1888) 8 17) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 4831) ∧ Copied V B 2432 17 x d st.data)
      ⟨d, Host.addrOf (k + 4748)⟩ := by
  have hr : cI.rs = [(18, 2888), (19, 24 * 17), (20, 3360)] := rfl
  have hr2 : cI2.rs = [(18, 2888), (19, 24 * 17), (20, 3360)] := rfl
  obtain ⟨e1, e2, e0⟩ := base_word (k := k) (V := V) (B := B) (x := x) (y := 0) (z := 0) (d := d) hr
  have hM : Match (cI.envAt k (gC d V B x 0 0) d) cI.S d := by
    refine Cut2.match_of (fun q hq => ?_) (fun q hq => ?_) (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
      (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
    · simp only [cI, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact e0.symm
      · exact h12.trans (e2.trans (BitVec.ofNat_toNat 64 B ▸ BitVec.setWidth_eq B)).symm
      · exact h14
      · exact h15
      · exact hbx
    · simp only [cI, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact frame_word hr h210 rfl
      · exact frame_word hr hvp e1
      · exact frame_word hr hvl rfl
  refine walk_then hp wI (copy_wf h hr rfl) ⟨trivial, trivial, trivial⟩ rfl hM
    ⟨fun st ⟨hm, _, hpc⟩ => .done _ ⟨hpc, copy_leaf h hr rfl (by decide) wI_copy hm⟩,
      fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h', hsp, hdf, hq, hM2⟩ := copy_mid (c2 := cI2) h hr rfl rfl (by decide) (by decide) (by decide) wI_mid hm
    rfl rfl rfl rfl rfl rfl h210
  have back : ∀ {d2 : MachineData}, Copied V B 2432 17 x st.data d2 → Copied V B 2432 17 x d d2 := fun c =>
    ⟨c.df.trans hdf, c.rsp.trans hsp, c.r12, c.r14, by rw [c.r15]; unfold frameAt; rw [hsp], c.rbx,
      fun q hs => c.kept q (by rw [hq]; exact hs), fun q hn => (c.same q hn).trans (hq q),
      fun i hi => (c.bytes i hi).trans (hq _)⟩
  have hc := wI2_copy
  simp only [Bool.and_eq_true] at hc
  refine walk_then hp wI2 (copy_wf h' hr2 rfl) ⟨trivial, trivial, trivial, trivial⟩ hpc hM2
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨hpc, back (copy_leaf h' hr2 rfl (by decide) hc.1.1 hm)⟩,
      fun st' ⟨hm, _, hpc⟩ => .done _ ⟨hpc, back (copy_leaf h' hr2 rfl (by decide) hc.1.2 hm)⟩,
      fun st' ⟨hm, _, hpc⟩ => .done _ ⟨hpc, back (copy_leaf h' hr2 rfl (by decide) hc.2 hm)⟩, trivial⟩

end

end

#guard_axioms copyO_run
#guard_axioms copyI_run

end ProverAsm.Layout.X64.Columns
