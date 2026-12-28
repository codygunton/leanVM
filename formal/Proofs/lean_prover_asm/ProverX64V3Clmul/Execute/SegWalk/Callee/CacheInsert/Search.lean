module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Env

/-!
# The cache's insert (x86-64): the search on the machine

`Tab`: the table in memory `d`, its groups and full buckets' keys readable and the run's. `At c st`: the search's
registers. `search`: from the first group (`24`) the machine reaches the key's bucket (`68`), or, the key
not in the table, the slot's (`71`), and `slot_stage` its fix-up (`75`), memory kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (WordAt RunCfg)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty h2 bucketAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (OkAt xL withX body kS byteV_xL eval_maskZero lanes_of_xL
  vbyte_congr firstSpecial_of_bits firstSpecial_of_zero wordAt_byte zE emptyMask grpL byteV_grpL zFull ctrlByte
  slotMask eval_zFull zext8_ofNat)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At and_mask_mod ctz_spec load_eval load0_eval)
open ProverX64V3Clmul.Hash (add64 and64 sub64 shl4 mul_ofNat bucket_end toNat_lt64)
open ProverX64V3Clmul.Execute.ExecuteFoldInsert (code)

@[expose] public section

variable {V : Type}

/-- The insert's call: the frame, the header, the table's control bytes, the table, the key; the exponent's
register and RBP, kept. -/
structure Cx (V : Type) where
  F : BitVec 64
  a : BitVec 64
  ctrl : BitVec 64
  t : RawTable UInt64 V
  key : UInt64
  rbx : BitVec 64
  rbp : BitVec 64

/-- The key's hash. -/
abbrev Cx.h (c : Cx V) : Nat := ProverX64V3Clmul.Hash.hash64 c.key
/-- Group `n` of its probe. -/
abbrev Cx.pos (c : Cx V) (n : Nat) : Nat := c.t.probeAt c.h n

/-- **The table in memory `d`**, as the search reads it, its bytes the run's. -/
structure Tab (E : RunCfg) (c : Cx V) (d : DataMem) : Prop where
  base : CBase c.F c.a d
  ctrlB : ∀ j < c.t.mask + 16, d.get? (c.ctrl + BitVec.ofNat 64 j) = some (c.t.ctrl j)
  grp : ∀ pos ≤ c.t.mask, COff c.F c.a d (c.ctrl + BitVec.ofNat 64 pos) 16
  key : ∀ I ≤ c.t.mask, c.t.Full I → COff c.F c.a d (bucketAt c.ctrl 16 I) 8 ∧
    WordAt d (bucketAt c.ctrl 16 I) 8 (c.t.key I).toNat
  align : c.ctrl.toNat % 16 = 0
  shape : c.t.Shape
  maskLt : c.t.mask < 2 ^ 64
  use : Frd E c.F c.a
  rdG : ∀ pos ≤ c.t.mask, ∀ i < 16, E.Rd d (c.ctrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i)
  rdK : ∀ I ≤ c.t.mask, c.t.Full I → ∀ i < 8, E.Rd d (bucketAt c.ctrl 16 I + BitVec.ofNat 64 i)

/-- **The registers of the search**, memory `d`. -/
structure At (c : Cx V) (d : DataMem) (st : MachineData) : Prop where
  mem : st.dmem = d
  rsp : rspOf st = c.F + 8#64
  rdi : reg st .rdi = c.a
  rax : reg st .rax = c.ctrl
  rdx : reg st .rdx = BitVec.ofNat 64 c.t.mask
  rcx : (reg st .rcx).toNat = (h2 c.h).toNat
  r14 : reg st .r14 = c.key.toBitVec
  rbx : reg st .rbx = c.rbx
  rbp : reg st .rbp = c.rbp
  df : st.df = false

/-- XMM0 the key's `h2`, XMM1 `EMPTY` bytes. -/
def Vs (c : Cx V) (st : MachineData) : Prop :=
  H2At (st.zmms.get512 .mm0) (h2 c.h).toNat ∧ H2At (st.zmms.get512 .mm1) 0xFF

/-- What the loop remembers of the slot: R9 zero and none, or one and its bucket in RSI. -/
def Got (c : Cx V) (n : Nat) (st : MachineData) : Prop :=
  (reg st .r9 = 0#64 ∧ SlotSt c.t c.h n none) ∨
    (reg st .r9 = 1#64 ∧ ∃ i, reg st .rsi = BitVec.ofNat 64 i ∧ SlotSt c.t c.h n (some i))

/-- XMM2 is the group at `pos`. -/
def Grp (c : Cx V) (pos : Nat) (st : MachineData) : Prop :=
  ∀ q < 16, vbyte (st.zmms.get512 .mm2) q = (c.t.ctrl (pos + q)).toNat

/-- **The search done**: the key's bucket at `68`, or the key absent and its slot, before the fix-up, at
`71`. -/
def Found [Host] (k : Nat) (c : Cx V) (d : DataMem) (st : MachineState) : Prop :=
  At c d st.data ∧
    ((st.pc = Host.addrOf (k + 68) ∧ ∃ I ≤ c.t.mask, c.t.Full I ∧ c.t.key I = c.key ∧
        reg st.data .r11 = BitVec.ofNat 64 I) ∨
      (st.pc = Host.addrOf (k + 71) ∧ ∃ n ≤ c.t.mask, ∃ i, Seen ProverX64V3Clmul.Hash.hash64 c.t c.key n ∧
        (∀ j < 16, c.t.hit ProverX64V3Clmul.Hash.hash64 c.key (c.pos n) j = false) ∧ Emp c.t (c.pos n) ∧
        SlotSt c.t c.h (n + 1) (some i) ∧ reg st.data .rsi = BitVec.ofNat 64 i))

end

public section

variable {V : Type} {E : RunCfg} {c : Cx V} {d : DataMem} {st st' : MachineData}

theorem pos_le (c : Cx V) (n : Nat) : c.pos n ≤ c.t.mask := c.t.probeAt_le _ _

theorem Tab.pos_lt (T : Tab E c d) (n : Nat) : c.pos n < 2 ^ 64 := Nat.lt_of_le_of_lt (pos_le c n) T.maskLt

section
variable [Kraken.Labels] {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {ks : List Reg64}
  {vr : List (RegMm × List Sym)} {rv : List (Reg64 × Sym)} {S : SState}

/-- **A leaf without writes keeps the search's registers.** -/
theorem At.leaf (h : At c d st) (hwf : (cenv c.F c.a st rs ro ret).WFRo)
    (O : OkAt (cenv c.F c.a st rs ro ret) true 8 ks vr rv [] S st') (hk : keepR ⊆ ks) : At c d st' := by
  have k : ∀ r ∈ keepR, reg st' r = reg st r := fun r hr ↦ O.ks r (hk hr)
  refine ⟨(O.hm.dmem_eq_ro hwf O.mem).trans h.mem, ?_, (O.rdi rfl), (k _ (by simp [keepR])).trans h.rax,
    (k _ (by simp [keepR])).trans h.rdx, by rw [k _ (by simp [keepR])]; exact h.rcx,
    (k _ (by simp [keepR])).trans h.r14, (k _ (by simp [keepR])).trans h.rbx,
    (k _ (by simp [keepR])).trans h.rbp, O.hm.df.trans h.df⟩
  rw [O.rsp]; rfl

theorem Vs.leaf (h : Vs c st) (O : OkAt (cenv c.F c.a st rs ro ret) true 8 ks vr rv [] S st')
    (hv : keepV ⊆ vr) : Vs c st' :=
  ⟨fun q hq ↦ (vbyte_congr (lanes_of_xL (O.vr (.mm0, xL .mm0) (hv (by simp [keepV])))) hq).trans (h.1 q hq),
    fun q hq ↦ (vbyte_congr (lanes_of_xL (O.vr (.mm1, xL .mm1) (hv (by simp [keepV])))) hq).trans (h.2 q hq)⟩

theorem Grp.leaf {pos : Nat} (h : Grp c pos st) (O : OkAt (cenv c.F c.a st rs ro ret) true 8 ks vr rv [] S st')
    (hv : (.mm2, xL .mm2) ∈ vr) : Grp c pos st' :=
  fun q hq ↦ (vbyte_congr (lanes_of_xL (O.vr _ hv)) hq).trans (h q hq)

theorem Got.leaf {n : Nat} (h : Got c n st) (O : OkAt (cenv c.F c.a st rs ro ret) true 8 ks vr rv [] S st')
    (h1 : .r9 ∈ ks) (h2 : .rsi ∈ ks) : Got c n st' := by
  have e1 : reg st' .r9 = reg st .r9 := O.ks _ h1
  have e2 : reg st' .rsi = reg st .rsi := O.ks _ h2
  unfold Got
  rw [e1, e2]
  exact h

end

variable [Host] {k : Nat}

/-- The body's cut without further regions. -/
theorem hdr_match (T : Tab E c d) (h : At c d st) :
    (cenv c.F c.a st [] []).WFRo ∧ Match (cenv c.F c.a st [] []) hdrS st :=
  ⟨cenv_nil (h.mem ▸ T.base), match_c (rs := []) (ro := []) (sizes := []) trivial (body_ok h.rsp h.rdi) trivial trivial
    trivial⟩

omit [Host] in
/-- A register's value as a number. -/
theorem reg_ofNat {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h, toNat_lt64 hn]

/-- **The group's bytes in XMM2.** -/
theorem grp_bytes (T : Tab E c d) (h : At c d st) {pos : Nat} (hp : pos ≤ c.t.mask) {q : Nat} (hq : q < 16) :
    byteV (cenv c.F c.a st [(c.ctrl + BitVec.ofNat 64 pos, 16)] [2]) grpL q = (c.t.ctrl (pos + q)).toNat := by
  rw [byteV_grpL hq, cenv_base (r := 0) rfl, addr_add]
  show ((st.dmem.get? _).getD 0).toNat = _
  rw [h.mem, T.ctrlB _ (by omega), Option.getD_some]

/-- **The bits of a group** (`31`): from the mask `R` of the bytes left, the machine reaches the key's bucket
or, no bucket of the group the key's, `45`. -/
theorem bit_loop (hE : E.Ok) (hp : Placed code k) (T : Tab E c d) {n : Nat} {D : BitVec 64} :
    ∀ N R j0 (st : MachineState), 16 - j0 < N → st.pc = Host.addrOf (k + 31) → At c d st.data → Vs c st.data →
      Grp c (c.pos n) st.data → Got c n st.data → reg st.data .r12 = BitVec.ofNat 64 (c.pos n) →
      reg st.data .r8 = D → reg st.data .r10 = BitVec.ofNat 64 R → R ≠ 0 → R < 2 ^ 16 →
      Bits (fun j ↦ c.t.ctrl (c.pos n + j) == h2 c.h) (fun j ↦ decide (c.t.key ((c.pos n + j) &&& c.t.mask) = c.key))
        R j0 →
      Eventually E.tr (fun st' ↦ Found k c d st' ∨
        (st'.pc = Host.addrOf (k + 45) ∧ At c d st'.data ∧ Vs c st'.data ∧ Grp c (c.pos n) st'.data ∧
          Got c n st'.data ∧ reg st'.data .r12 = BitVec.ofNat 64 (c.pos n) ∧ reg st'.data .r8 = D ∧
          ∀ j < 16, c.t.hit ProverX64V3Clmul.Hash.hash64 c.key (c.pos n) j = false)) st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, R, j0, st, hN, hpc, hA, hV, hG, hS, hr12, hr8, hr10, hR0, hR, hB => by
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hR hR0
    set b := (BitVec.ofNat 32 R).ctz.toNat with hb
    obtain ⟨hj0, -, hcb⟩ := hB.low hbit
    set I := (c.pos n + b) &&& c.t.mask with hI
    have hIm : I ≤ c.t.mask := Nat.and_le_right
    have hIlt := Nat.lt_of_le_of_lt hIm T.maskLt
    have hfull : c.t.Full I := hit_bucket T.shape (ProverX64V3Clmul.Hash.hash64_lt _) (pos_le c n) hb16
      (by simpa using hcb)
    obtain ⟨hwf, hm⟩ := hdr_match T hA
    refine walk_c hE hp walk_bit T.use .nil hwf (by simp [bitE, AllOf, Stop.RetOk]) hpc hm
      ⟨fun S hok st1 hm1 _ hpc1 ↦ ?_, trivial⟩
    have O := OkAt.of hm1 hok
    have hA1 := hA.leaf hwf O (List.subset_append_left _ _)
    have hV1 := hV.leaf O (List.subset_append_left _ _)
    have hG1 := hG.leaf O (by simp)
    have hS1 := hS.leaf O (by simp) (by simp)
    have hix : (idxS (.reg .r12) (.reg .r10)).eval (cenv c.F c.a st.data [] []) = BitVec.ofNat 64 I :=
      idx_eval (pos := c.pos n) (mask := c.t.mask) (R := R) hr12
        (show (reg st.data .r10).toNat = R from reg_ofNat hr10 (by omega)) hA.rdx T.maskLt
    have h11 : reg st1.data .r11 = BitVec.ofNat 64 I := (O.rv (.r11, idxS (.reg .r12) (.reg .r10)) (by simp)).trans hix
    have h13 : reg st1.data .r13 = bucketAt c.ctrl 16 I + BitVec.ofNat 64 16 := by
      rw [O.rv (.r13, .bin .sub .W64 (.reg .rax) (.bin .shl .W64 (idxS (.reg .r12) (.reg .r10)) (.lit 4))) (by simp)]
      show BinOp.apply .sub .W64 (reg st.data .rax) (BinOp.apply .shl .W64 ((idxS (.reg .r12) (.reg .r10)).eval _)
        (BitVec.ofNat 64 4)) = _
      rw [hix, hA.rax, shl4, sub64, mul_ofNat, toNat_lt64 hIlt, bucket_end]
    have k1 : ∀ r ∈ [Reg64.r8, .r10, .r12], reg st1.data r = reg st.data r := fun r hr ↦
      O.ks r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp)
    clear hok O hm1 hwf hm
    -- the bucket's key
    obtain ⟨hoff, hw⟩ := T.key I hIm hfull
    rw [← hA1.mem] at hoff hw
    have hwf : (cenv c.F c.a st1.data [(bucketAt c.ctrl 16 I, 8)] [2]).WFRo := cenv_one (hA1.mem ▸ T.base) hoff
    have hm : Match (cenv c.F c.a st1.data [(bucketAt c.ctrl 16 I, 8)] [2]) keyS st1.data :=
      match_c (sizes := [8]) ⟨rfl, trivial⟩ (body_ok hA1.rsp hA1.rdi) trivial trivial
        ⟨by show reg st1.data .r13 = Env.base _ 2 + BitVec.ofInt 64 16; rw [h13, cenv_base (r := 0) rfl]; rfl, trivial⟩
    have hz : zK.eval (cenv c.F c.a st1.data [(bucketAt c.ctrl 16 I, 8)] [2]) = decide (c.key = c.t.key I) := by
      rw [zK, eq64, load0_eval (r := 2) (n := 8) (v := (c.t.key I).toNat) (by rw [cenv_base (r := 0) rfl]; exact hw),
        toNat_lt64 (c.t.key I).toNat_lt]
      show decide ((reg st1.data .r14).toNat = _) = _
      rw [hA1.r14]
      exact decide_eq_decide.2 UInt64.toNat_inj
    have hr10' : (cenv c.F c.a st1.data [(bucketAt c.ctrl 16 I, 8)] [2]).regs .r10 = BitVec.ofNat 64 R :=
      (k1 _ (by simp)).trans hr10
    -- the rest of the group
    have hrest : ∀ {S : SState} {st2 : MachineState}, c.key ≠ c.t.key I →
        OkAt (cenv c.F c.a st1.data [(bucketAt c.ctrl 16 I, 8)] [2]) true 8 (keepR ++ [.r8, .r9, .rsi, .r12])
          (keepV ++ [(.mm2, xL .mm2)]) [(.r10, clrLow)] [] S st2.data →
        At c d st2.data ∧ Vs c st2.data ∧ Grp c (c.pos n) st2.data ∧ Got c n st2.data ∧
          reg st2.data .r12 = BitVec.ofNat 64 (c.pos n) ∧ reg st2.data .r8 = D ∧
          reg st2.data .r10 = BitVec.ofNat 64 (R &&& (R - 1)) ∧
          Bits (fun j ↦ c.t.ctrl (c.pos n + j) == h2 c.h)
            (fun j ↦ decide (c.t.key ((c.pos n + j) &&& c.t.mask) = c.key)) (R &&& (R - 1)) (b + 1) :=
      fun {_ st2} hne O ↦ ⟨hA1.leaf hwf O (List.subset_append_left _ _), hV1.leaf O (List.subset_append_left _ _),
        hG1.leaf O (by simp), hS1.leaf O (by simp) (by simp),
        (show reg st2.data .r12 = reg st1.data .r12 from O.ks .r12 (by simp)).trans ((k1 .r12 (by simp)).trans hr12),
        (show reg st2.data .r8 = reg st1.data .r8 from O.ks .r8 (by simp)).trans ((k1 .r8 (by simp)).trans hr8),
        (O.rv (.r10, clrLow) (by simp)).trans (clr_eval hr10' (by omega) hR),
        hB.next hbit hlow (decide_eq_false (Ne.symm hne))⟩
    refine walk_c hE hp walk_key T.use (.read fun i hi ↦ by rw [hA1.mem]; exact T.rdK I hIm hfull i hi) hwf (by simp [keyE, AllOf, Stop.RetOk]) hpc1 hm
      ⟨fun S hok st2 hm2 hc hpc2 ↦ ?_, fun S hok st2 hm2 hc hpc2 ↦ ?_, fun S hok st2 hm2 hc hpc2 ↦ ?_, trivial⟩
    · -- the key's bucket
      have O := OkAt.of hm2 hok
      have hk := hc.1
      simp only at hk
      rw [hz, decide_eq_true_eq] at hk
      exact .done _ (.inl ⟨hA1.leaf hwf O (List.subset_append_left _ _), .inl ⟨hpc2, I, hIm, hfull, hk.symm,
        (O.ks .r11 (by simp)).trans h11⟩⟩)
    · -- the next byte
      have hk := hc.2.1
      have h0 := hc.1
      simp only at hk h0
      rw [hz, decide_eq_false_iff_not] at hk
      rw [zB_eval hr10' (by omega) hR, Bool.not_eq_true', decide_eq_false_iff_not] at h0
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrest hk (OkAt.of hm2 hok)
      exact bit_loop hE hp T N _ (b + 1) st2 (by omega) hpc2 h1 h2 h3 h4 h5 h6 h7 h0
        (Nat.lt_of_le_of_lt Nat.and_le_left hR) h8
    · -- none left
      have hk := hc.2.1
      have h0 := hc.1
      simp only at hk h0
      rw [hz, decide_eq_false_iff_not] at hk
      rw [zB_eval hr10' (by omega) hR, Bool.not_eq_false', decide_eq_true_eq] at h0
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrest hk (OkAt.of hm2 hok)
      rw [h0] at h8
      exact .done _ (.inr ⟨hpc2, h1, h2, h3, h4, h5, h6, h8.none⟩)

/-- The loop's state at `24`, before group `n`. -/
structure Loop (k : Nat) (c : Cx V) (d : DataMem) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 24)
  at' : At c d st.data
  vs : Vs c st.data
  got : Got c n st.data
  seen : Seen ProverX64V3Clmul.Hash.hash64 c.t c.key n
  r12 : (reg st.data .r12).toNat &&& c.t.mask = c.pos n
  r8 : (reg st.data .r8).toNat = 16 * n % 2 ^ 64

omit [Host] in
/-- The next group's registers. -/
theorem next_regs (T : Tab E c d) {n : Nat} {r8 r12 r8' r12' : BitVec 64} (h12 : r12 = BitVec.ofNat 64 (c.pos n))
    (h8 : r8.toNat = 16 * n % 2 ^ 64) (h8' : r8' = BinOp.apply .add .W64 (BitVec.ofNat 64 16) r8)
    (h12' : r12' = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 r8 r12)) :
    r12'.toNat &&& c.t.mask = c.pos (n + 1) ∧ r8'.toNat = 16 * (n + 1) % 2 ^ 64 := by
  have h16 : (BitVec.ofNat 64 16).toNat = 16 := rfl
  rw [h8', h12', add64, add64, add64]
  constructor
  · show _ = (c.pos n + 16 * n + 16) &&& c.t.mask
    rw [BitVec.toNat_add, BitVec.toNat_add, h8, h12, h16, toNat_lt64 (T.pos_lt n),
      ← and_mask_mod (x := c.pos n + 16 * n + 16) T.maskLt]
    congr 1
    omega
  · rw [BitVec.toNat_add, h8, h16]
    omega

/-- **The search** from group `n`, a later group `e` of the probe holding an `EMPTY` byte. -/
theorem search (hE : E.Ok) (hp : Placed code k) (T : Tab E c d) {e : Nat} (he : Emp c.t (c.pos e)) (hem : e ≤ c.t.mask) :
    ∀ N n (st : MachineState), e - n < N → n ≤ e → Loop k c d n st →
      Eventually E.tr (Found k c d) st
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, n, st, hN, hne, L => by
    have hA := L.at'
    have hpm := pos_le c n
    have hoff := T.grp _ hpm
    rw [← hA.mem] at hoff
    have hand : BinOp.apply .and .W64 (reg st.data .r12) (reg st.data .rdx) = BitVec.ofNat 64 (c.pos n) := by
      apply BitVec.eq_of_toNat_eq
      rw [and64, BitVec.toNat_and, hA.rdx, toNat_lt64 T.maskLt, L.r12, toNat_lt64 (T.pos_lt n)]
    have hwf : (cenv c.F c.a st.data [(c.ctrl + BitVec.ofNat 64 (c.pos n), 16)] [2]).WFRo :=
      cenv_one (hA.mem ▸ T.base) hoff
    have hm : Match (cenv c.F c.a st.data [(c.ctrl + BitVec.ofNat 64 (c.pos n), 16)] [2]) grpS st.data :=
      match_c (sizes := [16]) ⟨rfl, trivial⟩ (body_ok hA.rsp hA.rdi) trivial trivial
        ⟨by
          show (mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg .r12) (.reg .rdx))).eval _ = Env.base _ 2 + BitVec.ofInt 64 0
          rw [eval_mkAdd64, eval_mkBin, cenv_base (r := 0) rfl, ofInt0]
          show reg st.data .rax + BinOp.apply .and .W64 (reg st.data .r12) (reg st.data .rdx) = _
          rw [hand, hA.rax], trivial⟩
    have hbits : ∀ j, ((emptyMask.eval (cenv c.F c.a st.data [(c.ctrl + BitVec.ofNat 64 (c.pos n), 16)] [2])).toNat).testBit
        j = (decide (j < 16) && (c.t.ctrl (c.pos n + j) == h2 c.h)) := fun j ↦ by
      rw [emptyMask, mask_bits]
      by_cases hj : j < 16
      · rw [grp_bytes T hA hpm hj, byteV_xL _ hj, cenv_mm, L.vs.1 j hj]
        simp only [hj, decide_true, Bool.true_and]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, UInt8.toNat_inj]
      · simp [hj]
    set R := (emptyMask.eval (cenv c.F c.a st.data [(c.ctrl + BitVec.ofNat 64 (c.pos n), 16)] [2])).toNat with hR
    have hRlt : R < 2 ^ 16 := ProverX64V3Clmul.Pool.Fixups.movmsk_cmpeq_lt _ _
    have hz : zE.eval (cenv c.F c.a st.data [(c.ctrl + BitVec.ofNat 64 (c.pos n), 16)] [2]) = decide (R = 0) :=
      eval_maskZero (M := emptyMask) hRlt
    -- after the group's keys
    have hmiss : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + 45) ∧ At c d st1.data ∧ Vs c st1.data ∧
        Grp c (c.pos n) st1.data ∧ Got c n st1.data ∧ reg st1.data .r12 = BitVec.ofNat 64 (c.pos n) ∧
        reg st1.data .r8 = reg st.data .r8 ∧ (∀ j < 16, c.t.hit ProverX64V3Clmul.Hash.hash64 c.key (c.pos n) j = false) →
        Eventually E.tr (Found k c d) st1 := by
      rintro st1 ⟨hpc1, hA1, hV1, hG1, hS1, h12, h8, hmis⟩
      -- the next group
      have hnext : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 24) → At c d st2.data → Vs c st2.data →
          Got c (n + 1) st2.data → ¬Emp c.t (c.pos n) →
          reg st2.data .r8 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st1.data .r8) →
          reg st2.data .r12 = BinOp.apply .add .W64 (BitVec.ofNat 64 16)
            (BinOp.apply .add .W64 (reg st1.data .r8) (reg st1.data .r12)) →
          Eventually E.tr (Found k c d) st2 := fun st2 hpc2 hA2 hV2 hS2 hnE h8' h12' ↦ by
        have hn : n ≠ e := fun h ↦ hnE (h ▸ he)
        obtain ⟨e1, e2⟩ := next_regs T h12 (by rw [h8]; exact L.r8) h8' h12'
        refine search hE hp T he hem N (n + 1) st2 (by omega) (by omega) ⟨hpc2, hA2, hV2, hS2, ⟨fun n' hn' ↦ ?_,
          fun n' hn' ↦ ?_⟩, e1, e2⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with h | rfl
          · exact L.seen.miss n' h
          · exact hmis
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with h | rfl
          · exact L.seen.noEmp n' h
          · exact hnE
      -- the group's `EMPTY` bytes, a slot remembered
      have hemp : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 54) → At c d st2.data → Vs c st2.data →
          Grp c (c.pos n) st2.data → (∃ i, reg st2.data .rsi = BitVec.ofNat 64 i ∧ SlotSt c.t c.h (n + 1) (some i)) →
          reg st2.data .r12 = reg st1.data .r12 → reg st2.data .r8 = reg st1.data .r8 →
          Eventually E.tr (Found k c d) st2 := fun st2 hpc2 hA2 hV2 hG2 ⟨i, hi, hsl⟩ h12' h8' ↦ by
        obtain ⟨hwf2, hm2⟩ := hdr_match T hA2
        have hEb : ∀ j, ((empM.eval (cenv c.F c.a st2.data [] [])).toNat).testBit j =
            (decide (j < 16) && decide (c.t.ctrl (c.pos n + j) = ctrlEmpty)) := fun j ↦ by
          rw [empM, mask_bits]
          by_cases hj : j < 16
          · rw [byteV_xL _ hj, byteV_xL _ hj, cenv_mm, cenv_mm, hG2 j hj, hV2.2 j hj]
            exact congrArg _ (decide_eq_decide.2 ⟨fun h ↦ UInt8.toNat_inj.1 (h.trans rfl), fun h ↦ by rw [h]; rfl⟩)
          · simp [hj]
        have hE0 : (empM.eval (cenv c.F c.a st2.data [] [])).toNat = 0 ↔ ¬Emp c.t (c.pos n) := by
          rw [ProverX64V3Clmul.Execute.SegWalk.Callee.Over.mask_zero_iff hEb]
          simp only [Emp, not_exists, not_and, decide_eq_false_iff_not]
        have hz2 : zEm.not.eval (cenv c.F c.a st2.data [] []) = !decide ((empM.eval (cenv c.F c.a st2.data [] [])).toNat = 0) := by
          show (!zEm.eval _) = _
          rw [zEm, eval_maskZero (M := empM) (ProverX64V3Clmul.Pool.Fixups.movmsk_cmpeq_lt _ _)]
        refine walk_c hE hp walk_emp T.use .nil hwf2 (by simp [empE, AllOf, Stop.RetOk]) hpc2 hm2
          ⟨fun S hok st3 hm3 hc hpc3 ↦ ?_, fun S hok st3 hm3 hc hpc3 ↦ ?_, trivial⟩
        · have O := OkAt.of hm3 hok
          have h0 := hc.1
          simp only at h0
          rw [hz2, Bool.not_eq_true', decide_eq_false_iff_not, hE0, Classical.not_not] at h0
          exact .done _ ⟨hA2.leaf hwf2 O (List.subset_append_left _ _), .inr ⟨hpc3, n, hne.trans hem, i, L.seen,
            hmis, h0, hsl, (O.ks .rsi (by simp)).trans hi⟩⟩
        · have O := OkAt.of hm3 hok
          have h0 := hc.1
          simp only at h0
          rw [hz2, Bool.not_eq_false', decide_eq_true_eq, hE0] at h0
          refine hnext st3 hpc3 (hA2.leaf hwf2 O (List.subset_append_left _ _)) (hV2.leaf O fun _ h ↦ h)
            (.inr ⟨O.rv (.r9, .lit 1) (by simp), i, (O.ks .rsi (by simp)).trans hi, hsl⟩) h0 ?_ ?_
          · rw [← h8']; exact O.rv (.r8, n8S) (by simp [nextR])
          · rw [← h8', ← h12']; exact O.rv (.r12, n12S) (by simp [nextR])
      -- the slot
      obtain ⟨hwf1, hm1⟩ := hdr_match T hA1
      have hSb : ∀ j, ((spcM.eval (cenv c.F c.a st1.data [] [])).toNat).testBit j =
          (decide (j < 16) && decide (0x80 ≤ (c.t.ctrl (c.pos n + j)).toNat)) := fun j ↦ by
        rw [spcM, spc_bits]
        by_cases hj : j < 16
        · rw [byteV_xL _ hj, cenv_mm, hG1 j hj]
        · simp [hj]
      have hzS : zS.eval (cenv c.F c.a st1.data [] []) = decide ((spcM.eval (cenv c.F c.a st1.data [] [])).toNat = 0) :=
        eval_maskZero (M := spcM) (spc_lt _)
      have hzG : zGot.eval (cenv c.F c.a st1.data [] []) = decide ((reg st1.data .r9).toNat = 1) := eq64
      refine walk_c hE hp walk_miss T.use .nil hwf1 (by simp [missE, AllOf, Stop.RetOk]) hpc1 hm1
        ⟨fun S hok st2 hm2 hc hpc2 ↦ ?_, fun S hok st2 hm2 hc hpc2 ↦ ?_, fun S hok st2 hm2 hc hpc2 ↦ ?_, trivial⟩
      · -- a slot remembered before
        have O := OkAt.of hm2 hok
        have h0 := hc.1
        simp only at h0
        rw [hzG, decide_eq_true_eq] at h0
        refine hemp st2 hpc2 (hA1.leaf hwf1 O (List.subset_append_left _ _)) (hV1.leaf O (List.subset_append_left _ _))
          (hG1.leaf O (by simp)) ?_ (O.ks .r12 (by simp)) (O.ks .r8 (by simp))
        rcases hS1 with ⟨h9, -⟩ | ⟨-, i, hi, hsl⟩
        · rw [h9] at h0; exact absurd h0 (by decide)
        · exact ⟨i, (O.ks .rsi (by simp)).trans hi, hsl.keep⟩
      · -- no special byte
        have O := OkAt.of hm2 hok
        have h0 := hc.1
        have h1 := hc.2.1
        simp only at h0 h1
        rw [hzS, decide_eq_true_eq] at h0
        rw [hzG, decide_eq_false_iff_not] at h1
        have hfs : c.t.firstSpecial (c.pos n) = none := firstSpecial_of_zero (h0 ▸ hSb)
        have hsl : SlotSt c.t c.h n none := by
          rcases hS1 with ⟨-, h⟩ | ⟨h9, -⟩
          · exact h
          · rw [h9] at h1; exact absurd rfl h1
        exact hnext st2 hpc2 (hA1.leaf hwf1 O fun _ h ↦ h) (hV1.leaf O fun _ h ↦ h)
          (.inl ⟨O.rv (.r9, .lit 0) (by simp), hsl.none_next hfs⟩) (fun h ↦ h.special hfs)
          (O.rv (.r8, n8S) (by simp [nextR])) (O.rv (.r12, n12S) (by simp [nextR]))
      · -- the first special byte
        have O := OkAt.of hm2 hok
        have h0 := hc.1
        have h1 := hc.2.1
        simp only at h0 h1
        rw [hzS, decide_eq_false_iff_not] at h0
        rw [hzG, decide_eq_false_iff_not] at h1
        have hsl : SlotSt c.t c.h n none := by
          rcases hS1 with ⟨-, h⟩ | ⟨h9, -⟩
          · exact h
          · rw [h9] at h1; exact absurd rfl h1
        obtain ⟨hbit, hlow, -⟩ := ctz_spec (spc_lt _) h0
        have hfs := firstSpecial_of_bits hSb hbit hlow
        exact hemp st2 hpc2 (hA1.leaf hwf1 O (List.subset_append_left _ _)) (hV1.leaf O (List.subset_append_left _ _))
          (hG1.leaf O (by simp)) ⟨_, (O.rv (.rsi, idxS (.reg .r12) spcM) (by simp)).trans (idx_eval (pos := c.pos n) (mask := c.t.mask) h12 rfl
            hA1.rdx T.maskLt), hsl.some_next hfs⟩ (O.ks .r12 (by simp)) (O.ks .r8 (by simp))
    refine walk_c hE hp walk_grp T.use (.read fun i hi ↦ by rw [hA.mem]; exact T.rdG _ hpm i hi) hwf (by simp [grpE, AllOf, Stop.RetOk]) L.pc hm
      ⟨fun S hok st1 hm1 hc hpc1 ↦ ?_, fun S hok st1 hm1 hc hpc1 ↦ ?_, trivial⟩
    all_goals
      have O := OkAt.of hm1 hok
      have hA1 := hA.leaf hwf O (List.subset_append_left _ _)
      have hV1 := L.vs.leaf O (List.subset_append_left _ _)
      have hS1 := L.got.leaf O (by simp) (by simp)
      have h12 : reg st1.data .r12 = BitVec.ofNat 64 (c.pos n) := (O.rv (.r12, .bin .and .W64 (.reg .r12) (.reg .rdx)) (by simp)).trans hand
      have h8 : reg st1.data .r8 = reg st.data .r8 := O.ks .r8 (by simp)
      have hG1 : Grp c (c.pos n) st1.data := fun q hq ↦ by
        rw [vbyte, O.vr (.mm2, grpL) (by simp) (q / 8) (by rw [show AvxWidth.W512.bits = 512 from rfl]; omega),
          ← grp_bytes T hA hpm hq]
        rfl
      have h0 := hc.1
      simp only at h0
      rw [hz] at h0
    · rw [decide_eq_true_eq] at h0
      refine hmiss st1 ⟨hpc1, hA1, hV1, hG1, hS1, h12, h8, ?_⟩
      have hB := Bits.start (E := fun j ↦ decide (c.t.key ((c.pos n + j) &&& c.t.mask) = c.key)) hbits
      rw [h0] at hB
      exact hB.none
    · rw [decide_eq_false_iff_not] at h0
      refine (bit_loop hE hp T (n := n) 17 R 0 st1 (by omega) hpc1 hA1 hV1 hG1 hS1 h12 h8 ?_ h0 hRlt
        (Bits.start hbits)).bindR fun st2 h2 ↦ ?_
      · exact (O.rv (.r10, emptyMask) (by simp)).trans (ofNat_toNat _).symm
      · rcases h2 with h2 | h2
        · exact .done _ h2
        · exact hmiss st2 h2

/-- **The slot's fix-up** (`71` to `75`): RSI `find_insert_slot`'s bucket, R8 its control byte. -/
theorem slot_stage (hE : E.Ok) (hp : Placed code k) (T : Tab E c d) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 71))
    (hA : At c d st.data) {i I : Nat} (him : i ≤ c.t.mask) (hrsi : reg st.data .rsi = BitVec.ofNat 64 i)
    (hI : c.t.fixup i = I) (hIm : I ≤ c.t.mask) (hnf : ¬c.t.Full I) :
    Eventually E.tr (fun st' ↦ st'.pc = Host.addrOf (k + 75) ∧ At c d st'.data ∧
      reg st'.data .rsi = BitVec.ofNat 64 I ∧ reg st'.data .r8 = BitVec.ofNat 64 (c.t.ctrl I).toNat) st := by
  -- a control byte's cut
  have hbyte : ∀ {st1 : MachineData} {j : Nat}, At c d st1 → j ≤ c.t.mask → reg st1 .rsi = BitVec.ofNat 64 j →
      (cenv c.F c.a st1 [(c.ctrl + BitVec.ofNat 64 j, 1)] [2]).WFRo ∧
      Match (cenv c.F c.a st1 [(c.ctrl + BitVec.ofNat 64 j, 1)] [2]) byteS st1 ∧
      (cenv c.F c.a st1 [(c.ctrl + BitVec.ofNat 64 j, 1)] [2]).load 2 0 1 = BitVec.ofNat 64 (c.t.ctrl j).toNat :=
    fun {st1 j} h1 hj hr ↦ by
      have hoff := (T.grp j hj).sub (o := 0) (k := 1) (by decide) (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← h1.mem] at hoff
      refine ⟨cenv_one (h1.mem ▸ T.base) hoff, match_c (sizes := [1]) ⟨rfl, trivial⟩ (body_ok h1.rsp h1.rdi) trivial
        trivial ⟨?_, trivial⟩, ?_⟩
      · show (mkAdd64 (.reg .rax) (.reg .rsi)).eval _ = Env.base _ 2 + BitVec.ofInt 64 0
        rw [eval_mkAdd64, cenv_base (r := 0) rfl, ofInt0]
        show reg st1 .rax + reg st1 .rsi = _
        rw [h1.rax, hr]
      · refine load0_eval (r := 2) (n := 1) ?_
        rw [cenv_base (r := 0) rfl]
        exact wordAt_byte (by show st1.dmem.get? _ = _; rw [h1.mem]; exact T.ctrlB j (by omega))
  have hct : ∀ {st1 : MachineData} {j : Nat},
      (cenv c.F c.a st1 [(c.ctrl + BitVec.ofNat 64 j, 1)] [2]).load 2 0 1 = BitVec.ofNat 64 (c.t.ctrl j).toNat →
      ctrlByte.eval (cenv c.F c.a st1 [(c.ctrl + BitVec.ofNat 64 j, 1)] [2]) = BitVec.ofNat 64 (c.t.ctrl j).toNat :=
    fun {st1 j} h ↦ by
      show UnOp.apply (.zext .W8) .W32 (Env.load _ 2 0 1) = _
      rw [h]
      exact zext8_ofNat (c.t.ctrl j).toNat_lt
  obtain ⟨hwf, hm, hl⟩ := hbyte hA him hrsi
  have hz := eval_zFull (c.t.ctrl i).toNat_lt hl
  refine walk_c hE hp walk_byte T.use (.read fun i hi ↦ by rw [hA.mem]; exact T.rdG _ him i (by omega)) hwf (by simp [byteE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hok st1 hm1 hc hpc1 ↦ ?_, fun S hok st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- a full byte: the first group's lowest special byte
    have O := OkAt.of hm1 hok
    have hA1 := hA.leaf hwf O (List.subset_append_left _ _)
    have h0 := hc.1
    simp only at h0
    rw [hz, decide_eq_true_eq] at h0
    have hIf : (c.t.firstSpecial 0).getD 0 = I := by
      rw [← hI]
      show _ = if c.t.Full i then _ else _
      rw [ite_eq_left (show c.t.Full i from h0)]
    clear hok O hm1
    have hg := T.grp 0 (Nat.zero_le _)
    rw [show c.ctrl + BitVec.ofNat 64 0 = c.ctrl from BitVec.add_zero _, ← hA1.mem] at hg
    have hwf1 : (cenv c.F c.a st1.data [(c.ctrl, 16)] [2]).WFRo := cenv_one (hA1.mem ▸ T.base) hg
    have hm2 : Match (cenv c.F c.a st1.data [(c.ctrl, 16)] [2]) fixS st1.data :=
      match_c (sizes := [16]) ⟨rfl, trivial⟩ (body_ok hA1.rsp hA1.rdi) trivial
        ⟨ProverX64V3Clmul.Hash.align16 (b := c.ctrl) T.align, trivial⟩
        ⟨by show reg st1.data .rax = Env.base _ 2 + BitVec.ofInt 64 0; rw [cenv_base (r := 0) rfl, ofInt0, hA1.rax], trivial⟩
    have hSb : ∀ j, ((slotMask.eval (cenv c.F c.a st1.data [(c.ctrl, 16)] [2])).toNat).testBit j =
        (decide (j < 16) && decide (0x80 ≤ (c.t.ctrl (0 + j)).toNat)) := fun j ↦ by
      rw [slotMask, spc_bits]
      by_cases hj : j < 16
      · have := grp_bytes T hA1 (Nat.zero_le _) hj
        rw [show c.ctrl + BitVec.ofNat 64 0 = c.ctrl from BitVec.add_zero _] at this
        rw [this]
      · simp [hj]
    refine walk_c hE hp walk_fix T.use (.read fun i hi ↦ by
      have h := T.rdG 0 (Nat.zero_le _) i hi
      rw [show c.ctrl + BitVec.ofNat 64 0 = c.ctrl from BitVec.add_zero _] at h
      rw [hA1.mem]; exact h) hwf1 (by simp [fixE, AllOf, Stop.RetOk]) hpc1 hm2
      ⟨fun S hok st2 hm3 _ hpc2 ↦ ?_, trivial⟩
    have O := OkAt.of hm3 hok
    have hA2 := hA1.leaf hwf1 O fun _ h ↦ h
    have hR0 : (slotMask.eval (cenv c.F c.a st1.data [(c.ctrl, 16)] [2])).toNat ≠ 0 := fun h0 ↦ by
      have hn := firstSpecial_of_zero (h0 ▸ hSb)
      rw [hn, Option.getD_none] at hIf
      subst hIf
      exact hnf (ProverAsm.Runtime.HashTable.RawTable.firstSpecial_none hn 0 (by decide))
    obtain ⟨hbit, hlow, -⟩ := ctz_spec (spc_lt _) hR0
    rw [firstSpecial_of_bits hSb hbit hlow, Option.getD_some] at hIf
    have hsi : reg st2.data .rsi = BitVec.ofNat 64 I :=
      (O.rv (.rsi, .un .ctz .W32 slotMask) (by simp)).trans ((ctz_eval rfl).trans (congrArg _ hIf))
    clear hok O hm3
    obtain ⟨hwf2, hm4, hl2⟩ := hbyte hA2 hIm hsi
    refine walk_c hE hp walk_fixB T.use (.read fun i hi ↦ by rw [hA2.mem]; exact T.rdG _ hIm i (by omega)) hwf2 (by simp [fixBE, AllOf, Stop.RetOk]) hpc2 hm4
      ⟨fun S hok st3 hm5 _ hpc3 ↦ ?_, trivial⟩
    have O := OkAt.of hm5 hok
    exact .done _ ⟨hpc3, hA2.leaf hwf2 O (List.subset_append_left _ _), (O.ks .rsi (by simp)).trans hsi,
      (O.rv (.r8, ctrlByte) (by simp)).trans (hct hl2)⟩
  · have O := OkAt.of hm1 hok
    have h0 := hc.1
    simp only at h0
    rw [hz, decide_eq_false_iff_not] at h0
    obtain rfl : i = I := by
      rw [← hI]
      show _ = if c.t.Full i then _ else _
      rw [ite_eq_right (show ¬c.t.Full i from h0)]
    exact .done _ ⟨hpc1, hA.leaf hwf O (List.subset_append_left _ _), (O.ks .rsi (by simp)).trans hrsi,
      (O.rv (.r8, ctrlByte) (by simp)).trans (hct hl)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
