module

public import ProverGlibc.Block
import ProverAsm.Heavy

/-!
# Comparisons of two strings

For `memcmp`. Nothing is written, so the memory is the entry's throughout. The frame's destination `F.D` stands for the first string and its source `F.S` for the second (`Val.dst`, `Val.src`).

- `F.same j`: the two strings have the same byte at the offset `j`.
- `VV`: what a vector register holds: the second string's bytes from an offset, or for each byte whether a condition holds (`0xff`) or not (`0`).
- `CAt F m k i ρ V st`: the state in a block. `CAt.ops` runs loads, comparisons and conjunctions; `CAt.mask` takes the mask of a comparison into a general register; `CAt.lload` loads a number;
  `CAt.next` is a stretch of other instructions; `CAt.ret` the return.
- `first_zero`: the lowest zero of a mask is where the strings differ first.
-/

open Kraken.X64 (Operation)

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem

@[expose] public section

/-- The two strings have the same byte at the offset `j`. -/
def Frame.same (F : Frame) (j : Int) : Prop := F.d0.get? (F.D + BitVec.ofInt 64 j) = F.d0.get? (F.S + BitVec.ofInt 64 j)

/-- What a vector register holds. -/
inductive VV where
  /-- The second string's bytes from an offset. -/
  | src (o : Int)
  /-- For each byte whether `P` holds of its index. -/
  | eqs (P : Nat → Prop)

/-- It holds it, in its low `w` bytes. -/
def VV.Ok (F : Frame) (w : Nat) (z : BitVec 512) : VV → Prop
  | .src o => ∀ i < w, zb z i = (F.d0.get? (F.S + BitVec.ofInt 64 (o + i))).getD 0
  | .eqs P => ∀ i < w, (P i → zb z i = 255) ∧ (¬ P i → zb z i = 0)

/-- What the vector registers hold, and in how many bytes. -/
abbrev VVs := RegMm → Option (Nat × VV)

inductive COp where
  /-- A load of the second string. -/
  | load (w : AvxWidth) (r : RegMm) (a : Adr)
  /-- The comparison, byte by byte, with the first string. -/
  | cmp (w : AvxWidth) (r : RegMm) (a : Adr)
  /-- The conjunction. -/
  | and (d a b : RegMm)
  | skip
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The operation of a directive, if it is one. -/
def cop : Directive → Option COp
  | .instr (.avx .W64 w (.vmovdqu (.avx r) (.mem a))) => (adrOf a).map (.load w r.base)
  | .instr (.avx .W64 w (.vpcmpeq .W8 (.avx d) (.avx s) (.mem a))) => if d.base = s.base then (adrOf a).map (.cmp w d.base) else none
  | .instr (.avx .W64 .W256 (.vpand (.avx d) (.avx a) (.avx b))) => some (.and d.base a.base b.base)
  | .label _ => some .skip
  | _ => none

/-- What an operation asks. -/
def COp.Good (F : Frame) (ρ : Roles) (V : VVs) : COp → Prop
  | .load w _ a => match a.val ρ with | some (.src o) => 0 ≤ o ∧ o + w.bytes ≤ F.n | _ => False
  | .cmp w r a => match a.val ρ, V r with | some (.dst o), some (w', .src o') => 0 ≤ o ∧ o + w.bytes ≤ F.n ∧ o' = o ∧ w' = w.bytes | _, _ => False
  | .and _ a b => match V a, V b with | some (w, .eqs _), some (w', .eqs _) => w = 32 ∧ w' = 32 | _, _ => False
  | .skip => True

/-- What the registers hold after it. -/
def COp.held (F : Frame) (ρ : Roles) (V : VVs) : COp → VVs
  | .load w r a => fun q ↦ if r = q then (match a.val ρ with | some (.src o) => some (w.bytes, .src o) | _ => none) else V q
  | .cmp w r a => fun q ↦ if r = q then (match a.val ρ with | some (.dst o) => some (w.bytes, .eqs fun i ↦ F.same (o + i)) | _ => none) else V q
  | .and d a b => fun q ↦ if d = q then (match V a, V b with | some (_, .eqs P), some (_, .eqs Q) => some (32, .eqs fun i ↦ P i ∧ Q i) | _, _ => none) else V q
  | .skip => V

def CGoods (F : Frame) (ρ : Roles) : List COp → VVs → Prop
  | [], _ => True
  | o :: os, V => o.Good F ρ V ∧ CGoods F ρ os (o.held F ρ V)

def cheld (F : Frame) (ρ : Roles) : List COp → VVs → VVs
  | [], V => V
  | o :: os, V => cheld F ρ os (o.held F ρ V)

/-- **The state in a block.** -/
structure CAt [Host] (F : Frame) (m : MachineData) (k i : Nat) (ρ : Roles) (V : VVs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : st.data.regs.get64 .rsp = rspOf m
  saved : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  dmem : st.data.dmem = F.d0
  df : st.data.df = m.df
  roles : ρ.Ok F st.data.regs.get64
  vecs : ∀ r w v, V r = some (w, v) → v.Ok F w (st.data.zmms.get512 r)

/-- `vpmovmskb`. -/
def mskb (q : Reg64) {w : AvxWidth} (r : AvxReg w) : Directive := .instr (.avx .W64 w (.vmovmsk .W8 (.low q .W32) r))

/-- A symbolic state that keeps the stack pointer and the callee-saved registers. -/
def keepsC (S : SState) : Bool := quiet S && allRegs.all fun r ↦ !(calleeSaved r || decide (r = .rsp)) || S.reg r == some (.reg r)

/-- The return's claim: EAX is zero exactly when the strings are the same. -/
def CPost (m : MachineData) (F : Frame) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ((reg st.data .rax).setWidth 32 = 0#32 ↔ ∀ j : Int, 0 ≤ j → j < F.n → F.same j) ∧ st.data.dmem = m.dmem ∧ Saved m st.data ∧ st.data.df = m.df

/-- A load of a number: its width, the register, the address, and whether the bytes are reversed. A load with zero extension counts by the bytes it reads. -/
def lop : Directive → Option (Width × Reg64 × Adr × Bool)
  | .instr (.regular .W64 .W32 (.movzx (w' := w) (.reg (.low r _)) (.mem a))) => if w.bits ≤ 32 then (adrOf a).map (w, r, ·, false) else none
  | .instr (.regular .W64 .W32 (.movbe (.reg (.low r _)) (.regOrMem (.mem a)))) => (adrOf a).map (.W32, r, ·, true)
  | .instr (.regular .W64 .W64 (.movbe (.reg (.low r _)) (.regOrMem (.mem a)))) => (adrOf a).map (.W64, r, ·, true)
  | _ => none

/-- The number that such a load gives. -/
def Frame.num (F : Frame) (p : BitVec 64) (w : Width) (be : Bool) : BitVec 64 :=
  let v : BitVec w.bits := BitVec.ofNat _ (Nat.ofBytes (NativeRustcX64.bytesOf F.d0 p w.bytes))
  (if be then v.byteSwap else v).setWidth 64

end

public section

variable {F : Frame} {ρ ρ' : Roles} {V : VVs}

/-! ## Bytes -/

theorem zb_ofBits' {x : BitVec 512} {y : BitVec 8} {i : Nat} (h : ∀ t < 8, x.getLsbD (8 * i + t) = y.getLsbD t) : zb x i = UInt8.ofNat y.toNat := by
  unfold zb
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < 8
  · simp only [ht, decide_true, Bool.true_and]
    rw [Nat.add_comm]
    exact h t ht
  · simp [ht]

/-- Byte `i` of a vector is its lane of 8 bits. -/
theorem zb_lane {w : Nat} (x : BitVec w) {i : Nat} (hi : 8 * i + 8 ≤ w) (hw : w ≤ 512) : zb (x.setWidth 512) i = UInt8.ofNat (x.lane 8 i).toNat :=
  zb_ofBits' fun t ht ↦ by
    unfold BitVec.lane
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true (show 8 * i + t < 512 by omega), decide_eq_true ht]

theorem ofNat8_inj {x y : BitVec 8} : UInt8.ofNat x.toNat = UInt8.ofNat y.toNat ↔ x = y := by
  constructor
  · intro h
    have h := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat'] at h
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    have := y.isLt
    omega
  · rintro rfl; rfl

set_option exponentiation.threshold 600 in
theorem zb_low {x : BitVec 512} {w i : Nat} (h : 8 * i + 8 ≤ w) : zb ((x.setWidth w).setWidth 512) i = zb x i := by
  unfold zb
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < 8
  · by_cases h5 : t + 8 * i < 512
    · simp [ht, h5, show t + 8 * i < w by omega]
    · have : x.toNat.testBit (t + 8 * i) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [ht, h5, this]
  · simp [ht]

theorem zb_and (x y : BitVec 512) (i : Nat) : zb (x &&& y) i = zb x i &&& zb y i := by
  unfold zb
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UInt8.toNat_and, BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases ht : t < 8 <;> simp [ht]

theorem get_eq (z : RegZmms) {w : AvxWidth} (r : AvxReg w) : z.get r = (z.get512 r.base).setWidth w.bits := by
  apply BitVec.eq_of_toNat_eq
  simp [RegZmms.get, BitVec.take]

/-- The comparison of two vectors, byte by byte. -/
theorem zb_cmpeq {w : AvxWidth} (a b : BitVec w.bits) (h : LaneWidth.W8.bits < w.bits) {i : Nat} (hi : i < w.bytes) :
    zb ((BitVec.packedBinOp .W8 (fun x y ↦ if x == y then .allOnes _ else 0) a b h).setWidth 512) i = if zb (a.setWidth 512) i = zb (b.setWidth 512) i then 255 else 0 := by
  have hw := width_bytes w
  have h8 : 8 * i + 8 ≤ w.bits := by omega
  have h5 : w.bits ≤ 512 := by omega
  rw [zb_lane _ h8 h5, zb_lane a h8 h5, zb_lane b h8 h5, show (BitVec.packedBinOp .W8 (fun x y ↦ if x == y then .allOnes _ else 0) a b h).lane 8 i = _ from
    lane_packedBinOp .W8 _ a b h i (by show i < w.bits / 8; omega)]
  by_cases e : a.lane 8 i = b.lane 8 i
  · rw [ite_eq_left (ofNat8_inj.mpr e)]
    show UInt8.ofNat (if a.lane 8 i == b.lane 8 i then BitVec.allOnes 8 else 0#8).toNat = _
    rw [e]; simp
  · rw [ite_eq_right (fun h ↦ e (ofNat8_inj.mp h))]
    show UInt8.ofNat (if a.lane 8 i == b.lane 8 i then BitVec.allOnes 8 else 0#8).toNat = _
    rw [beq_eq_false_iff_ne.mpr e]; rfl

/-! ## Operations -/

/-- What an operation leaves in place. -/
structure CKept (m m' : MachineData) : Prop where
  regs : m'.regs = m.regs
  dmem : m'.dmem = m.dmem
  df : m'.df = m.df

/-- The registers hold `V`. -/
def Vecs (F : Frame) (V : VVs) (z : RegZmms) : Prop := ∀ r w v, V r = some (w, v) → v.Ok F w (z.get512 r)

theorem Vecs.set {z : RegZmms} (h : Vecs F V z) {w : AvxWidth} (r : AvxReg w) (x : BitVec w.bits) {n : Nat} {v : VV} (hv : v.Ok F n (x.setWidth 512)) :
    Vecs F (fun q ↦ if r.base = q then some (n, v) else V q) (z.set r x) := fun q w' v' hq ↦ by
  rw [get512_setAvx]
  dsimp only at hq
  split at hq
  · next e => cases hq; rw [ite_eq_left e]; exact hv
  · next e => rw [ite_eq_right e]; exact h q w' v' hq

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem same_getD {F : Frame} {j : Int} (h1 : (F.d0.get? (F.D + BitVec.ofInt 64 j)).isSome) (h2 : (F.d0.get? (F.S + BitVec.ofInt 64 j)).isSome) :
    F.same j ↔ (F.d0.get? (F.D + BitVec.ofInt 64 j)).getD 0 = (F.d0.get? (F.S + BitVec.ofInt 64 j)).getD 0 := by
  unfold Frame.same
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  rw [ha, hb]
  simp

omit [Kraken.Labels] in
theorem mapped_byte {F : Frame} {A : BitVec 64} (h : Mapped F.d0 A F.n) {j : Int} (h0 : 0 ≤ j) (hn : j < F.n) : (F.d0.get? (A + BitVec.ofInt 64 j)).isSome := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [BitVec.ofInt_natCast]
  exact h i (by omega)

/-- **One operation.** -/
theorem cop_all {o : Directive} {c : COp} (hc : cop o = some c) (hF : F.Ok) {m : MachineData} (hd : m.dmem = F.d0) (hρ : ρ.Ok F m.regs.get64) (hV : Vecs F V m.zmms) (hg : c.Good F ρ V)
    (p : Std.Rco Int64) (pc : Int64) {post : MachineState → Prop} (h : ∀ m', CKept m m' → Vecs F (c.held F ρ V) m'.zmms → post ⟨m', pc⟩) :
    (o.interp m p (fun s ↦ .done ⟨s, pc⟩) (fun a s ↦ .done ⟨s, a⟩)).All post := by
  unfold cop at hc
  split at hc
  · next w r a =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hc
    unfold COp.Good at hg
    dsimp only at hg
    split at hg
    · next o' ho' =>
      obtain ⟨hbits, hle, -⟩ := width_bytes w
      have hA : b.at m.regs.get64 = F.S + BitVec.ofInt 64 o' := Adr.at_eq hρ ho'
      obtain ⟨x, hx, hv⟩ := load_bytes hbits hle (show Mapped m.dmem (b.at m.regs.get64) w.bytes by rw [hA, hd]; exact mapped_at hF.mapS hg.1 hg.2)
      show (m.loadAvx ((a.interp (address_size := ⟨.W64⟩) m.regs p).zeroExtend 64) w (fun x s ↦ .done ⟨s.setAvxReg r x, pc⟩)).All post
      unfold MachineData.loadAvx
      rw [adr_interp hb, hx]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine access_all (.inl rfl) _ _ _ (h _ ⟨rfl, rfl, rfl⟩ ?_)
      unfold COp.held
      dsimp only
      rw [ho']
      refine hV.set r _ fun i hi ↦ ?_
      rw [hv i hi, hA, ofInt_add_ofNat, hd]
    · exact hg.elim
  · next w d s a =>
    split at hc
    · next hds =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hc
      unfold COp.Good at hg
      dsimp only at hg
      split at hg
      · next o' w' o'' ho' hs =>
        obtain ⟨g0, g1, he, rfl⟩ := hg
        subst he
        obtain ⟨hbits, hle, hpos⟩ := width_bytes w
        have hA : b.at m.regs.get64 = F.D + BitVec.ofInt 64 o'' := Adr.at_eq hρ ho'
        obtain ⟨x, hx, hv⟩ := load_bytes hbits hle (show Mapped m.dmem (b.at m.regs.get64) w.bytes by rw [hA, hd]; exact mapped_at hF.mapD g0 g1)
        have h8 : LaneWidth.W8.bits < w.bits := by cases w <;> decide
        show (m.loadAvx ((a.interp (address_size := ⟨.W64⟩) m.regs p).zeroExtend 64) w (fun x s' ↦ .done ⟨s'.setAvxReg d (BitVec.packedBinOp .W8
          (fun x y ↦ if x == y then .allOnes _ else 0) (s'.zmms.get s) x h8), pc⟩)).All post
        unfold MachineData.loadAvx
        rw [adr_interp hb, hx]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine access_all (.inl rfl) _ _ _ (h _ ⟨rfl, rfl, rfl⟩ ?_)
        unfold COp.held
        dsimp only
        rw [ho']
        refine hV.set d _ fun i hi ↦ ?_
        have e1 : zb ((m.zmms.get s).setWidth 512) i = (F.d0.get? (F.S + BitVec.ofInt 64 (o'' + i))).getD 0 := by
          rw [get_eq, zb_low (by omega), ← hds]
          exact hV _ _ _ hs i hi
        have e2 := hv i hi
        rw [hA, ofInt_add_ofNat, hd] at e2
        have hsame := same_getD (F := F) (j := o'' + i) (mapped_byte hF.mapD (by omega) (by omega)) (mapped_byte hF.mapS (by omega) (by omega))
        rw [zb_cmpeq _ _ h8 hi, e1, e2]
        exact ⟨fun h ↦ ite_eq_left (hsame.mp h).symm, fun h ↦ ite_eq_right fun e ↦ h (hsame.mpr e.symm)⟩
      · exact hg.elim
    · cases hc
  · next d a b =>
    cases hc
    unfold COp.Good at hg
    dsimp only at hg
    split at hg
    · next w1 P w2 Q ha hb =>
      obtain ⟨rfl, rfl⟩ := hg
      refine h _ ⟨rfl, rfl, rfl⟩ ?_
      unfold COp.held
      dsimp only
      rw [ha, hb]
      show Vecs F _ (m.zmms.set d ((m.zmms.get a : BitVec 256) &&& (m.zmms.get b : BitVec 256)))
      refine hV.set d _ fun i hi ↦ ?_
      have ea := hV _ _ _ ha i hi
      have eb := hV _ _ _ hb i hi
      have e : zb (((m.zmms.get a : BitVec 256) &&& (m.zmms.get b : BitVec 256)).setWidth 512) i = zb (m.zmms.get512 a.base) i &&& zb (m.zmms.get512 b.base) i := by
        rw [← zb_low (x := m.zmms.get512 a.base) (w := 256) (i := i) (by omega), ← zb_low (x := m.zmms.get512 b.base) (w := 256) (i := i) (by omega), ← zb_and, get_eq, get_eq]
        rw [← BitVec.setWidth_and, ← BitVec.setWidth_and]
        exact congrArg (fun z : BitVec 256 ↦ zb (z.setWidth 512) i) BitVec.setWidth_and
      rw [e]
      refine ⟨fun ⟨hP, hQ⟩ ↦ by rw [ea.1 hP, eb.1 hQ]; rfl, fun hn ↦ ?_⟩
      by_cases hP : P i
      · rw [ea.1 hP, eb.2 fun hQ ↦ hn ⟨hP, hQ⟩]; rfl
      · rw [ea.2 hP]; simp
    · exact hg.elim
  · cases hc
    exact h _ ⟨rfl, rfl, rfl⟩ hV
  · cases hc

end

/-! ## Masks -/

/-- **The lowest zero of a mask.** `x` is the mask, `y` agrees with `x + 1` in the low `c` bits, where it is not zero. Then the count of `y`'s trailing zeros is the index of a zero of `x`. -/
theorem first_zero {x c : Nat} {y : BitVec 32} (h : y.toNat % 2 ^ c = (x + 1) % 2 ^ c) (h0 : (x + 1) % 2 ^ c ≠ 0) : y.ctz.toNat < c ∧ x.testBit y.ctz.toNat = false := by
  have hy : y ≠ 0#32 := by rintro rfl; rw [← h] at h0; simp at h0
  have h1 : y.toNat.testBit y.ctz.toNat = true := BitVec.getLsbD_true_ctz_of_ne_zero hy
  have h2 : ∀ i < y.ctz.toNat, y.toNat.testBit i = false := fun i hi ↦ BitVec.getLsbD_false_of_lt_ctz hi
  generalize y.ctz.toNat = t at h1 h2
  have hb : ∀ i < c, y.toNat.testBit i = (x + 1).testBit i := fun i hi ↦ by
    have := congrArg (fun z : Nat ↦ z.testBit i) h
    simpa [Nat.testBit_mod_two_pow, hi] using this
  have htc : t < c := by
    refine Nat.lt_of_not_le fun hle ↦ h0 ?_
    rw [← h]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < c
    · rw [h2 i (by omega)]; simp
    · simp [hi]
  refine ⟨htc, ?_⟩
  have h3 : (x + 1) % 2 ^ (t + 1) = 2 ^ t := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < t
    · rw [← hb i (by omega), h2 i hi]
      simp [show ¬ t = i by omega]
    · by_cases he : t = i
      · subst he; rw [← hb t htc, h1]; simp
      · simp [he, show ¬ i < t + 1 by omega]
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  have h4 := Nat.div_add_mod (x + 1) (2 ^ (t + 1))
  rw [h3] at h4
  have h5 : x = 2 ^ (t + 1) * ((x + 1) / 2 ^ (t + 1)) + (2 ^ t - 1) := by omega
  rw [h5, Nat.testBit_two_pow_mul_add _ (by rw [Nat.pow_succ]; omega), Nat.testBit_two_pow_sub_one]
  simp

/-- A mask is full when its successor is zero. -/
theorem full_mask {x c : Nat} (hx : x < 2 ^ c) (h : (x + 1) % 2 ^ c = 0) {i : Nat} (hi : i < c) : x.testBit i = true := by
  have : x = 2 ^ c - 1 := by
    have := Nat.two_pow_pos c
    by_cases h' : x + 1 < 2 ^ c
    · rw [Nat.mod_eq_of_lt h'] at h; omega
    · omega
  rw [this, Nat.testBit_two_pow_sub_one]
  simp [hi]

/-- A mask whose successor has `c` low zero bits is full there. -/
theorem full_low {x c : Nat} (h : (x + 1) % 2 ^ c = 0) {i : Nat} (hi : i < c) : x.testBit i = true := by
  have h' : (x % 2 ^ c + 1) % 2 ^ c = 0 := by rw [← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have := full_mask (Nat.mod_lt x (Nat.two_pow_pos c)) h' hi
  rwa [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at this

/-! ## Numbers -/

theorem digits_inj : ∀ {l l' : List UInt8}, l.length = l'.length → Nat.ofBytes l = Nat.ofBytes l' → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, e => by
    have e : Nat.ofBytes l * 256 + a.toNat = Nat.ofBytes l' * 256 + b.toNat := e
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    rw [digits_inj (Nat.succ.inj h) (show Nat.ofBytes l = Nat.ofBytes l' by omega), UInt8.toNat_inj.mp (show a.toNat = b.toNat by omega)]

theorem ofBytes_lt (l : List UInt8) : Nat.ofBytes l < 2 ^ (8 * l.length) := by
  have h := (ofBytes_nonneg_lt l).2
  rw [ofBytes_natCast] at h
  exact_mod_cast h

theorem bytesOf_length (d : DataMem) (p : BitVec 64) (n : Nat) : (NativeRustcX64.bytesOf d p n).length = n := by simp [NativeRustcX64.bytesOf]

/-- The bytes at an offset are the same exactly when the strings are, there. -/
theorem bytes_eq (hF : F.Ok) {o : Int} {w : Nat} (h0 : 0 ≤ o) (hn : o + w ≤ F.n) :
    NativeRustcX64.bytesOf F.d0 (F.D + BitVec.ofInt 64 o) w = NativeRustcX64.bytesOf F.d0 (F.S + BitVec.ofInt 64 o) w ↔ ∀ i < w, F.same (o + i) := by
  have hs : ∀ i < w, (F.same (o + i) ↔ (F.d0.get? (F.D + BitVec.ofInt 64 o + BitVec.ofNat 64 i)).getD 0 = (F.d0.get? (F.S + BitVec.ofInt 64 o + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    rw [ofInt_add_ofNat, ofInt_add_ofNat]
    exact same_getD (mapped_byte hF.mapD (by omega) (by omega)) (mapped_byte hF.mapS (by omega) (by omega))
  unfold NativeRustcX64.bytesOf
  constructor
  · intro h i hi
    rw [hs i hi]
    have := congrArg (fun l : List UInt8 ↦ l[i]?) h
    simpa [hi] using this
  · intro h
    exact List.map_congr_left fun i hi ↦ (hs i (List.mem_range.mp hi)).mp (h i (List.mem_range.mp hi))

theorem ofInt_sub' (a b : Int) : BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  have h := BitVec.ofInt_add (n := 64) (a - b) b
  rw [Int.sub_add_cancel] at h
  rw [h, BitVec.add_sub_cancel]

theorem sub_cancel_left' (d a b : BitVec 64) : d + a - (d + b) = a - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  have : d + a + -(d + b) = a - b := by bv_omega
  rw [this, BitVec.sub_eq_add_neg]

theorem zext_zext {n : Nat} (hn : n ≤ 32) (a : BitVec n) : (a.setWidth 32).setWidth 64 = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := Nat.pow_le_pow_right (show 2 > 0 by decide) hn
  simp only [BitVec.toNat_setWidth]
  omega

/-- Bit `i` of the reversed number. -/
theorem swap32_bit (x : BitVec 32) {i : Nat} (hi : i < 32) : (bswap32 x).getLsbD i = x.getLsbD (8 * (3 - i / 8) + i % 8) := by
  iterate 32
    rcases i with _ | i
    · simp only [bswap32, BitVec.take, BitVec.drop, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      simp
  omega

theorem swap32 (x : BitVec 32) : bswap32 (bswap32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [swap32_bit _ hi, swap32_bit _ (by omega)]
  congr 1
  omega

/-- Bit `i` of the reversed number. -/
theorem swap64_bit (x : BitVec 64) {i : Nat} (hi : i < 64) : (bswap64 x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  iterate 64
    rcases i with _ | i
    · simp only [bswap64, BitVec.take, BitVec.drop, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      simp
  omega

theorem swap64 (x : BitVec 64) : bswap64 (bswap64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [swap64_bit _ hi, swap64_bit _ (by omega)]
  congr 1
  omega

/-- The numbers are equal exactly when the bytes are. -/
theorem num_eq {p q : BitVec 64} {w : Width} {be : Bool} (hbe : be = true → w = .W32 ∨ w = .W64) : F.num p w be = F.num q w be ↔ NativeRustcX64.bytesOf F.d0 p w.bytes = NativeRustcX64.bytesOf F.d0 q w.bytes := by
  refine ⟨fun h ↦ ?_, fun h ↦ by unfold Frame.num; rw [h]⟩
  have hb := wbytes w
  have hw : w.bits ≤ 64 := by cases w <;> decide
  unfold Frame.num at h
  dsimp only at h
  have inj : ∀ {a b : BitVec w.bits}, a.setWidth 64 = b.setWidth 64 → a = b := fun {a b} h ↦ by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth_of_le hw, BitVec.toNat_setWidth_of_le hw] at this
    exact BitVec.eq_of_toNat_eq this
  have h := inj h
  have swap : be = true → ∀ {a b : BitVec w.bits}, a.byteSwap = b.byteSwap → a = b := fun ht {a b} h ↦ by
    rcases hbe ht with rfl | rfl
    · have h : bswap32 a = bswap32 b := by rw [← byteSwap_W32, ← byteSwap_W32]; exact h
      rw [← swap32 a, h, swap32 b]
    · have h : bswap64 a = bswap64 b := by rw [← byteSwap_W64, ← byteSwap_W64]; exact h
      rw [← swap64 a, h, swap64 b]
  have h : BitVec.ofNat w.bits (Nat.ofBytes (NativeRustcX64.bytesOf F.d0 p w.bytes)) = BitVec.ofNat w.bits (Nat.ofBytes (NativeRustcX64.bytesOf F.d0 q w.bytes)) := by
    cases be with
    | false => exact h
    | true => exact swap rfl h
  have h := congrArg BitVec.toNat h
  have l1 := ofBytes_lt (NativeRustcX64.bytesOf F.d0 p w.bytes)
  have l2 := ofBytes_lt (NativeRustcX64.bytesOf F.d0 q w.bytes)
  rw [bytesOf_length, ← hb.1] at l1 l2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h
  exact digits_inj (by rw [bytesOf_length, bytesOf_length]) h

/-! ## The state in a block -/

section
variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {k i j : Nat} {m : MachineData} {st : MachineState} {R : MachineState → Prop}

theorem CAt.conv (h : CAt F m k i ρ V st) (hρ : ρ'.Ok F st.data.regs.get64) : CAt F m k i ρ' V st := ⟨h.pc, h.rsp, h.saved, h.dmem, h.df, hρ, h.vecs⟩

/-- The same state for a frame of another length. -/
theorem CAt.len (h : CAt F m k i ρ V st) (n : Nat) : CAt { F with n := n } m k i ρ V st :=
  ⟨h.pc, h.rsp, h.saved, h.dmem, h.df, h.roles, h.vecs⟩

/-- **A run of loads, comparisons and conjunctions.** -/
theorem CAt.ops (hF : F.Ok) (hp : Placed code k) : ∀ {ds : List Directive} {ops : List COp} {i : Nat} {V : VVs} {st : MachineState}, (code.drop i).take ds.length = ds → ds.mapM cop = some ops →
    CAt F m k i ρ V st → CGoods F ρ ops V → (∀ st', CAt F m k (i + ops.length) ρ (cheld F ρ ops V) st' → st'.data.regs = st.data.regs → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st
  | [], ops, i, V, st, _, hv, h, _, hR => by
    cases hv
    exact hR st h rfl
  | d :: ds, ops, i, V, st, hd, hv, h, hg, hR => by
    rw [List.mapM_cons] at hv
    obtain ⟨o, ho, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨os, hos, hv⟩ := Option.bind_eq_some_iff.mp hv
    cases hv
    obtain ⟨m0, pc⟩ := st
    obtain rfl : pc = _ := h.pc
    have hlt : i < code.length := by
      refine Nat.lt_of_not_le fun hle ↦ ?_
      rw [List.drop_eq_nil_of_le hle] at hd
      cases hd
    rw [List.drop_eq_getElem_cons hlt] at hd
    simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at hd
    have hc : code[i]? = some d := by rw [List.getElem?_eq_getElem hlt, hd.1]
    refine Eventually.bind (Host.eventually_of_interp (one_at hp hc) (post := fun s ↦ CAt F m k (i + 1) ρ (o.held F ρ V) s ∧ s.data.regs = m0.regs)
      (cop_all ho hF h.dmem h.roles h.vecs hg.1 _ _ fun m' hk hv ↦ ⟨⟨rfl, by rw [hk.regs]; exact h.rsp, by rw [hk.regs]; exact h.saved, hk.dmem.trans h.dmem, hk.df.trans h.df, by rw [hk.regs]; exact h.roles, hv⟩, hk.regs⟩)) ?_
    rintro st1 ⟨h1, e1⟩
    refine CAt.ops hF hp hd.2 hos h1 hg.2 fun st' h' e' ↦ hR st' ?_ (e'.trans e1)
    rw [show i + (o :: os).length = i + 1 + os.length by rw [List.length_cons]; omega]
    exact h'

/-- **A stretch of other instructions**: where its symbolic state leads. -/
theorem CAt.next (h : CAt F m k i ρ V st) {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine st.data []) S st'.data) (hq : Quiet st.data st'.data) (hk : keepsC S = true)
    (hpc : st'.pc = Host.addrOf (k + j)) (hρ : ρ'.Ok F st'.data.regs.get64) : CAt F m k j ρ' V st' := by
  have hk' : ∀ r, (calleeSaved r || decide (r = .rsp)) = true → st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ by
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hk).2 r (mem_allRegs r)
    rw [hr] at this
    exact hm.regs r _ (by simpa using this)
  exact ⟨hpc, (hk' _ rfl).trans h.rsp, fun r hr ↦ (hk' r (by rw [hr]; rfl)).trans (h.saved r hr), hq.dmem.trans h.dmem, hq.df.trans h.df, hρ, fun r w v hr ↦ by rw [hq.zmms r]; exact h.vecs r w v hr⟩

/-- **The mask of a comparison.** -/
theorem CAt.mask (h : CAt F m k i ρ V st) (hp : Placed code k) {q : Reg64} {w : AvxWidth} {r : AvxReg w} (hd : code[i]? = some (mskb q r)) {P : Nat → Prop} (hv : V r.base = some (w.bytes, .eqs P))
    (hw : w.bytes ≤ 32) (hq : scratch q = true ∨ q = .rax) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [q] fun x ↦ decide (p.1 ≠ x)) = ρ')
    (hR : ∀ st', CAt F m k (i + 1) ρ' V st' → (∀ x, x ≠ q → st'.data.regs.get64 x = st.data.regs.get64 x) → (st'.data.regs.get64 q).toNat < 2 ^ w.bytes →
      (∀ t < w.bytes, (st'.data.regs.get64 q).toNat.testBit t = true ↔ P t) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨m0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ s = ⟨m0.setReg (.low q .W32) ((m0.zmms.get r).signBits 8), Host.addrOf (k + i + 1)⟩) rfl) ?_
  rintro _ rfl
  have hb := width_bytes w
  have hne : ∀ x, x ≠ q → (m0.regs.set (.low q .W32) ((m0.zmms.get r).signBits 8)).get64 x = m0.regs.get64 x := fun x hx ↦ get_set_ne _ hx .W32 _
  have hx : (m0.regs.set (.low q .W32) ((m0.zmms.get r).signBits 8)).get64 q = ((m0.zmms.get r).signBits 8).setWidth 64 := get64_set64_self _ _ _
  have hbit : ∀ t < 32, ((m0.zmms.get r).signBits 8).getLsbD t = (decide (t < w.bytes) && ((m0.zmms.get r).lane 8 t).msb) := fun t ht ↦ by
    have : ((m0.zmms.get r).signBits 8).getLsbD t = (decide (t < w.bits / 8) && _) := signBits_bit (c := 8) (m0.zmms.get r) (w.bits / 8) t (by omega) ht
    rwa [show w.bits / 8 = w.bytes by omega] at this
  have hmsb : ∀ t < w.bytes, ((m0.zmms.get r).lane 8 t).msb = true ↔ P t := fun t ht ↦ by
    have e := h.vecs r.base w.bytes (.eqs P) hv t ht
    have e2 : zb (m0.zmms.get512 r.base) t = UInt8.ofNat ((m0.zmms.get r).lane 8 t).toNat := by
      rw [← zb_low (w := w.bits) (by omega), ← get_eq, zb_lane _ (by omega) (by omega)]
    have hl := ((m0.zmms.get r).lane 8 t).isLt
    rw [BitVec.msb_eq_true_iff_two_mul_ge]
    by_cases hP : P t
    · have e := e.1 hP
      rw [e2] at e
      have e := congrArg UInt8.toNat e
      simp only [UInt8.toNat_ofNat'] at e
      have e : ((m0.zmms.get r).lane 8 t).toNat % 2 ^ 8 = 255 := e
      exact ⟨fun _ ↦ hP, fun _ ↦ by omega⟩
    · have e := e.2 hP
      rw [e2] at e
      have e := congrArg UInt8.toNat e
      simp only [UInt8.toNat_ofNat'] at e
      have e : ((m0.zmms.get r).lane 8 t).toNat % 2 ^ 8 = 0 := e
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h hP⟩
  have hnat : (((m0.zmms.get r).signBits 8).setWidth 64).toNat = ((m0.zmms.get r).signBits 8).toNat := by
    rw [BitVec.toNat_setWidth]
    have := ((m0.zmms.get r).signBits 8).isLt
    omega
  have hs : ∀ x, scratch x = false → x ≠ .rax → x ≠ q := fun x h1 h2 h3 ↦ by
    subst h3
    rcases hq with hq | hq
    · rw [hq] at h1; cases h1
    · exact h2 hq
  refine hR _ ⟨rfl, (hne _ (hs _ rfl (by decide))).trans h.rsp, fun x hx ↦ (hne x (hs x (by simp [scratch, hx]) (by rintro rfl; cases hx))).trans (h.saved x hx), h.dmem, h.df,
    Roles.Ok.keep h.roles [q] (fun x hx ↦ hne x (by simpa using hx)) hρ, h.vecs⟩ hne ?_ fun t ht ↦ ?_
  · show ((m0.regs.set (.low q .W32) ((m0.zmms.get r).signBits 8)).get64 q).toNat < _
    rw [hx, hnat]
    apply Nat.lt_pow_two_of_testBit
    intro t ht
    by_cases h32 : t < 32
    · have := hbit t h32
      rw [decide_eq_false (by omega), Bool.false_and] at this
      exact this
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ((m0.zmms.get r).signBits 8).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  · show ((m0.regs.set (.low q .W32) ((m0.zmms.get r).signBits 8)).get64 q).toNat.testBit t = true ↔ _
    rw [hx, hnat, ← hmsb t ht]
    have := hbit t (by omega)
    rw [decide_eq_true ht, Bool.true_and] at this
    rw [← this]
    rfl

/-- **A load of a number** from one of the strings. -/
theorem CAt.lload (h : CAt F m k i ρ V st) (hp : Placed code k) (hF : F.Ok) {w : Width} {r : Reg64} {a : Adr} {be : Bool} {v : Val} (hs : code[i]?.bind lop = some (w, r, a, be))
    (ha : a.val ρ = some v) {o : Int} (hv : v = .src o ∨ v = .dst o) (h0 : 0 ≤ o) (hn : o + w.bytes ≤ F.n) (hq : scratch r = true ∨ r = .rax)
    (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [r] fun x ↦ decide (p.1 ≠ x)) = ρ')
    (hR : ∀ st', CAt F m k (i + 1) ρ' V st' → (∀ x, x ≠ r → st'.data.regs.get64 x = st.data.regs.get64 x) → st'.data.regs.get64 r = F.num (v.val F) w be →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨m0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have hA : a.at m0.regs.get64 = v.val F := Adr.at_eq h.roles ha
  have hmap : Mapped m0.dmem (v.val F) w.bytes := by
    rw [show m0.dmem = F.d0 from h.dmem]
    rcases hv with rfl | rfl
    · exact mapped_at hF.mapS h0 hn
    · exact mapped_at hF.mapD h0 hn
  have hload : Mem.loadInt m0.dmem (v.val F) w.bytes = some (Nat.ofBytes (NativeRustcX64.bytesOf F.d0 (v.val F) w.bytes) : Int) := by
    rw [loadInt_of_get? _ _ _ (fun i ↦ (F.d0.get? (v.val F + BitVec.ofNat 64 i)).getD 0) (fun i hi ↦ by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap i hi)
      rw [hb, ← show m0.dmem = F.d0 from h.dmem, hb]; rfl), ofBytes_natCast]
    rfl
  -- the step for a register that gets the number
  have fin : ∀ regs' : Reg64s, (∀ x, x ≠ r → regs'.get64 x = m0.regs.get64 x) → regs'.get64 r = F.num (v.val F) w be → Eventually (step1 Host.exe) R ⟨{ m0 with regs := regs' }, Host.addrOf (k + (i + 1))⟩ := fun regs' h1 h2 ↦ by
    have hs : ∀ x, scratch x = false → x ≠ .rax → x ≠ r := fun x g1 g2 g3 ↦ by
      subst g3
      rcases hq with hq | hq
      · rw [hq] at g1; cases g1
      · exact g2 hq
    exact hR _ ⟨rfl, (h1 _ (hs _ rfl (by decide))).trans h.rsp, fun x hx ↦ (h1 x (hs x (by simp [scratch, hx]) (by rintro rfl; cases hx))).trans (h.saved x hx), h.dmem, h.df,
      Roles.Ok.keep h.roles [r] (fun x hx ↦ h1 x (by simpa using hx)) hρ, h.vecs⟩ h1 h2
  have load : ∀ {ret : w.type → MachineData → Effects} {post : MachineState → Prop}, (ret (BitVec.ofNat w.bits (Nat.ofBytes (NativeRustcX64.bytesOf F.d0 (v.val F) w.bytes))) m0).All post →
      (m0.load (a.at m0.regs.get64) w ret).All post := fun {ret post} hret ↦ by
    unfold MachineData.load
    rw [hA, hload]
    dsimp only
    refine access_all (.inl rfl) _ _ _ ?_
    rw [show (BitVec.ofInt w.bits (Nat.ofBytes (NativeRustcX64.bytesOf F.d0 (v.val F) w.bytes) : Int)) = BitVec.ofNat w.bits _ from BitVec.ofInt_natCast ..]
    exact hret
  unfold lop at hs
  split at hs
  · next w0 r0 a0 =>
    split at hs
    · next hw =>
      obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hs
      cases he
      refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ ∃ g' : Reg64s, s = ⟨{ m0 with regs := g' }, Host.addrOf (k + i + 1)⟩ ∧
        (∀ x, x ≠ r → g'.get64 x = m0.regs.get64 x) ∧ g'.get64 r = F.num (v.val F) w false) ?_) (by rintro _ ⟨g', rfl, h1, h2⟩; exact fin g' h1 h2)
      change ((Operation.movzx (.reg (.low r .W32)) (.mem a0) : Operation .W32).interp (address_size := ⟨.W64⟩) _ m0 _ _).All _
      unfold Operation.interp
      dsimp only [RegOrMem.interp, MachineData.set]
      rw [adr_interp hb]
      refine load ⟨_, rfl, fun x hx ↦ get_set_ne _ hx .W32 _, ?_⟩
      show ((m0.regs.set64 r _).get64 r) = _
      rw [get64_set64_self]
      exact zext_zext hw _
    · cases hs
  · next r0 a0 =>
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ ∃ g' : Reg64s, s = ⟨{ m0 with regs := g' }, Host.addrOf (k + i + 1)⟩ ∧
      (∀ x, x ≠ r → g'.get64 x = m0.regs.get64 x) ∧ g'.get64 r = F.num (v.val F) .W32 true) ?_) (by rintro _ ⟨g', rfl, h1, h2⟩; exact fin g' h1 h2)
    change ((Operation.movbe (.reg (.low r .W32)) (.regOrMem (.mem a0)) : Operation .W32).interp (address_size := ⟨.W64⟩) _ m0 _ _).All _
    unfold Operation.interp
    dsimp only [Operand.interp, RegOrMem.interp, MachineData.set]
    rw [adr_interp hb]
    exact load ⟨_, rfl, fun x hx ↦ get_set_ne _ hx .W32 _, get64_set64_self _ _ _⟩
  · next r0 a0 =>
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ ∃ g' : Reg64s, s = ⟨{ m0 with regs := g' }, Host.addrOf (k + i + 1)⟩ ∧
      (∀ x, x ≠ r → g'.get64 x = m0.regs.get64 x) ∧ g'.get64 r = F.num (v.val F) .W64 true) ?_) (by rintro _ ⟨g', rfl, h1, h2⟩; exact fin g' h1 h2)
    change ((Operation.movbe (.reg (.low r .W64)) (.regOrMem (.mem a0)) : Operation .W64).interp (address_size := ⟨.W64⟩) _ m0 _ _).All _
    unfold Operation.interp
    dsimp only [Operand.interp, RegOrMem.interp, MachineData.set]
    rw [adr_interp hb]
    refine load ⟨_, rfl, fun x hx ↦ get_set_ne _ hx .W64 _, (get64_set64_self _ _ _).trans ?_⟩
    exact (BitVec.setWidth_eq _).symm
  · cases hs

/-- **The return**, with EAX as the comparison says. -/
theorem CAt.ret (h : CAt F m k i ρ V st) (hp : Placed code k) {ds : List Directive} (hds : ds = vzRet ∨ ds = ret1) (hi : (code.drop i).take ds.length = ds) (hstk : StackOk m 0) (hd : F.d0 = m.dmem)
    (hz : (st.data.regs.get64 .rax).setWidth 32 = 0#32 ↔ ∀ j : Int, 0 ≤ j → j < F.n → F.same j) : Eventually (step1 Host.exe) (CPost m F) st := by
  have hin : ds.IsInfixAt Host.prog (k + i) := by
    have : ds.IsInfixAt code i := by rw [← hi]; exact List.take_prefix _ _
    exact this.trans hp.1 (by rcases hds with rfl | rfl <;> decide)
  have hx : exec ds sRet = some (sEnd, .ret (.load 0 0 8)) := by rcases hds with rfl | rfl <;> decide +kernel
  have hmem : st.data.dmem = m.dmem := h.dmem.trans hd
  have hmap : Mapped st.data.dmem (rspOf m) 8 := fun i hi ↦ by
    have := hstk.2.2 i (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 0 = rspOf m from BitVec.sub_zero _, ← hmem] at this
  let env := Env.ofMachine st.data [(rspOf m, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hstk.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sRet st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨show st.data.regs.get64 .rsp = (Sym.ptr 0 0).eval env by simp [Sym.eval, env, h.rsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 0) (n := 8) rfl (by decide) (by decide)
  refine exec_at hin hx hwf (fun _ h => nomatch h) h.pc hm fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = m.dmem := (hm'.dmem_eq hwf rfl).trans hmem
  have hs' := Match.saved hm hm' hwf rfl (by decide)
  refine ⟨?_, ?_, by rw [show reg st'.data .rax = st.data.regs.get64 .rax from Match.reg_eq hm hm' rfl rfl]; exact hz, hd', ⟨fun r hr ↦ (hs'.1 r hr).trans (h.saved r hr), fun p hp ↦ by rw [hd']; exact hp⟩, hm'.df.trans h.df⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 0 = rspOf m := by simp [env]
    rw [hb, hmem] at hread
    exact (retOf_of_loadInt hread).symm
  · have h := hm'.regs .rsp (.ptr 0 8) rfl
    simp only [Sym.eval, env, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h
    exact h

/-- **A stretch of other instructions** with one end. -/
theorem CAt.one (h : CAt F m k i ρ V st) (hp : Placed code k) {cuts : List Nat} {S : SState} {cs : List (SBool × Bool)} (hw : run code jt cuts i gprInit = some [⟨cs, S, .at j⟩]) (hS : keepsC S = true)
    (hρ : ∀ g : Reg64 → BitVec 64, (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine st.data [])) → ρ'.Ok F g)
    (hR : ∀ st', CAt F m k j ρ' V st' → (∀ r v, S.reg r = some v → st'.data.regs.get64 r = v.eval (Env.ofMachine st.data [])) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  walk0 hp hw (by simp [(Bool.and_eq_true_iff.mp hS).1]) ⟨trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ hR _ (h.next h'.1 hq hS h'.2.2 (hρ _ h'.1.regs)) h'.1.regs, trivial⟩

/-- **A stretch that ends in a branch**, with other values on its two ways. -/
theorem CAt.branch2 (h : CAt F m k i ρ V st) (hp : Placed code k) {cuts : List Nat} {S1 S2 : SState} {c : SBool} {j1 j2 : Nat}
    (hw : run code jt cuts i gprInit = some [⟨[(c, true)], S1, .at j1⟩, ⟨[(c, false)], S2, .at j2⟩]) (hS : (keepsC S1 && keepsC S2) = true)
    (hρ : ∀ S, S = S1 ∨ S = S2 → ∀ g : Reg64 → BitVec 64, (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine st.data [])) → ρ'.Ok F g)
    (h1 : c.eval (Env.ofMachine st.data []) = true → ∀ st', CAt F m k j1 ρ' V st' → (∀ r v, S1.reg r = some v → st'.data.regs.get64 r = v.eval (Env.ofMachine st.data [])) → Eventually (step1 Host.exe) R st')
    (h2 : c.eval (Env.ofMachine st.data []) = false → ∀ st', CAt F m k j2 ρ' V st' → (∀ r v, S2.reg r = some v → st'.data.regs.get64 r = v.eval (Env.ofMachine st.data [])) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.mp hS
  exact walk0 hp hw (by simp [(Bool.and_eq_true_iff.mp k1).1, (Bool.and_eq_true_iff.mp k2).1]) ⟨trivial, trivial, trivial⟩ h.pc
    ⟨fun st' h' hq ↦ h1 h'.2.1.1 _ (h.next h'.1 hq k1 h'.2.2 (hρ _ (.inl rfl) _ h'.1.regs)) h'.1.regs,
      fun st' h' hq ↦ h2 h'.2.1.1 _ (h.next h'.1 hq k2 h'.2.2 (hρ _ (.inr rfl) _ h'.1.regs)) h'.1.regs, trivial⟩

/-- A stretch that ends in a branch. -/
theorem CAt.branch (h : CAt F m k i ρ V st) (hp : Placed code k) {cuts : List Nat} {S : SState} {c : SBool} {j1 j2 : Nat}
    (hw : run code jt cuts i gprInit = some [⟨[(c, true)], S, .at j1⟩, ⟨[(c, false)], S, .at j2⟩]) (hS : keepsC S = true)
    (hρ : ∀ g : Reg64 → BitVec 64, (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine st.data [])) → ρ'.Ok F g)
    (h1 : c.eval (Env.ofMachine st.data []) = true → ∀ st', CAt F m k j1 ρ' V st' → (∀ r v, S.reg r = some v → st'.data.regs.get64 r = v.eval (Env.ofMachine st.data [])) → Eventually (step1 Host.exe) R st')
    (h2 : c.eval (Env.ofMachine st.data []) = false → ∀ st', CAt F m k j2 ρ' V st' → (∀ r v, S.reg r = some v → st'.data.regs.get64 r = v.eval (Env.ofMachine st.data [])) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  h.branch2 hp hw (by rw [hS]; rfl) (fun S' hS' ↦ by rcases hS' with rfl | rfl <;> exact hρ) h1 h2

/-- Another register's role. -/
theorem CAt.add (h : CAt F m k i ρ V st) {r : Reg64} {v : Val} (hr : st.data.regs.get64 r = v.val F) : CAt F m k i ((r, v) :: ρ) V st := h.conv ⟨hr, h.roles⟩

/-- The registers of `ρ` are as before. -/
@[expose] def keepsρ (S : SState) (ρ : Roles) : Bool := ρ.all fun p ↦ S.reg p.1 == some (.reg p.1)

theorem kept {S : SState} {d : MachineData} (h : ρ.Ok F d.regs.get64) (hk : keepsρ S ρ = true) {g : Reg64 → BitVec 64} (hg : ∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine d [])) : ρ.Ok F g := by
  induction ρ with
  | nil => trivial
  | cons p ρ ih =>
    simp only [keepsρ, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨(hg _ _ hk.1).trans h.1, ih h.2 hk.2⟩

/-- `P` fails at the index that `tzcnt` of `x` gives, and that is less than `w`. -/
@[expose] def Miss (P : Nat → Prop) (w : Nat) (x : BitVec 64) : Prop := (x.setWidth 32).ctz.toNat < w ∧ ¬ P (x.setWidth 32).ctz.toNat

/-- **The mask of a comparison, and the branch on it.** `f` is what the code makes of the mask: its successor, in the low `c` bits, which are those that the branch looks at. -/
theorem CAt.test (h : CAt F m k i ρ V st) (hp : Placed code k) {q : Reg64} {w : AvxWidth} {r : AvxReg w} (hd : code[i]? = some (mskb q r)) {P : Nat → Prop} (hv : V r.base = some (w.bytes, .eqs P))
    (hw : w.bytes ≤ 32) (hq : scratch q = true ∨ q = .rax) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [q] fun x ↦ decide (p.1 ≠ x)) = ρ') {cuts : List Nat} {S : SState} {b : SBool} {e : Sym} {jd js c : Nat}
    {ρ1 : Roles} (hrun : run code jt cuts (i + 1) gprInit = some [⟨[(b, true)], S, .at jd⟩, ⟨[(b, false)], S, .at js⟩]) (hS : keepsC S = true) (he : S.reg q = some e) (hc : c ≤ w.bytes) {f : Nat → Nat}
    (hf : ∀ x < 2 ^ w.bytes, f x < 2 ^ 32 ∧ f x % 2 ^ c = (x + 1) % 2 ^ c)
    (hb : ∀ d : MachineData, ρ'.Ok F d.regs.get64 → (d.regs.get64 q).toNat < 2 ^ w.bytes →
      (b.eval (Env.ofMachine d []) = true ↔ ((d.regs.get64 q).toNat + 1) % 2 ^ c ≠ 0) ∧ (e.eval (Env.ofMachine d [])).toNat = f (d.regs.get64 q).toNat)
    (hρ1 : ∀ (d : MachineData) (g : Reg64 → BitVec 64), ρ'.Ok F d.regs.get64 → (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine d [])) → ρ1.Ok F g)
    (hdiff : ∀ st', CAt F m k jd ρ1 V st' → Miss P c (st'.data.regs.get64 q) → Eventually (step1 Host.exe) R st')
    (hsame : ∀ st', CAt F m k js ρ1 V st' → (∀ t < c, P t) → (∃ x, x < 2 ^ w.bytes ∧ (x + 1) % 2 ^ c = 0 ∧ (st'.data.regs.get64 q).toNat = f x) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine h.mask hp hd hv hw hq hρ fun st1 h1 _ hx hP ↦ ?_
  obtain ⟨hb1, hb2⟩ := hb _ h1.roles hx
  refine h1.branch hp hrun hS (hρ1 _ · h1.roles) (fun hc1 st2 h2 g2 ↦ hdiff st2 h2 ?_) (fun hc1 st2 h2 g2 ↦ hsame st2 h2 (fun t ht ↦ ?_) ⟨_, hx, ?_, (congrArg BitVec.toNat (g2 _ _ he)).trans hb2⟩)
  · have e1 := (congrArg BitVec.toNat (g2 _ _ he)).trans hb2
    have hfx := hf _ hx
    have := first_zero (y := (st2.data.regs.get64 q).setWidth 32) (x := (st1.data.regs.get64 q).toNat) (c := c) (by rw [BitVec.toNat_setWidth, e1, Nat.mod_eq_of_lt hfx.1]; exact hfx.2) (hb1.mp hc1)
    refine ⟨this.1, fun hp ↦ ?_⟩
    rw [(hP _ (by omega)).mpr hp] at this
    cases this.2
  · have h0 : ((st1.data.regs.get64 q).toNat + 1) % 2 ^ c = 0 := Classical.byContradiction fun h ↦ by rw [hb1.mpr h] at hc1; cases hc1
    exact (hP t (by omega)).mp (full_low h0 ht)
  · exact Classical.byContradiction fun h ↦ by rw [hb1.mpr h] at hc1; cases hc1

/-- `inc` of a mask of 32 bits, and the branch on it. -/
theorem inc_ok {q : Reg64} {d : MachineData} : ((SBool.not (.cmp .eq .W32 (.bin .add .W32 (.reg q) (.lit 1)) (.lit 0))).eval (Env.ofMachine d []) = true ↔ ((d.regs.get64 q).toNat + 1) % 2 ^ 32 ≠ 0) ∧
    ((Sym.bin .add .W32 (.reg q) (.lit 1)).eval (Env.ofMachine d [])).toNat = ((d.regs.get64 q).toNat + 1) % 2 ^ 32 := by
  have e : ((Sym.bin .add .W32 (.reg q) (.lit 1)).eval (Env.ofMachine d [])).toNat = ((d.regs.get64 q).toNat + 1) % 2 ^ 32 := by
    rw [add32]
    show ((d.regs.get64 q).toNat % 2 ^ 32 + 1 % 2 ^ 64 % 2 ^ 32) % 2 ^ 32 = _
    omega
  refine ⟨?_, e⟩
  rw [jne32, e, decide_eq_true_eq, Nat.mod_mod]

/-- **The test of 32 bytes**: `vpmovmskb`, `inc`, `jne`. On, the register is zero. -/
theorem CAt.test32 (h : CAt F m k i ρ V st) (hp : Placed code k) {q : Reg64} {r : AvxReg .W256} (hd : code[i]? = some (mskb q r)) {P : Nat → Prop} (hv : V r.base = some (32, .eqs P))
    (hq : scratch q = true ∨ q = .rax) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [q] fun x ↦ decide (p.1 ≠ x)) = ρ') {cuts : List Nat} {S : SState} {jd js : Nat}
    {ρ1 : Roles} (hrun : run code jt cuts (i + 1) gprInit = some [⟨[(.not (.cmp .eq .W32 (.bin .add .W32 (.reg q) (.lit 1)) (.lit 0)), true)], S, .at jd⟩,
      ⟨[(.not (.cmp .eq .W32 (.bin .add .W32 (.reg q) (.lit 1)) (.lit 0)), false)], S, .at js⟩]) (hS : (keepsC S && S.reg q == some (.bin .add .W32 (.reg q) (.lit 1))) = true)
    (hρ1 : ∀ (d : MachineData) (g : Reg64 → BitVec 64), ρ'.Ok F d.regs.get64 → (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine d [])) → ρ1.Ok F g)
    (hdiff : ∀ st', CAt F m k jd ρ1 V st' → Miss P 32 (st'.data.regs.get64 q) → Eventually (step1 Host.exe) R st')
    (hsame : ∀ st', CAt F m k js ((q, .num 0) :: ρ1) V st' → (∀ t < 32, P t) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  rw [Bool.and_eq_true, beq_iff_eq] at hS
  refine h.test (w := .W256) hp hd hv (Nat.le_refl _) hq hρ hrun hS.1 hS.2 (c := 32) (Nat.le_refl _) (f := fun x ↦ (x + 1) % 2 ^ 32) (fun x _ ↦ ⟨Nat.mod_lt _ (by decide), Nat.mod_mod _ _⟩)
    (fun d _ _ ↦ inc_ok) hρ1 hdiff fun st' h' hP ⟨x, _, h0, h1⟩ ↦ hsame st' (h'.add (num_of (h1.trans h0))) hP

/-- `tzcnt`. -/
theorem ctz_eval {q : Reg64} {d : MachineData} : ((Sym.un .ctz .W32 (.reg q)).eval (Env.ofMachine d [])).toNat = ((d.regs.get64 q).setWidth 32).ctz.toNat := by
  show (ext .W32 (low .W32 (d.regs.get64 q)).ctz).toNat = _
  rw [ex32]
  rfl

/-- EAX after the difference of two numbers. -/
theorem sub_zero {d : MachineData} {x : BitVec 64} (hx : x = (Sym.bin .sub .W32 (.reg .rax) (.reg .rcx)).eval (Env.ofMachine d [])) (h1 : (d.regs.get64 .rax).toNat < 2 ^ 32)
    (h2 : (d.regs.get64 .rcx).toNat < 2 ^ 32) : x.setWidth 32 = 0#32 ↔ d.regs.get64 .rax = d.regs.get64 .rcx := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth, hx, sub32]
  show _ % 2 ^ 32 % 2 ^ 32 = 0 ↔ _
  change (2 ^ 32 - (d.regs.get64 .rcx).toNat % 2 ^ 32 + (d.regs.get64 .rax).toNat % 2 ^ 32) % 2 ^ 32 % 2 ^ 32 = 0 ↔ _
  omega

omit [Host] in
theorem num_lt {p : BitVec 64} {w : Width} {be : Bool} : (F.num p w be).toNat < 2 ^ w.bits := by
  unfold Frame.num
  dsimp only
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

omit [Host] in
/-- Two numbers are equal when the strings are the same there. -/
theorem num_same (hF : F.Ok) {o : Int} {w : Width} {be : Bool} (hbe : be = true → w = .W32 ∨ w = .W64) (h0 : 0 ≤ o) (hn : o + w.bytes ≤ F.n) :
    F.num ((Val.dst o).val F) w be = F.num ((Val.src o).val F) w be ↔ ∀ i < w.bytes, F.same (o + i) := (num_eq hbe).trans (bytes_eq hF h0 hn)

/-- `sub %ecx,%eax` and the return, with one byte of each string in EAX and ECX. -/
theorem CAt.sub_ret (h : CAt F m k i ρ V st) (hp : Placed code k) (hF : F.Ok) {j : Int} (h0 : 0 ≤ j) (hn : j < F.n) (ha : st.data.regs.get64 .rax = F.num ((Val.dst j).val F) .W8 false)
    (hc : st.data.regs.get64 .rcx = F.num ((Val.src j).val F) .W8 false) (hj : F.same j ↔ ∀ j : Int, 0 ≤ j → j < F.n → F.same j) {cuts : List Nat} {S : SState}
    (hw : run code jt cuts i gprInit = some [⟨[], S, .at (i + 1)⟩]) (hS : (keepsC S && S.reg .rax == some (.bin .sub .W32 (.reg .rax) (.reg .rcx))) = true)
    {ds : List Directive} (hds : ds = vzRet ∨ ds = ret1) (hi : (code.drop (i + 1)).take ds.length = ds) (hstk : StackOk m 0) (hd : F.d0 = m.dmem) : Eventually (step1 Host.exe) (CPost m F) st := by
  rw [Bool.and_eq_true, beq_iff_eq] at hS
  refine h.one (ρ' := []) hp hw hS.1 (fun _ _ ↦ trivial) fun st1 h1 g1 ↦ h1.ret hp hds hi hstk hd ?_
  have l1 : (st.data.regs.get64 .rax).toNat < 2 ^ 8 := by rw [ha]; exact num_lt
  have l2 : (st.data.regs.get64 .rcx).toNat < 2 ^ 8 := by rw [hc]; exact num_lt
  rw [sub_zero (g1 _ _ hS.2) (by omega) (by omega), ha, hc, num_same hF (be := false) (by decide) h0 (by show j + ((1 : Nat) : Int) ≤ _; omega), ← hj]
  constructor
  · intro h
    have := h 0 (by decide)
    simpa using this
  · intro h i hi
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    simpa using h

/-- **The exit at a byte**: it is loaded from each string, first the second's into ECX, then the first's into EAX. -/
theorem CAt.bytes (h : CAt F m k i ρ V st) (hp : Placed code k) (hF : F.Ok) {j : Int} (h0 : 0 ≤ j) (hn : j < F.n) {a a' : Adr} (hl : code[i]?.bind lop = some (.W8, .rcx, a, false))
    (hl' : code[i + 1]?.bind lop = some (.W8, .rax, a', false)) (ha : a.val ρ = some (.src j)) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [.rcx] fun x ↦ decide (p.1 ≠ x)) = ρ')
    (ha' : a'.val ρ' = some (.dst j)) (hj : F.same j ↔ ∀ j : Int, 0 ≤ j → j < F.n → F.same j) {cuts : List Nat} {S : SState}
    (hw : run code jt cuts (i + 2) gprInit = some [⟨[], S, .at (i + 3)⟩]) (hS : (keepsC S && S.reg .rax == some (.bin .sub .W32 (.reg .rax) (.reg .rcx))) = true)
    {ds : List Directive} (hds : ds = vzRet ∨ ds = ret1) (hi : (code.drop (i + 3)).take ds.length = ds) (hstk : StackOk m 0) (hd : F.d0 = m.dmem) : Eventually (step1 Host.exe) (CPost m F) st := by
  have hj1 : j + ((Width.bytes .W8 : Nat) : Int) ≤ F.n := by show j + ((1 : Nat) : Int) ≤ _; omega
  refine h.lload hp hF hl ha (.inl rfl) h0 hj1 (.inl rfl) hρ fun st1 h1 _ v1 ↦ ?_
  refine h1.lload hp hF hl' ha' (.inr rfl) h0 hj1 (.inr rfl) rfl fun st2 h2 g2 v2 ↦ ?_
  exact h2.sub_ret hp hF h0 hn v2 ((g2 _ (by decide)).trans v1) hj hw hS hds hi hstk hd

/-- The same with the loads in the other order. -/
theorem CAt.bytes' (h : CAt F m k i ρ V st) (hp : Placed code k) (hF : F.Ok) {j : Int} (h0 : 0 ≤ j) (hn : j < F.n) {a a' : Adr} (hl : code[i]?.bind lop = some (.W8, .rax, a, false))
    (hl' : code[i + 1]?.bind lop = some (.W8, .rcx, a', false)) (ha : a.val ρ = some (.dst j)) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [.rax] fun x ↦ decide (p.1 ≠ x)) = ρ')
    (ha' : a'.val ρ' = some (.src j)) (hj : F.same j ↔ ∀ j : Int, 0 ≤ j → j < F.n → F.same j) {cuts : List Nat} {S : SState}
    (hw : run code jt cuts (i + 2) gprInit = some [⟨[], S, .at (i + 3)⟩]) (hS : (keepsC S && S.reg .rax == some (.bin .sub .W32 (.reg .rax) (.reg .rcx))) = true)
    {ds : List Directive} (hds : ds = vzRet ∨ ds = ret1) (hi : (code.drop (i + 3)).take ds.length = ds) (hstk : StackOk m 0) (hd : F.d0 = m.dmem) : Eventually (step1 Host.exe) (CPost m F) st := by
  have hj1 : j + ((Width.bytes .W8 : Nat) : Int) ≤ F.n := by show j + ((1 : Nat) : Int) ≤ _; omega
  refine h.lload hp hF hl ha (.inr rfl) h0 hj1 (.inr rfl) hρ fun st1 h1 _ v1 ↦ ?_
  refine h1.lload hp hF hl' ha' (.inl rfl) h0 hj1 (.inl rfl) rfl fun st2 h2 g2 v2 ↦ ?_
  exact h2.sub_ret hp hF h0 hn ((g2 _ (by decide)).trans v1) v2 hj hw hS hds hi hstk hd

end

end

end ProverGlibc
