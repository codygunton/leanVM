module

public import Elf.X64.Sym
public import Lean.ToExpr
import ProverAsm.Heavy
import all Kraken.Mem

/-!
# Copies by vector moves, where the source and the destination may overlap

The symbolic executor asks that a region that is written is apart from all others. In `memmove` the two strings may overlap. So a run of vector loads and stores is taken here as
a whole, with an invariant on what is copied so far.

- `VOp`: a vector load, a vector store, or something with no effect (a prefetch, a fence, a label); `vop` reads one from a directive.
- `CInv d0 f V C m`: **the invariant.** `d0` is the memory at the start and `f p` the byte that `p` must get. The bytes of `C` have it, all others are as in `d0`; and the
  register `r` with `V r A n` holds the `n` bytes for the addresses from `A`. In a copy `f p` is the source byte `d0 (p + δ)`, where `δ` is the source's address less the destination's.
- `VOp.Good`: what an operation asks: its bytes are mapped, a load reads no byte that is copied already, and a store writes the bytes that its register holds.
- `vops_then`: a run of such operations keeps the invariant.
-/

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The address `base + idx + off`. -/
structure Adr where
  base : Reg64
  idx : Option Reg64
  off : BitVec 64
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Its value, for the registers `g`. -/
def Adr.at (a : Adr) (g : Reg64 → BitVec 64) : BitVec 64 := g a.base + ((a.idx.map g).getD 0 + a.off)

/-- The addresses that the code uses: a register, one more with scale 1 or none, and a number. -/
def adrOf (a : AddrExpr) : Option Adr :=
  match a.base, a.idx, a.disp with
  | some (.reg b), none, .int64 c => some ⟨b, none, c.toBitVec⟩
  | some (.reg b), some ⟨i, .W8⟩, .int64 c => some ⟨b, some i, c.toBitVec⟩
  | _, _, _ => none

inductive VOp where
  /-- `w.bytes` bytes from memory to the register. -/
  | load (w : AvxWidth) (r : RegMm) (a : Adr)
  /-- The register's low `w.bytes` bytes to memory; with `al`, the address must be aligned. -/
  | store (w : AvxWidth) (al : Bool) (a : Adr) (r : RegMm)
  /-- No effect. -/
  | skip
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The operation of a directive, if it is one. -/
def vop : Directive → Option VOp
  | .instr (.avx .W64 w (.vmovdqu (.avx r) (.mem a))) => (adrOf a).map (.load w r.base)
  | .instr (.avx .W64 w (.vmovdqu (.mem a) (.avx r))) => (adrOf a).map (.store w false · r.base)
  | .instr (.avx .W64 w (.vmovdqa (.mem a) (.avx r))) => (adrOf a).map (.store w true · r.base)
  | .instr (.avx .W64 w (.vmovntdq (.mem a) (.avx r))) => (adrOf a).map (.store w true · r.base)
  | .instr (.regular .W64 _ (.prefetch _ _)) => some .skip
  | .instr (.regular .W64 _ (.fence _)) => some .skip
  | .label _ => some .skip
  | _ => none

/-- Byte `i` of a vector register. -/
def zb (x : BitVec 512) (i : Nat) : UInt8 := UInt8.ofNat (x.toNat / 2 ^ (8 * i))

/-- The address `p` is one of the `n` bytes from `A`. -/
def Rng (A : BitVec 64) (n : Nat) (p : BitVec 64) : Prop := ∃ i < n, p = A + BitVec.ofNat 64 i

/-- What each vector register holds: with `V r A n`, `r` holds the bytes for the `n` addresses from `A`. -/
abbrev Held := RegMm → BitVec 64 → Nat → Prop

/-- **The invariant of a copy.** -/
structure CInv (d0 : DataMem) (f : BitVec 64 → UInt8) (V : Held) (C : BitVec 64 → Prop) (m : MachineData) : Prop where
  held : ∀ r A n, V r A n → ∀ i < n, zb (m.zmms.get512 r) i = f (A + BitVec.ofNat 64 i)
  done : ∀ p, C p → m.dmem.get? p = some (f p)
  same : ∀ p, ¬ C p → m.dmem.get? p = d0.get? p

/-- What an operation asks, for the registers `g`. -/
def VOp.Good (g : Reg64 → BitVec 64) (d0 : DataMem) (δ : BitVec 64) (f : BitVec 64 → UInt8) (V : Held) (C : BitVec 64 → Prop) : VOp → Prop
  | .load w _ a => Mapped d0 (a.at g) w.bytes ∧ (∀ i < w.bytes, ¬ C (a.at g + BitVec.ofNat 64 i)) ∧
      ∀ i < w.bytes, f (a.at g - δ + BitVec.ofNat 64 i) = (d0.get? (a.at g + BitVec.ofNat 64 i)).getD 0
  | .store w al a r => Mapped d0 (a.at g) w.bytes ∧ (al = true → (a.at g).toNat % w.bytes = 0) ∧ V r (a.at g) w.bytes
  | .skip => True

/-- What the registers hold after it. -/
def VOp.held (g : Reg64 → BitVec 64) (δ : BitVec 64) (V : Held) : VOp → Held
  | .load w r a => fun q A n ↦ if r = q then A = a.at g - δ ∧ n = w.bytes else V q A n
  | _ => V

/-- What is copied after it. -/
def VOp.copied (g : Reg64 → BitVec 64) (C : BitVec 64 → Prop) : VOp → BitVec 64 → Prop
  | .store w _ a _ => fun p ↦ C p ∨ Rng (a.at g) w.bytes p
  | _ => C

/-- What an operation leaves in place. -/
def SameRegs (m m' : MachineData) : Prop := m'.regs = m.regs ∧ m'.status = m.status ∧ m'.df = m.df

/-- What a run of operations asks. -/
def Goods (g : Reg64 → BitVec 64) (d0 : DataMem) (δ : BitVec 64) (f : BitVec 64 → UInt8) : List VOp → Held → (BitVec 64 → Prop) → Prop
  | [], _, _ => True
  | o :: os, V, C => o.Good g d0 δ f V C ∧ Goods g d0 δ f os (o.held g δ V) (o.copied g C)

/-- What the registers hold after a run. -/
def heldAfter (g : Reg64 → BitVec 64) (δ : BitVec 64) : List VOp → Held → Held
  | [], V => V
  | o :: os, V => heldAfter g δ os (o.held g δ V)

/-- What is copied after a run. -/
def copiedAfter (g : Reg64 → BitVec 64) : List VOp → (BitVec 64 → Prop) → BitVec 64 → Prop
  | [], C => C
  | o :: os, C => copiedAfter g os (o.copied g C)

end

public section

/-! ## Bytes of a vector -/

/-- The bytes of a number made of bytes. -/
theorem ofBytes_digit : ∀ (l : List UInt8) (i : Nat), i < l.length → UInt8.ofNat (Nat.ofBytes l / 2 ^ (8 * i)) = l.getD i 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: l, 0, _ => by
    show UInt8.ofNat ((Nat.ofBytes l * 256 + b.toNat) / 2 ^ (8 * 0)) = b
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    apply UInt8.toNat_inj.mp
    have := b.toNat_lt
    simp only [UInt8.toNat_ofNat']
    omega
  | b :: l, i + 1, hi => by
    show UInt8.ofNat ((Nat.ofBytes l * 256 + b.toNat) / 2 ^ (8 * (i + 1))) = l.getD i 0
    have hb := b.toNat_lt
    rw [← ofBytes_digit l i (Nat.lt_of_succ_lt_succ hi), show 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm],
      ← Nat.div_div_eq_div_mul, show (Nat.ofBytes l * 256 + b.toNat) / 256 = Nat.ofBytes l by omega]

set_option exponentiation.threshold 600 in
/-- **A vector load**: the `n` mapped bytes from `A` are the low bytes of the register's new value. -/
theorem load_bytes {d : DataMem} {A : BitVec 64} {k n : Nat} (hk : k = 8 * n) (hn : n ≤ 64) (hm : Mapped d A n) :
    ∃ v, Mem.loadInt d A n = some v ∧ ∀ i < n, zb ((BitVec.ofInt k v).setWidth 512) i = (d.get? (A + BitVec.ofNat 64 i)).getD 0 := by
  subst hk
  let f := fun i ↦ (d.get? (A + BitVec.ofNat 64 i)).getD 0
  have hf : ∀ i < n, d.get? (A + BitVec.ofNat 64 i) = some (f i) := fun i hi ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    show _ = some ((d.get? _).getD 0)
    rw [hb]; rfl
  refine ⟨_, loadInt_of_get? d A n f hf, fun i hi ↦ ?_⟩
  have hl : ((List.range n).map f).length = n := by rw [List.length_map, List.length_range]
  have hb := (ofBytes_nonneg_lt ((List.range n).map f)).2
  rw [ofBytes_natCast, hl] at hb
  have hb : Nat.ofBytes ((List.range n).map f) < 2 ^ (8 * n) := by exact_mod_cast hb
  have hp : 2 ^ (8 * n) ≤ 2 ^ 512 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold zb
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb hp),
    ofBytes_digit _ i (by rw [hl]; exact hi)]
  simp [List.getD, hi, f]

/-- **A vector store**: the `n` bytes from `A` are the register's low bytes, the others stay. -/
theorem store_bytes {d : DataMem} {A p : BitVec 64} {k n : Nat} (hk : k = 8 * n) (hn : n ≤ 64) (x : BitVec 512) :
    (Mem.storeInt d A n (x.setWidth k).toInt).get? p = if (p - A).toNat < n then some (zb x (p - A).toNat) else d.get? p := by
  subst hk
  rw [storeInt_toInt d A n rfl]
  unfold Mem.storeInt
  rw [get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; omega), Int.toBytes_length]
  split
  · next h =>
    rw [toBytes_getElem? n _ _ h, BitVec.toNat_setWidth]
    congr 1
    generalize (p - A).toNat = i at h
    unfold zb
    rw [show (((x.toNat % 2 ^ (8 * n) : Nat) : Int) / 2 ^ (8 * i) % 256) = ((x.toNat % 2 ^ (8 * n) / 2 ^ (8 * i) % 256 : Nat) : Int) from (natCast_div_mod _ _).symm,
      Int.toNat_natCast]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    have e : 2 ^ (8 * n) = 2 ^ (8 * i) * (2 ^ 8 * 2 ^ (8 * (n - i - 1))) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
  · rfl

theorem rng_iff {A p : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) : Rng A n p ↔ (p - A).toNat < n := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [show A + BitVec.ofNat 64 i - A = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · intro h
    refine ⟨_, h, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega

/-! ## One operation -/

variable {d0 : DataMem} {δ : BitVec 64} {f : BitVec 64 → UInt8} {V : Held} {C : BitVec 64 → Prop} {m : MachineData}

/-- Mapped bytes stay mapped. -/
theorem CInv.kept (h : CInv d0 f V C m) : Kept d0 m.dmem := fun p hp ↦ by
  by_cases hc : C p
  · rw [h.done p hc]; rfl
  · rwa [h.same p hc]

theorem CInv.mapped (h : CInv d0 f V C m) {A : BitVec 64} {n : Nat} (hm : Mapped d0 A n) : Mapped m.dmem A n := fun i hi ↦ h.kept _ (hm i hi)

section
variable [Kraken.Labels]

/-- The address that Kraken computes. -/
theorem adr_interp {a : AddrExpr} {b : Adr} (h : adrOf a = some b) (m : MachineData) (p : Std.Rco Int64) :
    (a.interp (address_size := ⟨.W64⟩) m.regs p).zeroExtend 64 = b.at m.regs.get64 := by
  obtain ⟨base, idx, disp⟩ := a
  unfold adrOf at h
  dsimp only at h
  split at h
  · cases h
    rename_i r c
    show (BitVec.ofInt 64 (((m.regs.get64 r).take 64).toInt + 0 + c.toInt)).setWidth 64 = m.regs.get64 r + (0 + c.toBitVec)
    rw [Int.add_zero, BitVec.ofInt_add, ofInt_base, BitVec.setWidth_eq, show (0 : BitVec 64) + c.toBitVec = c.toBitVec from BitVec.zero_add _]
    exact congrArg _ (BitVec.ofInt_toInt (x := c.toBitVec))
  · cases h
    rename_i r i c
    show (BitVec.ofInt 64 (((m.regs.get64 r).take 64).toInt + ((m.regs.get64 i).take 64).toInt * ((1 : Nat) : Int) + c.toInt)).setWidth 64 =
      m.regs.get64 r + (m.regs.get64 i + c.toBitVec)
    rw [BitVec.ofInt_add, BitVec.ofInt_add, ofInt_base, ofInt_index, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.mul_one]
    exact congrArg (fun x ↦ _ + (_ + x)) (BitVec.ofInt_toInt (x := c.toBitVec))
  · cases h

omit [Kraken.Labels] in
/-- The access check asks nothing of the memory. -/
theorem access_all {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects} (ha : acc = .require_read_access ∨ acc = .require_write_access)
    (A : BitVec 64) (n : UInt64) (ok : Unit → Effects) {post : MachineState → Prop} (h : (ok ()).All post) : (Kraken.require_access acc A n ok).All post := by
  unfold Kraken.require_access
  rcases ha with rfl | rfl <;> (dsimp only; split <;> exact h)

omit [Kraken.Labels] in
theorem width_bytes (w : AvxWidth) : w.bits = 8 * w.bytes ∧ w.bytes ≤ 64 ∧ 0 < w.bytes := by cases w <;> decide

omit [Kraken.Labels] in
set_option exponentiation.threshold 600 in
/-- A write of a register, at the full width. -/
theorem get512_setAvx (z : RegZmms) {w : AvxWidth} (r : AvxReg w) (v : BitVec w.bits) (q : RegMm) :
    (z.set r v).get512 q = if r.base = q then v.setWidth 512 else z.get512 q := by
  cases r <;> exact get512_set512 _ _ _ _

/-- **One operation keeps the invariant.** -/
theorem vop_all {o : Directive} {v : VOp} (ho : vop o = some v) (h : CInv d0 f V C m) (hg : v.Good m.regs.get64 d0 δ f V C)
    (p : Std.Rco Int64) (pc : Int64) {post : MachineState → Prop}
    (hpost : ∀ m', SameRegs m m' → CInv d0 f (v.held m.regs.get64 δ V) (v.copied m.regs.get64 C) m' → post ⟨m', pc⟩) :
    (o.interp m p (fun s ↦ .done ⟨s, pc⟩) (fun a s ↦ .done ⟨s, a⟩)).All post := by
  have hload : ∀ {w : AvxWidth} {r : AvxReg w} {a : AddrExpr} {b : Adr}, adrOf a = some b → (VOp.load w r.base b).Good m.regs.get64 d0 δ f V C →
      (∀ m', SameRegs m m' → CInv d0 f ((VOp.load w r.base b).held m.regs.get64 δ V) C m' → post ⟨m', pc⟩) →
      (m.loadAvx ((a.interp (address_size := ⟨.W64⟩) m.regs p).zeroExtend 64) w (fun x s ↦ .done ⟨s.setAvxReg r x, pc⟩)).All post := by
    intro w r a b hb hg hpost
    obtain ⟨hbits, hle, -⟩ := width_bytes w
    obtain ⟨x, hx, hv⟩ := load_bytes hbits hle (h.mapped hg.1)
    unfold MachineData.loadAvx
    rw [adr_interp hb, hx]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine access_all (.inl rfl) _ _ _ (hpost _ ⟨rfl, rfl, rfl⟩ ⟨fun q A n hq i hi ↦ ?_, h.done, h.same⟩)
    show zb ((m.zmms.set r (BitVec.ofInt w.bits x)).get512 q) i = _
    rw [get512_setAvx]
    unfold VOp.held at hq
    dsimp only at hq
    split at hq
    · next e =>
      obtain ⟨rfl, rfl⟩ := hq
      rw [ite_eq_left e, hv i hi, h.same _ (hg.2.1 i hi)]
      exact (hg.2.2 i hi).symm
    · next e =>
      rw [ite_eq_right e]
      exact h.held q A n hq i hi
  have hstore : ∀ {w : AvxWidth} {al : Bool} {r : AvxReg w} {a : AddrExpr} {b : Adr}, adrOf a = some b → (VOp.store w al b r.base).Good m.regs.get64 d0 δ f V C →
      (∀ m', SameRegs m m' → CInv d0 f V ((VOp.store w al b r.base).copied m.regs.get64 C) m' → post ⟨m', pc⟩) →
      (m.storeAvx ((a.interp (address_size := ⟨.W64⟩) m.regs p).zeroExtend 64) (m.zmms.get r) (fun s ↦ .done ⟨s, pc⟩) al).All post := by
    intro w al r a b hb hg hpost
    obtain ⟨hbits, hle, hpos⟩ := width_bytes w
    obtain ⟨x, hx, -⟩ := load_bytes hbits hle (h.mapped hg.1)
    unfold MachineData.storeAvx
    have hal : (al && !isAligned w.bytes (b.at m.regs.get64)) = false := by
      cases al with
      | false => rfl
      | true => simpa [isAligned] using hg.2.1 rfl
    rw [adr_interp hb, hal, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply access_all (.inr rfl)
    have hr : m.zmms.get r = (m.zmms.get512 r.base).setWidth w.bits := by
      apply BitVec.eq_of_toNat_eq
      simp [RegZmms.get, BitVec.take]
    refine hpost _ ⟨rfl, rfl, rfl⟩ ⟨h.held, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    all_goals
      show (Mem.storeInt m.dmem _ w.bytes _).get? p = _
      rw [hr, store_bytes hbits hle]
    · have hp' : C p ∨ Rng (b.at m.regs.get64) w.bytes p := hp
      split
      · next hi =>
        have := h.held _ _ _ hg.2.2 _ hi
        rw [this]
        congr 3
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      · next hi =>
        rcases hp' with hp' | hp'
        · exact h.done p hp'
        · exact absurd ((rng_iff (by omega)).mp hp') hi
    · have hp' : ¬ (C p ∨ Rng (b.at m.regs.get64) w.bytes p) := hp
      rw [ite_eq_right fun hi ↦ hp' (.inr ((rng_iff (by omega)).mpr hi))]
      exact h.same p fun hc ↦ hp' (.inl hc)
  unfold vop at ho
  split at ho
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact hload hb hg hpost
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact hstore (al := false) hb hg hpost
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact hstore (al := true) hb hg hpost
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact hstore (al := true) hb hg hpost
  · cases ho
    exact hpost m ⟨rfl, rfl, rfl⟩ h
  · cases ho
    exact hpost m ⟨rfl, rfl, rfl⟩ h
  · cases ho
    exact hpost m ⟨rfl, rfl, rfl⟩ h
  · cases ho

end

/-! ## A run of operations -/

/-- **A run of vector moves keeps the invariant**, from the placed code to the directive after it. -/
theorem vops_then [Host] {R : @Post MachineState} : ∀ {ds : List Directive} {ops : List VOp} {k : Nat} {V : Held} {C : BitVec 64 → Prop} {m : MachineData},
    ds.IsInfixAt Host.prog k → ds.mapM vop = some ops → CInv d0 f V C m → Goods m.regs.get64 d0 δ f ops V C →
    (∀ m', SameRegs m m' → CInv d0 f (heldAfter m.regs.get64 δ ops V) (copiedAfter m.regs.get64 ops C) m' →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + ds.length)⟩) →
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩
  | [], ops, k, V, C, m, _, hv, h, _, hR => by
    cases hv
    exact hR m ⟨rfl, rfl, rfl⟩ h
  | d :: ds, ops, k, V, C, m, hp, hv, h, hg, hR => by
    rw [List.mapM_cons] at hv
    obtain ⟨o, ho, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨os, hos, hv⟩ := Option.bind_eq_some_iff.mp hv
    cases hv
    refine Eventually.bind (Host.eventually_of_interp (post := fun s ↦ ∃ m', s = ⟨m', Host.addrOf (k + 1)⟩ ∧ SameRegs m m' ∧
      CInv d0 f (o.held m.regs.get64 δ V) (o.copied m.regs.get64 C) m') hp (vop_all ho h hg.1 _ _ fun m' hs hc ↦ ⟨m', rfl, hs, hc⟩)) ?_
    rintro _ ⟨m1, rfl, hs, hc⟩
    refine vops_then hp.cons.2 hos hc (by rw [hs.1]; exact hg.2) fun m' hs' hc' ↦ ?_
    rw [hs.1] at hc'
    have := hR m' ⟨hs'.1.trans hs.1, hs'.2.1.trans hs.2.1, hs'.2.2.trans hs.2.2⟩ hc'
    rwa [show k + (d :: ds).length = k + 1 + ds.length by rw [List.length_cons]; omega] at this

end

end ProverGlibc
