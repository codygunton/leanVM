module

public import ProverGlibc.Frame
import ProverAsm.Heavy

/-!
# Moves through the general registers, and `rep movsb`

- `SOp`, `sop`: a load of a general register's low bytes, or a store of them, read from a directive; a load with zero extension counts as a load of the bytes it reads.
- `HoldsR F g r w o`: the low `w` bytes of the register `r` are the bytes for the offset `o`.
- `sload_all`, `sstore_all`: what one of them does.
- `movsb_all`: `rep movsb` with the direction flag clear copies RCX bytes forward one at a time. It is right where the destination begins below the source, or the strings are apart.
-/

open Kraken.X64 (Operation)

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

inductive SOp where
  | load (w : Width) (r : Reg64) (a : Adr)
  | store (w : Width) (a : Adr) (r : Reg64)
  deriving DecidableEq, Repr

/-- The scalar move of a directive, if it is one. -/
def sop : Directive → Option SOp
  | .instr (.regular .W64 w (.mov (.reg (.low r _)) (.regOrMem (.mem a)))) => (adrOf a).map (.load w r)
  | .instr (.regular .W64 .W32 (.movzx (w' := .W16) (.reg (.low r _)) (.mem a))) => (adrOf a).map (.load .W16 r)
  | .instr (.regular .W64 w (.mov (.mem a) (.regOrMem (.reg (.low r _))))) => (adrOf a).map (.store w · r)
  | _ => none

/-- The low bytes of a register, as a number of 512 bits. -/
def lowz (g : Reg64s) (r : Reg64) (w : Width) : BitVec 512 := BitVec.setWidth 512 (show BitVec w.bits from g.get (.low r w))

/-- The register's low `w` bytes are those for the offset `o`. -/
def HoldsR (F : Frame) (g : Reg64s) (r : Reg64) (w : Width) (o : Int) : Prop :=
  ∀ i < w.bytes, zb (lowz g r w) i = F.byte (F.D + BitVec.ofInt 64 o + BitVec.ofNat 64 i)

/-- What a scalar move keeps besides. -/
structure SKept (m m' : MachineData) : Prop where
  zmms : m'.zmms = m.zmms
  df : m'.df = m.df
  status : m'.status = m.status

end

public section

theorem get_set_low (g : Reg64s) (r : Reg64) (w : Width) (v : BitVec w.bits) : (g.set (.low r w) v).get (.low r w) = v := by
  rw [get_low]
  have hrep : ∀ {n : Nat} (hn : n ≤ 64) (v : BitVec n) (x : BitVec 64), (x.replaceLow v).setWidth n = v := by
    intro n hn v x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have e : ∀ n k (y : BitVec n) (z : BitVec k), y.append z = y ++ z := fun _ _ _ _ => rfl
    rw [e, BitVec.getLsbD_append]
    simp [hi, show i < 64 by omega]
  cases w
  · show low .W8 ((g.set64 r ((g.get64 r).replaceLow v)).get64 r) = v
    rw [get64_set64_self]
    exact hrep (by decide) v _
  · show low .W16 ((g.set64 r ((g.get64 r).replaceLow v)).get64 r) = v
    rw [get64_set64_self]
    exact hrep (by decide) v _
  · show low .W32 ((g.set64 r (v.zeroExtend 64)).get64 r) = v
    rw [get64_set64_self]
    show (v.setWidth 64).setWidth 32 = v
    simp
  · show low .W64 ((g.set64 r v).get64 r) = v
    rw [get64_set64_self]
    simp

theorem get_set_ne (g : Reg64s) {r q : Reg64} (h : q ≠ r) (w : Width) (v : BitVec w.bits) : (g.set (.low r w) v).get64 q = g.get64 q := by
  cases w <;> exact get64_set64_ne _ _ (Ne.symm h)

theorem wbytes (w : Width) : w.bits = 8 * w.bytes ∧ w.bytes ≤ 64 ∧ 0 < w.bytes := by cases w <;> decide

section
variable {m : MachineData}

/-- Kraken's scalar load. -/
theorem load_all {A : BitVec 64} {w : Width} (hm : Mapped m.dmem A w.bytes) {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (h : ∀ v : BitVec w.bits, (∀ i < w.bytes, zb (v.setWidth 512) i = (m.dmem.get? (A + BitVec.ofNat 64 i)).getD 0) → (ret v m).All post) : (m.load A w ret).All post := by
  obtain ⟨hb, hl, -⟩ := wbytes w
  obtain ⟨x, hx, hv⟩ := load_bytes hb hl hm
  unfold MachineData.load
  rw [hx]
  exact access_all (.inl rfl) _ _ _ (h _ hv)

/-- Kraken's scalar store. -/
theorem store_all {A : BitVec 64} {w : Width} (hm : Mapped m.dmem A w.bytes) (v : BitVec w.bits) {ret : MachineData → Effects} {post : MachineState → Prop}
    (h : ∀ d : DataMem, (∀ p, d.get? p = if (p - A).toNat < w.bytes then some (zb (v.setWidth 512) (p - A).toNat) else m.dmem.get? p) → (ret { m with dmem := d }).All post) :
    (m.store A (w := w) v ret).All post := by
  obtain ⟨hb, hl, -⟩ := wbytes w
  obtain ⟨x, hx, -⟩ := load_bytes hb hl hm
  unfold MachineData.store
  rw [hx]
  refine access_all (.inr rfl) _ _ _ (h _ fun p ↦ ?_)
  have := store_bytes (d := m.dmem) (A := A) (p := p) hb hl (v.setWidth 512)
  rwa [show (v.setWidth 512).setWidth w.bits = v by rw [BitVec.setWidth_setWidth_of_le _ (by omega)]; exact BitVec.setWidth_eq v] at this

variable [Kraken.Labels]

/-- **A scalar load.** -/
theorem sload_all {o : Directive} {w : Width} {r : Reg64} {a : Adr} (ho : sop o = some (.load w r a)) (hm : Mapped m.dmem (a.at m.regs.get64) w.bytes) (p : Std.Rco Int64) (pc : Int64)
    {post : MachineState → Prop}
    (h : ∀ m', SKept m m' → m'.dmem = m.dmem → (∀ q, q ≠ r → m'.regs.get64 q = m.regs.get64 q) →
      (∀ i < w.bytes, zb (lowz m'.regs r w) i = (m.dmem.get? (a.at m.regs.get64 + BitVec.ofNat 64 i)).getD 0) → post ⟨m', pc⟩) :
    (o.interp m p (fun s ↦ .done ⟨s, pc⟩) (fun a s ↦ .done ⟨s, a⟩)).All post := by
  unfold sop at ho
  split at ho
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp ho
    cases he
    rename_i r' a'
    change ((Operation.mov (.reg (.low r w)) (.regOrMem (.mem a')) : Operation w).interp (address_size := ⟨.W64⟩) p m _ _).All post
    unfold Operation.interp
    dsimp only [Operand.interp, RegOrMem.interp, MachineData.set]
    rw [adr_interp hb]
    refine load_all hm fun v hv ↦ h _ ⟨rfl, rfl, rfl⟩ rfl (fun q hq ↦ get_set_ne _ hq w v) fun i hi ↦ ?_
    rw [← hv i hi]
    show zb (BitVec.setWidth 512 ((m.regs.set (.low r w) v).get (.low r w))) i = _
    rw [get_set_low]
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp ho
    cases he
    rename_i r' a'
    change ((Operation.movzx (.reg (.low r .W32)) (.mem a') : Operation .W32).interp (address_size := ⟨.W64⟩) p m _ _).All post
    unfold Operation.interp
    dsimp only [Operand.interp, RegOrMem.interp, MachineData.set]
    rw [adr_interp hb]
    refine load_all hm fun v hv ↦ h _ ⟨rfl, rfl, rfl⟩ rfl (fun q hq ↦ get_set_ne _ hq .W32 (v.setWidth 32)) fun i hi ↦ ?_
    rw [← hv i hi]
    show zb (BitVec.setWidth 512 ((m.regs.set (.low r .W32) (v.setWidth 32)).get (.low r .W16))) i = _
    have e := get_set_low m.regs r .W32 (v.setWidth 32)
    rw [get_low] at e ⊢
    congr 2
    have e := congrArg BitVec.toNat e
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low] at e ⊢
    have hv := v.isLt
    simp only [Width.bits, BitVec.toNat_setWidth] at e ⊢ hv
    omega
  · cases Option.map_eq_some_iff.mp ho with | intro _ h => cases h.2
  · cases ho

/-- **A scalar store.** -/
theorem sstore_all {o : Directive} {w : Width} {r : Reg64} {a : Adr} (ho : sop o = some (.store w a r)) (hm : Mapped m.dmem (a.at m.regs.get64) w.bytes) (p : Std.Rco Int64) (pc : Int64)
    {post : MachineState → Prop}
    (h : ∀ m', SKept m m' → m'.regs = m.regs →
      (∀ p, m'.dmem.get? p = if (p - a.at m.regs.get64).toNat < w.bytes then some (zb (lowz m.regs r w) (p - a.at m.regs.get64).toNat) else m.dmem.get? p) → post ⟨m', pc⟩) :
    (o.interp m p (fun s ↦ .done ⟨s, pc⟩) (fun a s ↦ .done ⟨s, a⟩)).All post := by
  unfold sop at ho
  split at ho
  · cases Option.map_eq_some_iff.mp ho with | intro _ h => cases h.2
  · cases Option.map_eq_some_iff.mp ho with | intro _ h => cases h.2
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp ho
    cases he
    rename_i a'
    change ((Operation.mov (.mem a') (.regOrMem (.reg (.low r w))) : Operation w).interp (address_size := ⟨.W64⟩) p m _ _).All post
    unfold Operation.interp
    dsimp only [Operand.interp, RegOrMem.interp, MachineData.set]
    rw [adr_interp hb]
    exact store_all hm _ fun d hd ↦ h _ ⟨rfl, rfl, rfl⟩ rfl hd
  · cases ho

end

/-- **More bytes are copied**: `w` right bytes written at the offset `o`. -/
theorem OInv.write {F : Frame} {V : OHeld} {C : Int → Prop} {m m' : MachineData} (h : OInv F V C m) (hF : F.Ok) (hz : ∀ r, m'.zmms.get512 r = m.zmms.get512 r) {o : Int} {w : Nat}
    {f : Nat → UInt8} (h0 : 0 ≤ o) (hn : o + w ≤ F.n) (hf : ∀ i < w, f i = F.byte (F.D + BitVec.ofInt 64 o + BitVec.ofNat 64 i))
    (hd : ∀ p, m'.dmem.get? p = if (p - (F.D + BitVec.ofInt 64 o)).toNat < w then some (f (p - (F.D + BitVec.ofInt 64 o)).toNat) else m.dmem.get? p) :
    OInv F V (fun j ↦ C j ∨ (o ≤ j ∧ j < o + w)) m' := by
  have hD := hF.wrapD
  refine ⟨⟨fun r A n hr i hi ↦ by rw [hz r]; exact h.inv.held r A n hr i hi, ?_, ?_⟩, ?_⟩
  · rintro p ⟨j, hj, rfl⟩
    rw [hd]
    split
    · next hi =>
      rw [hf _ hi]
      congr 2
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    · next hi =>
      rcases hj with hj | hj
      · exact h.inv.done _ ⟨j, hj, rfl⟩
      · refine absurd ?_ hi
        have t1 := toNat_ofInt_add (A := F.D) (o := j) hD (by omega) (by omega)
        have t2 := toNat_ofInt_add (A := F.D) (o := o) hD (by omega) (by omega)
        rw [toNat_sub_of_le _ _ (by omega)]
        omega
  · intro p hp
    rw [hd, ite_eq_right, h.inv.same p fun ⟨j, hj, e⟩ ↦ hp ⟨j, .inl hj, e⟩]
    intro hi
    refine hp ⟨o + ((p - (F.D + BitVec.ofInt 64 o)).toNat : Int), .inr (by omega), ?_⟩
    rw [← ofInt_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  · rintro j (hj | hj)
    · exact h.bound j hj
    · omega

/-! ## `rep movsb` -/

/-- `rep movsb`. -/
@[expose] def repMovsb : Directive := .instr (.regular .W64 .W8 (.movs true))

/-- What `rep movsb` keeps. -/
structure MKept (m m' : MachineData) : Prop where
  zmms : m'.zmms = m.zmms
  df : m'.df = m.df
  regs : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → m'.regs.get64 r = m.regs.get64 r

/-- One byte of `rep movsb`, with the pointers going up. -/
def movsbStep (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.load (s.stringPtr (address_size := ⟨.W64⟩) .rsi) .W8 fun v s =>
    s.store (s.stringPtr (address_size := ⟨.W64⟩) .rdi) (w := .W8) v fun s =>
      next ((s.stepString (address_size := ⟨.W64⟩) .rsi 1).stepString (address_size := ⟨.W64⟩) .rdi 1)

theorem ptr64 (m : MachineData) (r : Reg64) : m.stringPtr (address_size := ⟨.W64⟩) r = m.regs.get64 r := by
  show (m.regs.get (Reg.low r .W64)).zeroExtend 64 = _
  rw [get_low, low_W64]
  exact BitVec.setWidth_eq _

theorem step64 (m : MachineData) (r : Reg64) (n : Int) : m.stepString (address_size := ⟨.W64⟩) r n = { m with regs := m.regs.set64 r (m.regs.get64 r + BitVec.ofInt 64 n) } := by
  show { m with regs := m.regs.set (Reg.low r .W64) (m.regs.get (Reg.low r .W64) + BitVec.ofInt 64 n) } = _
  rw [get_low, low_W64]
  rfl

theorem repeat_movsb {F : Frame} (hF : F.Ok) (hfill : F.fill = none) (hf : F.D.toNat < F.S.toNat ∨ F.S.toNat + F.n ≤ F.D.toNat) {V : OHeld} {a : Int} {post : MachineState → Prop} {next : MachineData → Effects} :
    ∀ (c : Nat) {q : Int} {m : MachineData}, 0 ≤ a → a ≤ q → q + c ≤ F.n → m.regs.get64 .rsi = F.S + BitVec.ofInt 64 q → m.regs.get64 .rdi = F.D + BitVec.ofInt 64 q →
      OInv F V (fun j ↦ a ≤ j ∧ j < q) m → (∀ m', MKept m m' → OInv F V (fun j ↦ a ≤ j ∧ j < q + c) m' → (next m').All post) →
      (@MachineData.repeatString ⟨.W64⟩ movsbStep c m next).All post
  | 0, q, m, _, _, _, _, _, hI, hR => hR m ⟨rfl, rfl, fun _ _ _ _ ↦ rfl⟩ (hI.conv (fun _ _ h ↦ h) fun j ↦ by omega)
  | c + 1, q, m, h0, haq, hn, hsi, hdi, hI, hR => by
    have hD := hF.wrapD
    have hS := hF.wrapS
    unfold MachineData.repeatString movsbStep
    rw [ptr64, hsi]
    refine load_all (w := .W8) (hI.inv.mapped (mapped_at hF.mapS (by omega) (by show q + ((1 : Nat) : Int) ≤ _; omega))) fun v hv ↦ ?_
    dsimp only
    rw [ptr64, hdi]
    refine store_all (w := .W8) (hI.inv.mapped (mapped_at hF.mapD (by omega) (by show q + ((1 : Nat) : Int) ≤ _; omega))) v fun d hd ↦ ?_
    rw [step64, step64, step64]
    have hsrc : ∀ i < 1, zb (v.setWidth 512) i = F.byte (F.D + BitVec.ofInt 64 q + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [BitVec.add_assoc, F.byte_src hfill, ← BitVec.add_assoc, hv i hi, hI.inv.same]
      rintro ⟨j, hj, e⟩
      obtain rfl : i = 0 := by omega
      have e := congrArg (fun x : BitVec 64 ↦ (x.toNat : Int)) e
      rw [ofInt_add_ofNat] at e
      rw [toNat_ofInt_add hS (by omega) (by omega), toNat_ofInt_add hD (by omega) (by omega)] at e
      omega
    have hw := hI.write (m' := { m with dmem := d }) hF (fun _ ↦ rfl) (w := 1) (by omega) (by omega) hsrc hd
    refine repeat_movsb hF hfill hf c (q := q + 1) (a := a) h0 (by omega) (by omega) ?_ ?_
      (OInv.conv (OInv.quiet hw (m' := _) ⟨rfl, fun _ ↦ rfl, rfl⟩) (fun _ _ h ↦ h) fun j ↦ by omega) fun m' hk hI' ↦ ?_
    · dsimp only
      rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), get64_set64_self, hsi, BitVec.ofInt_add, BitVec.add_assoc]
    · dsimp only
      rw [get64_set64_ne _ _ (by decide), get64_set64_self, get64_set64_ne _ _ (by decide), hdi, BitVec.ofInt_add, BitVec.add_assoc]
    · refine hR m' ⟨hk.zmms, hk.df, fun r h1 h2 h3 ↦ (hk.regs r h1 h2 h3).trans ?_⟩ (hI'.conv (fun _ _ h ↦ h) fun j ↦ by omega)
      dsimp only
      rw [get64_set64_ne _ _ h3.symm, get64_set64_ne _ _ h2.symm, get64_set64_ne _ _ h1.symm]

/-- **`rep movsb` copies forward.** -/
theorem movsb_all [Kraken.Labels] {F : Frame} (hF : F.Ok) (hfill : F.fill = none) (hf : F.D.toNat < F.S.toNat ∨ F.S.toNat + F.n ≤ F.D.toNat) {V : OHeld} {a : Int} {m : MachineData} (hdf : m.df = false) (h0 : 0 ≤ a)
    (hn : a + (m.regs.get64 .rcx).toNat ≤ F.n) (hsi : m.regs.get64 .rsi = F.S + BitVec.ofInt 64 a) (hdi : m.regs.get64 .rdi = F.D + BitVec.ofInt 64 a) (hI : OInv F V (fun _ ↦ False) m)
    (p : Std.Rco Int64) (pc : Int64) {post : MachineState → Prop} (h : ∀ m', MKept m m' → OInv F V (fun j ↦ a ≤ j ∧ j < a + (m.regs.get64 .rcx).toNat) m' → post ⟨m', pc⟩) :
    (repMovsb.interp m p (fun s ↦ .done ⟨s, pc⟩) (fun a s ↦ .done ⟨s, a⟩)).All post := by
  show ((Operation.movs true : Operation .W8).interp (address_size := ⟨.W64⟩) p m _ _).All post
  unfold Operation.interp MachineData.repString
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  have hc : (m.regs.get (.low .rcx .W64)) = m.regs.get64 .rcx := by rw [get_low, low_W64]
  have e : ((m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat == 0 && Width.W64 == Width.W32) = false := by rw [show (Width.W64 == Width.W32) = false from rfl, Bool.and_false]
  show (if (((m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat == 0 && Width.W64 == Width.W32) = true) then _ else
    @MachineData.repeatString ⟨.W64⟩ movsbStep (m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat m _).All post
  rw [e, hc]
  exact repeat_movsb hF hfill hf _ (q := a) h0 (Int.le_refl _) hn hsi hdi (hI.conv (fun _ _ h ↦ h) fun j ↦ ⟨fun h ↦ absurd h (by omega), fun h ↦ h.elim⟩) fun m' hk hI' ↦ h m' hk hI'

end

end ProverGlibc
