module

public import ProverGlibc.Block
import ProverAsm.Heavy

/-!
# Fills

A fill writes one byte `b` to the whole destination (`Frame.fill`). A vector register that holds `b` in each byte serves each address, so what a run of stores asks (`FGoods`) is only its bounds and
alignment.

- `At.fops`: a run of vector stores.
- `movd_then`, `At.bcast`: the byte from a general register into a vector register, and from its lowest byte into all.
- `At.mstore`: a store of a vector register's low 4 or 8 bytes.
- `stosb_all`: `rep stosb` with the direction flag clear.
-/

open Kraken.X64 (Operation)

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- What a store of a fill asks, by offsets. -/
def VOp.FGood (F : Frame) (ρ : Roles) (V : OHeld) : VOp → Prop
  | .load .. => False
  | .store w al a r =>
    match a.val ρ with
    | some (.dst o) => 0 ≤ o ∧ o + w.bytes ≤ F.n ∧ (al = true → (F.D.toNat + o) % w.bytes = 0) ∧ (match V r with | some p => w.bytes ≤ p.2 | none => False)
    | _ => False
  | .skip => True

def FGoods (F : Frame) (ρ : Roles) (V : OHeld) : List VOp → Prop
  | [] => True
  | o :: os => o.FGood F ρ V ∧ FGoods F ρ V os

/-- `mm0` holds the byte in its low `n` bytes. -/
def VF (n : Nat) : OHeld := fun r ↦ if r = .mm0 then some (0, n) else none

/-- A store of a vector register's low bytes. -/
def mop : Directive → Option (Width × Adr × RegMm)
  | .instr (.avx .W64 .W128 (.vmovOut n (.mem a) (.xmm r))) => (adrOf a).map (n, ·, r)
  | _ => none

/-- `vmovd` of a general register's low 32 bits. -/
def movd (r : RegMm) (q : Reg64) : Directive := .instr (.avx .W64 .W128 (.vmovIn .W32 (.xmm r) (.reg (.low q .W32))))

/-- `vpbroadcastb` of a vector register's lowest byte. -/
def bcastb {w : AvxWidth} (d : AvxReg w) (r : RegMm) : Directive := .instr (.avx .W64 w (.vpbroadcast .W8 (.avx d) (.avx (.xmm r))))

/-- `rep stosb`. -/
def repStosb : Directive := .instr (.regular .W64 .W8 (.stos true))

end

public section

variable {F : Frame} {ρ : Roles} {V : OHeld} {C : Int → Prop} {b : UInt8}

theorem Frame.byte_fill (h : F.fill = some b) (p : BitVec 64) : F.byte p = b := by
  unfold Frame.byte
  rw [h]

theorem VOp.FGood.good (hF : F.Ok) (hf : F.fill = some b) {g : Reg64 → BitVec 64} (hρ : ρ.Ok F g) (hC : ∀ j, C j → 0 ≤ j ∧ j < F.n) {o : VOp} (h : o.FGood F ρ V) :
    o.Good g F.d0 (F.S - F.D) F.byte (heldAt F V) (copiedAt F C) ∧ o.held g (F.S - F.D) (heldAt F V) = heldAt F V ∧ o.copied g (copiedAt F C) = copiedAt F (o.ocopied ρ C) ∧
      ∀ j, o.ocopied ρ C j → 0 ≤ j ∧ j < F.n := by
  cases o with
  | skip => exact ⟨trivial, rfl, rfl, hC⟩
  | load w r a => exact h.elim
  | store w al a r =>
    unfold VOp.FGood at h
    dsimp only at h
    split at h
    · next o ho =>
      obtain ⟨h0, hn, hal, hV⟩ := h
      -- the copy's lemma, for the register file in which `r` holds the bytes at this offset
      obtain ⟨⟨g1, g2, -⟩, -, g4, g5⟩ := VOp.OGood.good (V := fun q ↦ if q = r then some (o, w.bytes) else none) (o := .store w al a r) hF hρ hC (.inr rfl) (by
        unfold VOp.OGood
        dsimp only
        rw [ho]
        exact ⟨h0, hn, hal, ite_eq_left rfl⟩)
      refine ⟨⟨g1, g2, ?_⟩, rfl, g4, g5⟩
      split at hV
      · next p hp => exact ⟨p, hp, by rw [hf]; exact hV⟩
      · exact hV.elim
    · exact h.elim

theorem FGoods.goods (hF : F.Ok) (hf : F.fill = some b) {g : Reg64 → BitVec 64} (hρ : ρ.Ok F g) : ∀ {ops : List VOp} {C : Int → Prop}, (∀ j, C j → 0 ≤ j ∧ j < F.n) → FGoods F ρ V ops →
    Goods g F.d0 (F.S - F.D) F.byte ops (heldAt F V) (copiedAt F C) ∧ heldAfter g (F.S - F.D) ops (heldAt F V) = heldAt F V ∧
      copiedAfter g ops (copiedAt F C) = copiedAt F (ocopiedAfter ρ ops C) ∧ ∀ j, ocopiedAfter ρ ops C j → 0 ≤ j ∧ j < F.n
  | [], _, hC, _ => ⟨trivial, rfl, rfl, hC⟩
  | o :: os, C, hC, h => by
    obtain ⟨h1, h2, h3, h4⟩ := VOp.FGood.good hF hf hρ hC h.1
    have := FGoods.goods hF hf hρ h4 h.2
    unfold Goods heldAfter copiedAfter
    rw [h2, h3]
    exact ⟨⟨h1, this.1⟩, this.2⟩

theorem zb_ofBits {x : BitVec 512} {y : BitVec 8} {i : Nat} (h : ∀ t < 8, x.getLsbD (8 * i + t) = y.getLsbD t) : zb x i = UInt8.ofNat y.toNat := by
  unfold zb
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro t
  rw [show (2 ^ 8 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < 8
  · simp only [ht, decide_true, Bool.true_and]
    rw [Nat.add_comm]
    exact h t ht
  · simp [ht]

section
variable [Host] {code : List Directive} {k i : Nat} {m : MachineData} {st : MachineState} {R : MachineState → Prop}

/-- **A run of vector stores of a fill.** -/
theorem At.fops (h : At F m k i ρ V C st) (hp : Placed code k) (hF : F.Ok) (hf : F.fill = some b) {ops : List VOp} {n : Nat} (hops : ((code.drop i).take n).mapM vop = some ops)
    (hn : ops.length = n) (hg : FGoods F ρ V ops) (hR : ∀ st', st'.data.regs = st.data.regs → At F m k (i + n) ρ V (ocopiedAfter ρ ops C) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  obtain ⟨h1, h2, h3, h4⟩ := hg.goods hF hf h.roles h.inv.bound
  have hlen : ((code.drop i).take n).length = n := (length_mapM_some hops).symm.trans hn
  have hin : ((code.drop i).take n).IsInfixAt Host.prog (k + i) := by
    have : ((code.drop i).take n).IsInfixAt code i := List.take_prefix _ _
    by_cases hz : (code.drop i).take n = []
    · rw [hz]; exact List.nil_prefix
    · exact this.trans hp.1 hz
  refine vops_then hin hops h.inv.inv h1 fun m' hs hc ↦ ?_
  rw [hlen, Nat.add_assoc]
  exact hR _ hs.1 ⟨rfl, h.tr.sameRegs hs, by rw [hs.1]; exact h.roles, ⟨by rw [← h2, ← h3]; exact hc, h4⟩⟩

/-- **`vmovd`**: the vector register's lowest byte is the general register's. -/
theorem movd_then (hp : Placed code k) {r : RegMm} {q : Reg64} (hd : code[i]? = some (movd r q)) {d : MachineData}
    (hR : ∀ d', d'.regs = d.regs → d'.dmem = d.dmem → d'.df = d.df → zb (d'.zmms.get512 r) 0 = UInt8.ofNat (d.regs.get64 q).toNat →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + (i + 1))⟩) : Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + i)⟩ := by
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd)
    (post := fun s ↦ s = ⟨d.setAvxReg (.xmm r) ((d.regs.get (.low q .W32)).zeroExtend _), Host.addrOf (k + i + 1)⟩) rfl) ?_
  rintro _ rfl
  refine hR _ rfl rfl rfl ?_
  show zb ((d.zmms.set (.xmm r) _).get512 r) 0 = _
  rw [get512_setAvx, ite_eq_left (show (AvxReg.xmm r).base = r from rfl)]
  unfold zb
  apply UInt8.toNat_inj.mp
  rw [get_low]
  simp only [UInt8.toNat_ofNat']
  have e : (low .W32 (d.regs.get64 q)).toNat = (d.regs.get64 q).toNat % 2 ^ 32 := toNat_low .W32 _
  show ((((low .W32 (d.regs.get64 q)).setWidth 128).setWidth 512).toNat / 2 ^ (8 * 0)) % 2 ^ 8 = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e]
  omega

/-- **`vpbroadcastb`**: each byte is the lowest. -/
theorem At.bcast (h : At F m k i ρ V C st) (hp : Placed code k) (hf : F.fill = some b) {w : AvxWidth} {r : AvxReg w} (hr : r.base = .mm0) (hd : code[i]? = some (bcastb r .mm0))
    (hz : zb (st.data.zmms.get512 .mm0) 0 = b) (hR : ∀ st', At F m k (i + 1) ρ (VF w.bytes) C st' → st'.data.regs = st.data.regs → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have h8 : LaneWidth.W8.bits ≤ w.bits := by cases w <;> decide
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd)
    (post := fun s ↦ s = ⟨d.setAvxReg r (BitVec.ofLanes w .W8 (fun _ ↦ (d.zmms.get (.xmm .mm0)).take 8) h8), Host.addrOf (k + i + 1)⟩) rfl) ?_
  rintro _ rfl
  refine hR _ ⟨rfl, ⟨h.tr.rax, h.tr.rsp, h.tr.saved, h.tr.df⟩, h.roles, ⟨⟨fun q A n ⟨p, hq, hn⟩ j hj ↦ ?_, h.inv.inv.done, h.inv.inv.same⟩, h.inv.bound⟩⟩ rfl
  rw [hf] at hn
  dsimp only at hn
  unfold VF at hq
  split at hq
  · next e =>
    cases hq
    subst e
    rw [F.byte_fill hf, ← hz]
    show zb ((d.zmms.set r _).get512 .mm0) j = _
    rw [get512_setAvx, ite_eq_left hr]
    have hb := width_bytes w
    refine (zb_ofBits (y := (d.zmms.get (.xmm .mm0)).take 8) fun t ht ↦ ?_).trans ?_
    · rw [BitVec.getLsbD_setWidth, getLsbD_ofLanes8 w _ h8 _ (by omega), show (8 * j + t) % 8 = t by omega, decide_eq_true (show 8 * j + t < 512 by omega), Bool.true_and]
    · unfold zb
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      show ((d.zmms.get (.xmm .mm0)).extractLsb' 0 8).toNat % 2 ^ 8 = _
      rw [BitVec.extractLsb'_toNat]
      show ((((d.zmms.get512 .mm0)).extractLsb' 0 128).toNat >>> 0 % 2 ^ 8) % 2 ^ 8 = _
      rw [BitVec.extractLsb'_toNat]
      simp only [Nat.shiftRight_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega
  · cases hq

/-- **A store of a vector register's low bytes.** -/
theorem At.mstore (h : At F m k i ρ (VF 16) C st) (hp : Placed code k) (hF : F.Ok) (hf : F.fill = some b) {w : Width} {a : Adr} {o : Int} (hs : code[i]?.bind mop = some (w, a, .mm0))
    (ha : a.val ρ = some (.dst o)) (h0 : 0 ≤ o) (hn : o + w.bytes ≤ F.n)
    (hR : ∀ st', At F m k (i + 1) ρ (VF 16) (fun j ↦ C j ∨ (o ≤ j ∧ j < o + w.bytes)) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨d0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have hA := Adr.at_eq h.roles ha
  have hwb := wbytes w
  have hw8 : w.bytes ≤ 8 := by cases w <;> decide
  unfold mop at hs
  split at hs
  · next n a' r =>
    obtain ⟨b', hb', he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ At F m k (i + 1) ρ (VF 16) (fun j ↦ C j ∨ (o ≤ j ∧ j < o + w.bytes)) s) ?_) fun s hs ↦ hR s hs
    change ((AvxOperation.vmovOut w (.mem a') (.xmm .mm0) : AvxOperation .W128).interp (address_size := ⟨.W64⟩) _ d0 _).All _
    unfold AvxOperation.interp
    dsimp only [MachineData.set]
    rw [adr_interp hb', hA]
    refine store_all (h.inv.inv.mapped (mapped_at hF.mapD h0 hn)) _ fun d' hd' ↦ ?_
    refine ⟨rfl, ⟨h.tr.rax, h.tr.rsp, h.tr.saved, h.tr.df⟩, h.roles, h.inv.write (m' := { d0 with dmem := d' }) hF (fun _ ↦ rfl) h0 hn (fun j hj ↦ ?_) hd'⟩
    rw [F.byte_fill hf, ← F.byte_fill hf (F.D + BitVec.ofNat 64 j), ← h.inv.inv.held .mm0 F.D 16 ⟨(0, 16), rfl, by rw [hf]; exact Nat.le_refl _⟩ j (by omega)]
    unfold zb
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    rw [BitVec.toNat_setWidth]
    show (((d0.zmms.get512 .mm0).extractLsb' 0 128).extractLsb' 0 w.bits).toNat % 2 ^ 512 / 2 ^ (8 * j) % 2 ^ 8 = _
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]
    simp only [Nat.shiftRight_zero]
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases ht : t < 8
    · simp [ht, show t + 8 * j < 512 by omega, show t + 8 * j < 128 by omega, show t + 8 * j < w.bits by omega]
    · simp [ht]
  · cases hs

end

/-! ## `rep stosb` -/

/-- One byte of `rep stosb`, with the pointer going up. -/
def stosbStep (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.store (s.stringPtr (address_size := ⟨.W64⟩) .rdi) (w := .W8) (s.regs.get (.low .rax .W8)) fun s =>
    next (s.stepString (address_size := ⟨.W64⟩) .rdi 1)

/-- What `rep stosb` keeps. -/
structure FKept (m m' : MachineData) : Prop where
  zmms : m'.zmms = m.zmms
  df : m'.df = m.df
  regs : ∀ r, r ≠ .rdi → r ≠ .rcx → m'.regs.get64 r = m.regs.get64 r

theorem repeat_stosb (hF : F.Ok) (hf : F.fill = some b) {post : MachineState → Prop} {next : MachineData → Effects} :
    ∀ (c : Nat) {q : Int} {m : MachineData}, 0 ≤ q → q + c ≤ F.n → UInt8.ofNat (m.regs.get64 .rax).toNat = b → m.regs.get64 .rdi = F.D + BitVec.ofInt 64 q →
      OInv F V (fun j ↦ 0 ≤ j ∧ j < q) m → (∀ m', FKept m m' → OInv F V (fun j ↦ 0 ≤ j ∧ j < q + c) m' → (next m').All post) →
      (@MachineData.repeatString ⟨.W64⟩ stosbStep c m next).All post
  | 0, q, m, _, _, _, _, hI, hR => hR m ⟨rfl, rfl, fun _ _ _ ↦ rfl⟩ (hI.conv (fun _ _ h ↦ h) fun j ↦ by omega)
  | c + 1, q, m, h0, hn, hb, hdi, hI, hR => by
    unfold MachineData.repeatString stosbStep
    rw [ptr64, hdi]
    refine store_all (w := .W8) (hI.inv.mapped (mapped_at hF.mapD h0 (by show q + ((1 : Nat) : Int) ≤ _; omega))) _ fun d hd ↦ ?_
    rw [step64]
    dsimp only
    rw [step64]
    have hsrc : ∀ i < 1, zb (BitVec.setWidth 512 (show BitVec Width.W8.bits from m.regs.get (.low .rax .W8))) i = F.byte (F.D + BitVec.ofInt 64 q + BitVec.ofNat 64 i) := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [F.byte_fill hf, ← hb]
      unfold zb
      apply UInt8.toNat_inj.mp
      rw [get_low, BitVec.toNat_setWidth]
      simp only [UInt8.toNat_ofNat']
      have e : (low .W8 (m.regs.get64 .rax)).toNat = (m.regs.get64 .rax).toNat % 2 ^ 8 := toNat_low .W8 _
      show ((low .W8 (m.regs.get64 .rax)).toNat % 2 ^ 512 / 2 ^ (8 * 0)) % 2 ^ 8 = _
      rw [e]
      omega
    have hw := hI.write (m' := { m with dmem := d }) hF (fun _ ↦ rfl) (w := 1) h0 (by omega) hsrc hd
    refine repeat_stosb hF hf c (q := q + 1) (by omega) (by omega) ?_ ?_ (OInv.conv (OInv.quiet hw (m' := _) ⟨rfl, fun _ ↦ rfl, rfl⟩) (fun _ _ h ↦ h) fun j ↦ by omega) fun m' hk hI' ↦ ?_
    · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide)]
      exact hb
    · rw [get64_set64_ne _ _ (by decide), get64_set64_self, hdi, BitVec.ofInt_add, BitVec.add_assoc]
    · refine hR m' ⟨hk.zmms, hk.df, fun r h2 h3 ↦ (hk.regs r h2 h3).trans ?_⟩ (hI'.conv (fun _ _ h ↦ h) fun j ↦ by omega)
      dsimp only
      rw [get64_set64_ne _ _ h3.symm, get64_set64_ne _ _ h2.symm]

/-- **`rep stosb` fills forward**, from the offset 0. -/
theorem stosb_all [Kraken.Labels] (hF : F.Ok) (hf : F.fill = some b) {m : MachineData} (hdf : m.df = false) (hn : (m.regs.get64 .rcx).toNat = F.n) (hb : UInt8.ofNat (m.regs.get64 .rax).toNat = b)
    (hdi : m.regs.get64 .rdi = F.D) (hI : OInv F V (fun _ ↦ False) m) (p : Std.Rco Int64) (pc : Int64) {post : MachineState → Prop}
    (h : ∀ m', FKept m m' → OInv F V (fun j ↦ 0 ≤ j ∧ j < F.n) m' → post ⟨m', pc⟩) : (repStosb.interp m p (fun s ↦ .done ⟨s, pc⟩) (fun a s ↦ .done ⟨s, a⟩)).All post := by
  show ((Operation.stos true : Operation .W8).interp (address_size := ⟨.W64⟩) p m _ _).All post
  unfold Operation.interp MachineData.repString
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  have hc : (m.regs.get (.low .rcx .W64)) = m.regs.get64 .rcx := by rw [get_low, low_W64]
  have e : ((m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat == 0 && Width.W64 == Width.W32) = false := by rw [show (Width.W64 == Width.W32) = false from rfl, Bool.and_false]
  show (if (((m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat == 0 && Width.W64 == Width.W32) = true) then _ else
    @MachineData.repeatString ⟨.W64⟩ stosbStep (m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat m _).All post
  rw [e, hc, hn]
  exact repeat_stosb hF hf _ (q := 0) (Int.le_refl _) (by omega) hb (hdi.trans (BitVec.add_zero _).symm) (hI.conv (fun _ _ h ↦ h) fun j ↦ ⟨fun h ↦ absurd h (by omega), fun h ↦ h.elim⟩)
    fun m' hk hI' ↦ h m' hk (hI'.conv (fun _ _ h ↦ h) fun j ↦ by omega)

end

end ProverGlibc
