module

public import ProverGlibc.Moves
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.WalkCmd
public import Lean.Elab.Command
public meta import ProverGlibc.Moves
import ProverAsm.Heavy

/-!
# Copies by offsets

`vops_then` (`Moves`) speaks of addresses. Here a copy has a frame `F`: the destination `F.D`, the source `F.S`, the length `F.n` and the memory `F.d0` at the start. Each register
of the code is a source address, a destination address or a number, with an offset (`Val`); what is copied and what the vector registers hold are given by offsets. Then all that a run
of moves asks (`OGoods`) is linear arithmetic on the offsets and on the two addresses.

- `ops_then`: a run of vector moves, in offsets.
- `gpr_then`: a walk of the symbolic executor over instructions that touch neither the vector registers nor the memory keeps the invariant.
- `vec_ops name := i n` defines the operations of the `n` directives at `i` of a text, read from the text itself.
-/

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A copy or a fill: its memory at the start, its destination, source and length, and the byte of a fill. A fill has no source. -/
structure Frame where
  d0 : DataMem
  D : BitVec 64
  S : BitVec 64
  n : Nat
  fill : Option UInt8 := none

/-- The byte that the address `p` must get. -/
def Frame.byte (F : Frame) (p : BitVec 64) : UInt8 :=
  match F.fill with
  | some b => b
  | none => (F.d0.get? (p + (F.S - F.D))).getD 0

/-- Both strings are mapped, and neither passes the end of the address space. -/
structure Frame.Ok (F : Frame) : Prop where
  mapD : Mapped F.d0 F.D F.n
  mapS : Mapped F.d0 F.S F.n
  wrapD : F.D.toNat + F.n ≤ 2 ^ 64
  wrapS : F.S.toNat + F.n ≤ 2 ^ 64

/-- What a register holds. -/
inductive Val where
  /-- The source plus an offset. -/
  | src (o : Int)
  /-- The destination plus an offset. -/
  | dst (o : Int)
  /-- A number. -/
  | num (o : Int)
  /-- The source minus the destination, plus an offset. -/
  | diff (o : Int)

/-- The value. -/
def Val.val (F : Frame) : Val → BitVec 64
  | .src o => F.S + BitVec.ofInt 64 o
  | .dst o => F.D + BitVec.ofInt 64 o
  | .num o => BitVec.ofInt 64 o
  | .diff o => F.S - F.D + BitVec.ofInt 64 o

/-- The sum with a number. -/
def Val.add : Val → Int → Val
  | .src o, c => .src (o + c)
  | .dst o, c => .dst (o + c)
  | .num o, c => .num (o + c)
  | .diff o, c => .diff (o + c)

/-- The roles of the registers that the moves use. -/
abbrev Roles := List (Reg64 × Val)

/-- The registers have their roles. -/
def Roles.Ok (F : Frame) (g : Reg64 → BitVec 64) (ρ : Roles) : Prop := AllOf (fun p ↦ g p.1 = p.2.val F) ρ

/-- An address by offsets. -/
def Adr.val (ρ : Roles) (a : Adr) : Option Val :=
  match a.idx with
  | none => (ρ.lookup a.base).map (·.add a.off.toInt)
  | some i =>
    match ρ.lookup a.base, ρ.lookup i with
    | some v, some (.num x) => some (v.add (x + a.off.toInt))
    | some (.num x), some v => some (v.add (x + a.off.toInt))
    | some (.diff x), some (.dst o) => some (.src (o + (x + a.off.toInt)))
    | _, _ => none

/-- What each vector register holds: the source bytes at an offset, and how many. -/
abbrev OHeld := RegMm → Option (Int × Nat)

/-- A load. A fill has none. -/
def VOp.isLoad : VOp → Bool
  | .load .. => true
  | _ => false

/-- What an operation asks, by offsets. -/
def VOp.OGood (F : Frame) (ρ : Roles) (V : OHeld) (C : Int → Prop) : VOp → Prop
  | .load w _ a =>
    match a.val ρ with
    | some (.src o) => 0 ≤ o ∧ o + w.bytes ≤ F.n ∧ ∀ j, C j → ¬ (F.S.toNat + o ≤ F.D.toNat + j ∧ F.D.toNat + j < F.S.toNat + o + w.bytes)
    | _ => False
  | .store w al a r =>
    match a.val ρ with
    | some (.dst o) => 0 ≤ o ∧ o + w.bytes ≤ F.n ∧ (al = true → (F.D.toNat + o) % w.bytes = 0) ∧ V r = some (o, w.bytes)
    | _ => False
  | .skip => True

/-- What the registers hold after an operation. -/
def VOp.oheld (ρ : Roles) (V : OHeld) : VOp → OHeld
  | .load w r a => fun q ↦ if r = q then (match a.val ρ with | some (.src o) => some (o, w.bytes) | _ => none) else V q
  | _ => V

/-- What is copied after it. -/
def VOp.ocopied (ρ : Roles) (C : Int → Prop) : VOp → Int → Prop
  | .store w _ a _ => fun j ↦ C j ∨ (match a.val ρ with | some (.dst o) => o ≤ j ∧ j < o + w.bytes | _ => False)
  | _ => C

def OGoods (F : Frame) (ρ : Roles) : List VOp → OHeld → (Int → Prop) → Prop
  | [], _, _ => True
  | o :: os, V, C => o.OGood F ρ V C ∧ OGoods F ρ os (o.oheld ρ V) (o.ocopied ρ C)

def oheldAfter (ρ : Roles) : List VOp → OHeld → OHeld
  | [], V => V
  | o :: os, V => oheldAfter ρ os (o.oheld ρ V)

def ocopiedAfter (ρ : Roles) : List VOp → (Int → Prop) → Int → Prop
  | [], C => C
  | o :: os, C => ocopiedAfter ρ os (o.ocopied ρ C)

/-- The register file by addresses. In a fill all bytes are the same, so a register that holds them serves each address. -/
def heldAt (F : Frame) (V : OHeld) : Held := fun r A n ↦
  ∃ p, V r = some p ∧ match F.fill with
    | none => A = F.D + BitVec.ofInt 64 p.1 ∧ n = p.2
    | some _ => n ≤ p.2

/-- The copied bytes by addresses. -/
def copiedAt (F : Frame) (C : Int → Prop) (p : BitVec 64) : Prop := ∃ j, C j ∧ p = F.D + BitVec.ofInt 64 j

/-- **The invariant by offsets**: the bytes of the destination at the offsets `C` are copied, `r` holds the `w` source bytes at the offset `o` where `V r = some (o, w)`. -/
structure OInv (F : Frame) (V : OHeld) (C : Int → Prop) (m : MachineData) : Prop where
  inv : CInv F.d0 F.byte (heldAt F V) (copiedAt F C) m
  bound : ∀ j, C j → 0 ≤ j ∧ j < F.n

/-- Every vector register. -/
def allMm : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26, .mm27, .mm28, .mm29, .mm30, .mm31]

/-- The registers a walk starts from: every general and vector register its atom. -/
def gprInit (regions : List Nat := []) (labels : List (Label × Nat) := []) : SState :=
  { init regions [] labels with
    vregs := allMm.map fun r ↦ (r, mkLanes 8 (Sym.vreg r))
    roRegions := List.range regions.length }

/-- What a walk may not do: write the memory or a vector register. -/
def quiet (S : SState) : Bool := S.mem.isEmpty && decide (S.vregs = allMm.map fun r ↦ (r, mkLanes 8 (Sym.vreg r)))

/-- The machine state after a walk, but for the general registers and the flags. -/
structure Quiet (m m' : MachineData) : Prop where
  dmem : m'.dmem = m.dmem
  zmms : ∀ r, m'.zmms.get512 r = m.zmms.get512 r
  df : m'.df = m.df

end

public section

variable {F : Frame} {ρ : Roles} {V : OHeld} {C : Int → Prop} {m m' : MachineData}

theorem Quiet.refl (m : MachineData) : Quiet m m := ⟨rfl, fun _ ↦ rfl, rfl⟩

theorem Quiet.trans {m1 m2 m3 : MachineData} (h : Quiet m1 m2) (h' : Quiet m2 m3) : Quiet m1 m3 :=
  ⟨h'.dmem.trans h.dmem, fun r ↦ (h'.zmms r).trans (h.zmms r), h'.df.trans h.df⟩

theorem OInv.quiet (h : OInv F V C m) (hq : Quiet m m') : OInv F V C m' :=
  ⟨⟨fun r A n hr i hi ↦ by rw [hq.zmms r]; exact h.inv.held r A n hr i hi, fun p hp ↦ by rw [hq.dmem]; exact h.inv.done p hp,
    fun p hp ↦ by rw [hq.dmem]; exact h.inv.same p hp⟩, h.bound⟩

/-- In a copy, the byte for the offset `o` is the source's. -/
theorem Frame.byte_src (h : F.fill = none) (x : BitVec 64) : F.byte (F.D + x) = (F.d0.get? (F.S + x)).getD 0 := by
  unfold Frame.byte
  rw [h]
  dsimp only
  congr 2
  bv_omega

/-- Nothing copied, nothing held. -/
theorem OInv.start (F : Frame) (m : MachineData) (h : m.dmem = F.d0) : OInv F (fun _ ↦ none) (fun _ ↦ False) m :=
  ⟨⟨fun _ _ _ ⟨_, h, _⟩ ↦ (nomatch h), fun _ ⟨_, h, _⟩ ↦ h.elim, fun _ _ ↦ by rw [h]⟩, fun _ h ↦ h.elim⟩

/-- The invariant for another way to say the same. -/
theorem OInv.conv {V' : OHeld} {C' : Int → Prop} (h : OInv F V C m) (hV : ∀ r p, V' r = some p → V r = some p) (hC : ∀ j, C' j ↔ C j) : OInv F V' C' m := by
  have e : C' = C := funext fun j ↦ propext (hC j)
  subst e
  refine ⟨⟨fun r A n hr ↦ ?_, h.inv.done, h.inv.same⟩, h.bound⟩
  obtain ⟨p, hp, he⟩ := hr
  exact h.inv.held r A n ⟨p, hV r p hp, he⟩

theorem toNat_ofInt_add {A : BitVec 64} {o : Int} {n : Nat} (hA : A.toNat + n ≤ 2 ^ 64) (h0 : 0 ≤ o) (hn : o < n) : ((A + BitVec.ofInt 64 o).toNat : Int) = A.toNat + o := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := A.isLt
  rw [show BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k from BitVec.ofInt_natCast .., toNat_add_ofNat _ _ (by omega)]
  omega

theorem ofInt_add_ofNat (A : BitVec 64) (o : Int) (i : Nat) : A + BitVec.ofInt 64 o + BitVec.ofNat 64 i = A + BitVec.ofInt 64 (o + i) := by
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_assoc]

theorem Val.val_add (v : Val) (c : Int) : (v.add c).val F = v.val F + BitVec.ofInt 64 c := by
  cases v <;> simp only [Val.add, Val.val, BitVec.ofInt_add, BitVec.add_assoc]

theorem Roles.Ok.lookup {g : Reg64 → BitVec 64} (h : ρ.Ok F g) {r : Reg64} {v : Val} (hr : ρ.lookup r = some v) : g r = v.val F :=
  lookup_of_allOf (P := fun r (v : Val) ↦ g r = v.val F) (fun _ _ ↦ Reg64.eq_of_beq) h hr

theorem diff_add (s d x o c : BitVec 64) : s - d + x + (d + o + c) = s + (o + (x + c)) := by
  have e : s - d + (d + (o + (x + c))) = s + (o + (x + c)) := by rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [← e]
  ac_rfl

/-- An address by offsets is the address. -/
theorem Adr.at_eq {g : Reg64 → BitVec 64} (h : ρ.Ok F g) {a : Adr} {v : Val} (ha : a.val ρ = some v) : a.at g = v.val F := by
  have hoff : a.off = BitVec.ofInt 64 a.off.toInt := BitVec.ofInt_toInt.symm
  unfold Adr.val at ha
  unfold Adr.at
  split at ha
  · next hi =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [hi, Val.val_add, h.lookup hb, ← hoff]
    show _ + (0 + a.off) = _
    rw [show (0 : BitVec 64) + a.off = a.off from BitVec.zero_add _]
  · next i hi =>
    rw [hi]
    show g a.base + (g i + a.off) = _
    split at ha
    · next b x hb hx =>
      cases ha
      rw [h.lookup hb, h.lookup hx, Val.val_add, BitVec.ofInt_add, ← hoff]
      rfl
    · next x b _ hx hb =>
      cases ha
      rw [h.lookup hb, h.lookup hx, Val.val_add, BitVec.ofInt_add, ← hoff, ← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm _ (b.val F)]
      rfl
    · next x o hx ho =>
      cases ha
      rw [h.lookup hx, h.lookup ho]
      show F.S - F.D + BitVec.ofInt 64 x + (F.D + BitVec.ofInt 64 o + a.off) = F.S + BitVec.ofInt 64 (o + (x + a.off.toInt))
      rw [BitVec.ofInt_add, BitVec.ofInt_add, ← hoff]
      exact diff_add ..
    · cases ha

theorem mapped_at {d : DataMem} {A : BitVec 64} {n w : Nat} {o : Int} (h : Mapped d A n) (h0 : 0 ≤ o) (hn : o + w ≤ n) : Mapped d (A + BitVec.ofInt 64 o) w := by
  intro i hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [ofInt_add_ofNat, show ((k : Int) + (i : Int)) = ((k + i : Nat) : Int) by omega, BitVec.ofInt_natCast]
  exact h _ (by omega)

/-- One operation: what it asks and what it leaves, by offsets and by addresses. -/
theorem VOp.OGood.good (hF : F.Ok) {g : Reg64 → BitVec 64} (hρ : ρ.Ok F g) (hC : ∀ j, C j → 0 ≤ j ∧ j < F.n) {o : VOp} (hl : F.fill = none ∨ o.isLoad = false) (h : o.OGood F ρ V C) :
    o.Good g F.d0 (F.S - F.D) F.byte (heldAt F V) (copiedAt F C) ∧ o.held g (F.S - F.D) (heldAt F V) = heldAt F (o.oheld ρ V) ∧ o.copied g (copiedAt F C) = copiedAt F (o.ocopied ρ C) ∧
      ∀ j, o.ocopied ρ C j → 0 ≤ j ∧ j < F.n := by
  cases o with
  | skip => exact ⟨trivial, rfl, rfl, hC⟩
  | load w r a =>
    unfold VOp.OGood at h
    dsimp only at h
    split at h
    · next o ho =>
      obtain ⟨h0, hn, hd⟩ := h
      have hw := (width_bytes w).2.2
      have ha := Adr.at_eq hρ ho
      refine ⟨⟨by rw [ha]; exact mapped_at hF.mapS h0 hn, fun i hi ⟨j, hj, he⟩ ↦ hd j hj ?_, fun i _ ↦ ?_⟩, funext fun q ↦ ?_, rfl, hC⟩
      · have hj' := hC j hj
        rw [ha] at he
        change F.S + BitVec.ofInt 64 o + BitVec.ofNat 64 i = _ at he
        rw [ofInt_add_ofNat] at he
        have he := congrArg (fun x : BitVec 64 ↦ (x.toNat : Int)) he
        rw [toNat_ofInt_add hF.wrapS (by omega) (by omega), toNat_ofInt_add hF.wrapD hj'.1 hj'.2] at he
        omega
      · unfold Frame.byte
        rw [hl.resolve_right (by simp [VOp.isLoad])]
        dsimp only
        congr 2
        bv_omega
      · have hf : F.fill = none := hl.resolve_right (by simp [VOp.isLoad])
        funext A n
        apply propext
        unfold VOp.held VOp.oheld heldAt
        rw [hf]
        dsimp only
        rw [ho, ha]
        by_cases hq : r = q
        · simp only [hq, ↓reduceIte, Option.some.injEq, exists_eq_left']
          rw [show (Val.src o).val F - (F.S - F.D) = F.D + BitVec.ofInt 64 o by simp only [Val.val]; bv_omega]
        · simp only [hq, ↓reduceIte]
    · exact h.elim
  | store w al a r =>
    unfold VOp.OGood at h
    dsimp only at h
    split at h
    · next o ho =>
      obtain ⟨h0, hn, hal, hV⟩ := h
      have hw := (width_bytes w).2.2
      have ha := Adr.at_eq hρ ho
      refine ⟨⟨by rw [ha]; exact mapped_at hF.mapD h0 hn, fun h ↦ ?_, ?_⟩, rfl, funext fun p ↦ propext ?_, ?_⟩
      · have := toNat_ofInt_add hF.wrapD h0 (by omega)
        have h' := hal h
        rw [ha]
        change ((F.D + BitVec.ofInt 64 o).toNat) % _ = 0
        rw [← this] at h'
        exact_mod_cast h'
      · refine ⟨_, hV, ?_⟩
        split
        · exact ⟨ha, rfl⟩
        · exact Nat.le_refl _
      · unfold VOp.copied VOp.ocopied copiedAt Rng
        dsimp only
        rw [ho, ha]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact ⟨j, .inl hj, rfl⟩
          · exact ⟨o + i, .inr (by dsimp only; omega), ofInt_add_ofNat _ _ _⟩
        · rintro ⟨j, hj | hj, rfl⟩
          · exact .inl ⟨j, hj, rfl⟩
          · dsimp only at hj
            refine .inr ⟨(j - o).toNat, by omega, ?_⟩
            show _ = F.D + BitVec.ofInt 64 o + _
            rw [ofInt_add_ofNat]
            congr 2
            omega
      · unfold VOp.ocopied
        dsimp only
        rw [ho]
        rintro j (hj | hj)
        · exact hC j hj
        · dsimp only at hj; omega
    · exact h.elim

theorem OGoods.goods (hF : F.Ok) {g : Reg64 → BitVec 64} (hρ : ρ.Ok F g) : ∀ {ops : List VOp} {V : OHeld} {C : Int → Prop}, (F.fill = none ∨ ops.all (fun o ↦ !o.isLoad) = true) →
    (∀ j, C j → 0 ≤ j ∧ j < F.n) → OGoods F ρ ops V C → Goods g F.d0 (F.S - F.D) F.byte ops (heldAt F V) (copiedAt F C) ∧ heldAfter g (F.S - F.D) ops (heldAt F V) = heldAt F (oheldAfter ρ ops V) ∧
      copiedAfter g ops (copiedAt F C) = copiedAt F (ocopiedAfter ρ ops C) ∧ ∀ j, ocopiedAfter ρ ops C j → 0 ≤ j ∧ j < F.n
  | [], _, _, _, hC, _ => ⟨trivial, rfl, rfl, hC⟩
  | o :: os, V, C, hl, hC, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨h1, h2, h3, h4⟩ := VOp.OGood.good hF hρ hC (hl.imp id And.left) h.1
    have := OGoods.goods hF hρ (hl.imp id And.right) h4 h.2
    unfold Goods heldAfter copiedAfter
    rw [h2, h3]
    exact ⟨⟨h1, this.1⟩, this.2⟩

theorem length_mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by cases h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.length_cons, List.length_cons, length_mapM_some hbs]

/-- **A run of vector moves by offsets.** -/
theorem ops_then [Host] {code : List Directive} {k i n : Nat} (hp : Placed code k) {ops : List VOp} (hops : ((code.drop i).take n).mapM vop = some ops) (hn : ops.length = n)
    (hF : F.Ok) (hl : F.fill = none ∨ ops.all (fun o ↦ !o.isLoad) = true) (hρ : ρ.Ok F m.regs.get64) (h : OInv F V C m) (hg : OGoods F ρ ops V C) {R : @Post MachineState}
    (hR : ∀ m', SameRegs m m' → OInv F (oheldAfter ρ ops V) (ocopiedAfter ρ ops C) m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + (i + n))⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := hg.goods hF hρ hl h.bound
  have hlen : ((code.drop i).take n).length = n := (length_mapM_some hops).symm.trans hn
  have hin : ((code.drop i).take n).IsInfixAt Host.prog (k + i) := by
    have : ((code.drop i).take n).IsInfixAt code i := List.take_prefix _ _
    by_cases hz : (code.drop i).take n = []
    · rw [hz]; exact List.nil_prefix
    · exact this.trans hp.1 hz
  refine vops_then hin hops h.inv h1 fun m' hs hc ↦ ?_
  rw [hlen, Nat.add_assoc]
  exact hR m' hs ⟨by rw [← h2, ← h3]; exact hc, h4⟩

section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A walk without vector moves and stores.** -/
theorem gpr_then {env : Env} (hp : Placed code k) {i : Nat} {regions : List Nat} {labels : List (Label × Nat)} {lv : List Leaf}
    (hw : run code jt cuts i (gprInit regions labels) = some lv) (hq : lv.all (fun lf ↦ quiet lf.S) = true) (hwf : env.WFRo)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env { init regions [] labels with roRegions := List.range regions.length } st.data)
    (hro : env.roRegions = List.range regions.length) (hz : env.zmms = st.data.zmms.get512) (hd : env.mem0 = st.data.dmem) (hdf : env.df = st.data.df) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Quiet st.data st'.data → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  have hm' : Match env (gprInit regions labels) st.data :=
    { regs := hm.regs, flags := hm.flags, regions := hm.regions, mem := hm.mem, labels := hm.labels, bounds := hm.bounds, aliases := hm.aliases, outside := hm.outside,
      known := hm.known, roRegions := hro.symm, df := hm.df
      vregs := fun r ls h ↦ by
        have : ls = mkLanes 8 (Sym.vreg r) := by cases r <;> cases h <;> rfl
        rw [this, ← hz]
        exact vecOk_vreg r }
  refine walk_cases hp hw hwf (fun _ h ↦ mem_of_allOf hret h) hpc hm' fun lf hlf st' h ↦ mem_of_allOf cont hlf st' h ?_
  have hlq := List.all_eq_true.mp hq lf hlf
  simp only [quiet, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hlq
  refine ⟨(h.1.dmem_eq_ro hwf hlq.1).trans hd, fun r ↦ ?_, h.1.df.trans hdf⟩
  have hv : lf.S.vreg r = some (mkLanes 8 (Sym.vreg r)) := by
    unfold SState.vreg
    rw [hlq.2]
    cases r <;> rfl
  have h1 := h.1.vregs r _ hv
  rw [← hz]
  have h2 : VecOk env (mkLanes 8 (Sym.vreg r)) (env.zmms r) := vecOk_vreg r
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi : i < 512 := hi
  have := congrArg (fun x : BitVec 64 ↦ x.getLsbD (i % 64)) ((h1 (i / 64) (by omega)).trans (h2 (i / 64) (by omega)).symm)
  simpa [lane64, show 64 * (i / 64) + i % 64 = i by omega, Nat.mod_lt] using this

end

end

/-! ## The arithmetic of a run -/

public section

theorem Val.add_src (o c : Int) : (Val.src o).add c = .src (o + c) := rfl
theorem Val.add_dst (o c : Int) : (Val.dst o).add c = .dst (o + c) := rfl
theorem Val.add_num (o c : Int) : (Val.num o).add c = .num (o + c) := rfl
theorem lookup_same (r : Reg64) (v : Val) (l : Roles) : List.lookup r ((r, v) :: l) = some v := by cases r <;> rfl
theorem lookup_ne {r r' : Reg64} (h : (r == r') = false) (v : Val) (l : Roles) : List.lookup r ((r', v) :: l) = List.lookup r l := by
  rw [List.lookup_cons, h]

end

/-- `offsets [ops, roles, held]` computes what a run of literal operations asks and leaves, as arithmetic. -/
macro "offsets" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { decide := true, maxSteps := 2000000 }) only [OGoods, VOp.OGood, VOp.oheld, VOp.ocopied, oheldAfter, ocopiedAfter, Adr.val, Val.add_src, Val.add_dst, Val.add_num, lookup_same,
    lookup_ne, Option.map_some, AvxWidth.bytes, reduceCtorEq, ↓reduceIte, true_and, and_true, false_or, or_false, forall_const, implies_true, not_false_eq_true, Option.some.injEq,
    Prod.mk.injEq, Int.zero_add, Int.add_zero, BitVec.reduceToInt, Int.cast_ofNat_Int, false_implies, $ls,*])

open Lean Elab Command Meta in
/-- Adds `name`, the operations of the directives `ds`, and `name.eq`, that they are. -/
public meta def addVecOps (name : Name) (src : String) (v : Option (List VOp)) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let some ops := v | throwError "vec_ops {declName}: a directive is no vector move"
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "vec_ops: cannot parse the term: {e}"
  liftTermElabM do
    let ty := toTypeExpr (List VOp)
    addDecl (.defnDecl (mkDefinitionValEx declName [] ty (toExpr ops) .abbrev .safe []))
    enableRealizationsForConst declName
    let lhs ← instantiateMVars (← Term.elabTermAndSynthesize stx (toTypeExpr (Option (List VOp))))
    let rhs := mkApp2 (mkConst ``Option.some [0]) ty (mkConst declName)
    addDecl (.thmDecl { name := declName ++ `eq, levelParams := [], type := ← mkEq lhs rhs, value := ← mkEqRefl rhs })
    logInfo m!"vec_ops {declName}: {ops.length} operations"

/-- `vec_ops name := code i n`: the vector moves of the `n` directives of `code` from `i`, and the theorem `name.eq`, checked by the kernel. -/
syntax (name := vecOps) "vec_ops " ident " := " ident num num : command

macro_rules
  | `(vec_ops $n := $c $i $l) => do
    let src := s!"List.mapM ProverGlibc.vop (List.take {l.getNat} (List.drop {i.getNat} {c.getId}))"
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        ProverGlibc.addVecOps $(Lean.quote n.getId) $(Lean.quote src) (List.mapM ProverGlibc.vop (List.take $l (List.drop $i $c))))

end ProverGlibc
