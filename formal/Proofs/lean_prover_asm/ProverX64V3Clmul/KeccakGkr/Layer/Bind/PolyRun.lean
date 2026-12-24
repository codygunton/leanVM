module

public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.PolyArith
public import ProverX64V3Clmul.Field.Powers.Contract
public import ProverX64V3Clmul.Field.Inv.Frame
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Field.Clmul
public import ProverX64V3Clmul.Runtime.Common

/-!
# `bind`'s `poly_eval`, run

`poly_run`: from `b5` (directive `30`), with the challenge `r` at R14, the coefficients
`c0, c1, c2` at R12 and `G_SPILL` at its label, the machine runs the six parts (`PolySym`) and
reaches `b6` (`166`) or, when the point is full, `b7` (`181`), with `value` (R15 at the entry)
holding `horner`, `(c2 r + c1) r + c0`, memory changed only there, R15 the point's length and
the registers the parts keep as they were.

Each part runs in the environment of the machine at its start (`penv`); its vector registers are
their own lanes (`own`), so that a part's results carry to the next by the lanes' values
(`own_ok`, `own_val`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverBind
open ProverX64V3Clmul.Pool (slice)
open ProverX64V3Clmul.Field.Powers (F192At gSpillLo gSpillHi tableLanes lo64 hi64)

@[expose] public section

/-- `poly_eval`'s arguments: the challenge at `out`, the coefficients at `cf`, `value` at `vp`, the
point's `Vec` at `pa`; the challenge `r` and the coefficients `c0`, `c1`, `c2`. -/
structure PolyArgs where
  out : BitVec 64
  cf : BitVec 64
  vp : BitVec 64
  pa : BitVec 64
  r : F192
  c0 : F192
  c1 : F192
  c2 : F192

/-- `poly_eval(coeffs, r)` as the code computes it: `(c2 r + c1) r + c0`. -/
def PolyArgs.horner (A : PolyArgs) : F192 :=
  F192.add (mul (F192.add (mul A.c2 A.r) A.c1) A.r) A.c0

/-- The parts' regions. -/
def PolyArgs.regions [Kraken.Labels] (A : PolyArgs) : List (BitVec 64 × Nat) :=
  [(A.out, 24), (A.cf, 72), (A.vp, 24), (A.pa, 24), (addrOf tabLabel, 16)]

/-- The regions but `value`'s, which only it writes. -/
def PolyArgs.others [Kraken.Labels] (A : PolyArgs) : List (BitVec 64 × Nat) :=
  [(A.out, 24), (A.cf, 72), (A.pa, 24), (addrOf tabLabel, 16)]

/-- A part's environment: the machine `d` at its start, the regions. -/
abbrev penv [Kraken.Labels] (A : PolyArgs) (d : MachineData) : Env :=
  { Env.ofMachine d A.regions with roRegions := [0, 1, 3, 4] }

/-- **What the run needs at `b5`.** -/
structure PolyPre [Kraken.Labels] (A : PolyArgs) (d : MachineData) : Prop where
  r14 : reg d .r14 = A.out
  r12 : reg d .r12 = A.cf
  r15 : reg d .r15 = A.vp
  rbx : reg d .rbx = A.pa
  noWrap : ∀ e ∈ A.regions, NoWrap e.1 e.2
  mapped : ∀ e ∈ A.regions, Mapped d.dmem e.1 e.2
  vpApart : ∀ e ∈ A.others, Apart A.vp 24 e.1 e.2
  tab16 : (addrOf tabLabel).toNat % 16 = 0
  tabLo : KeccakF.WordAt d.dmem (addrOf tabLabel) (BitVec.ofNat 64 gSpillLo)
  tabHi : KeccakF.WordAt d.dmem (addrOf tabLabel + 8#64) (BitVec.ofNat 64 gSpillHi)
  rv : F192At d.dmem A.out A.r
  cv0 : F192At d.dmem A.cf A.c0
  cv1 : F192At d.dmem (A.cf + 24#64) A.c1
  cv2 : F192At d.dmem (A.cf + 48#64) A.c2

end

public section

/-! ## Lanes across parts -/

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem vlaneAt_two {a b : Sym} {j : Nat} (hj : 2 ≤ j) : vlaneAt [a, b] j = .lit 0 := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

/-- **A register's own lanes**, at the next part, from two lanes at the last. -/
theorem own_ok {env : Env} {a b : Sym} {A : PolyArgs} {d : MachineData} {r : RegMm}
    (h : VecOk env [a, b] (d.zmms.get512 r)) : VecOk (penv A d) (own r).2 (d.zmms.get512 r) := by
  intro j hj
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 =>
    rw [h (j + 2) hj, vlaneAt_two (by omega)]
    show (Sym.lit 0).eval env = (vlaneAt [vr r 0, vr r 1] (j + 2)).eval (penv A d)
    rw [vlaneAt_two (by omega)]
    rfl

/-- The values of a register's own lanes, from two lanes at the last part. -/
theorem own_val {env : Env} {a b : Sym} {A : PolyArgs} {d : MachineData} {r : RegMm}
    (h : VecOk env [a, b] (d.zmms.get512 r)) :
    (vr r 0).eval (penv A d) = a.eval env ∧ (vr r 1).eval (penv A d) = b.eval env :=
  ⟨h 0 (by decide), h 1 (by decide)⟩

/-- Literal lanes, in any environment. -/
theorem table_ok {env env' : Env} {x : BitVec 512} (h : VecOk env tableLanes x) :
    VecOk env' tableLanes x := by
  intro j hj
  rw [h j hj]
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => rfl

/-- Two zero lanes, from lanes each of value zero. -/
theorem zero_ok {env env' : Env} {a b : Sym} {x : BitVec 512} (h : VecOk env [a, b] x)
    (ha : a.eval env = 0) (hb : b.eval env = 0) : VecOk env' zero2 x := by
  intro j hj
  rw [h j hj]
  match j with
  | 0 => exact ha
  | 1 => exact hb
  | j + 2 => rw [vlaneAt_two (by omega)]; rfl

theorem zeroish_eval {env : Env} : ∀ {s : Sym}, zeroish s = true → s.eval env = 0
  | .lit 0, _ => rfl
  | .bin .xor .W64 a b, h => by
    simp only [zeroish, Bool.and_eq_true] at h
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, zeroish_eval h.1, zeroish_eval h.2,
      BitVec.xor_self]
    rfl
  | .bin .clmul .W64 (.lit 0) _, _ => by
    simp only [Sym.eval, BinOp.apply, ext_W64]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, ProverAsm.Field.zero_clmul]
    rfl
  | .bin .clmulhi .W64 (.lit 0) _, _ => by
    simp only [Sym.eval, BinOp.apply, ext_W64]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, ProverAsm.Field.zero_clmul]
    rfl

/-- A register `q1` leaves zeroish: two zero lanes at the next part. -/
theorem zeroish_ok {env env' : Env} {o : Option (List Sym)} {x : BitVec 512}
    (hv : ∀ ls, o = some ls → VecOk env ls x) (hz : (o.getD []).all zeroish = true)
    (hl : o.map List.length = some 2) : VecOk env' zero2 x := by
  match o, hl with
  | some [a, b], _ =>
    simp only [Option.getD_some, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hz
    exact zero_ok (hv _ rfl) (zeroish_eval hz.1) (zeroish_eval hz.2)

/-! ## The environments -/

theorem penv_base (A : PolyArgs) (d : MachineData) :
    (penv A d).base 0 = A.out ∧ (penv A d).base 1 = A.cf ∧ (penv A d).base 2 = A.vp ∧
      (penv A d).base 3 = A.pa ∧ (penv A d).base 4 = addrOf tabLabel :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A part's environment is well formed** where the regions are mapped. -/
theorem penv_wf {A : PolyArgs} {d : MachineData} (hnw : ∀ e ∈ A.regions, NoWrap e.1 e.2)
    (hmap : ∀ e ∈ A.regions, Mapped d.dmem e.1 e.2)
    (hap : ∀ e ∈ A.others, Apart A.vp 24 e.1 e.2) : (penv A d).WFRo where
  noWrap r b n h := hnw _ (List.mem_of_getElem? h)
  mapped r b n h := hmap _ (List.mem_of_getElem? h)
  disjointOf r r' b b' n n' hro hne h h' := by
    have hR : (penv A d).regions = A.regions := rfl
    have hRo : (penv A d).roRegions = [0, 1, 3, 4] := rfl
    rw [hR] at h h'
    rw [hRo] at hro
    have hr2 : r = 2 := by
      match r, h with
      | 0, _ => simp at hro
      | 1, _ => simp at hro
      | 2, _ => rfl
      | 3, _ => simp at hro
      | 4, _ => simp at hro
      | _ + 5, h => simp [PolyArgs.regions] at h
    subst hr2
    simp only [PolyArgs.regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hmem : (b', n') ∈ A.others := by
      match r', h' with
      | 0, h' => simp only [PolyArgs.regions, List.getElem?_cons_zero, Option.some.injEq] at h'; simp [PolyArgs.others, ← h']
      | 1, h' => simp only [PolyArgs.regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'; simp [PolyArgs.others, ← h']
      | 2, _ => exact absurd rfl hne
      | 3, h' => simp only [PolyArgs.regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'; simp [PolyArgs.others, ← h']
      | 4, h' => simp only [PolyArgs.regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'; simp [PolyArgs.others, ← h']
      | _ + 5, h' => simp [PolyArgs.regions] at h'
    have := hap _ hmem
    unfold Apart at this
    exact this

omit [Kraken.Labels] in
theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A part's state describes the machine** `d` at its start: the regions' registers, `G_SPILL`'s
words at its 16-aligned label, the vector registers' lanes. -/
theorem match_polyS {A : PolyArgs} {d : MachineData} {vrs : List (RegMm × List Sym)}
    (h14 : reg d .r14 = A.out) (h12 : reg d .r12 = A.cf) (h15 : reg d .r15 = A.vp)
    (hbx : reg d .rbx = A.pa) (h16 : (addrOf tabLabel).toNat % 16 = 0)
    (hlo : KeccakF.WordAt d.dmem (addrOf tabLabel) (BitVec.ofNat 64 gSpillLo))
    (hhi : KeccakF.WordAt d.dmem (addrOf tabLabel + 8#64) (BitVec.ofNat 64 gSpillHi))
    (hv : ∀ p ∈ vrs, VecOk (penv A d) p.2 (d.zmms.get512 p.1)) :
    Match (penv A d) (polyS vrs) d :=
  { match_ofMachine_ro (m := d) (regions := A.regions) (ro := [0, 1, 3, 4])
      (sregions := [24, 72, 24, 24, 16]) (known := []) (labels := [(tabLabel, 4)])
      (bounds := [alignFact 4 16])
      (aliases := [(.reg .r14, 0, 0), (.reg .r12, 1, 0), (.reg .r15, 2, 0), (.reg .rbx, 3, 0)])
      ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial ⟨rfl, trivial⟩
      ⟨by
        show ((Sym.bin .and .W64 (.ptr 4 0) (.lit 15)).eval (penv A d)).toNat < 1
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
          ProverX64V3Clmul.Field.Inv.and15]
        show (addrOf tabLabel).toNat % 16 < 1
        omega, trivial⟩
      ⟨by show reg d .r14 = A.out + BitVec.ofInt 64 0; rw [h14, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero],
        by show reg d .r12 = A.cf + BitVec.ofInt 64 0; rw [h12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero],
        by show reg d .r15 = A.vp + BitVec.ofInt 64 0; rw [h15, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero],
        by show reg d .rbx = A.pa + BitVec.ofInt 64 0; rw [hbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ with
    known := by
      intro w hw i hi
      change w ∈ [⟨4, 0, 8, .lit gSpillLo⟩, ⟨4, 8, 8, .lit gSpillHi⟩] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rw [show (penv A d).base 4 = addrOf tabLabel from rfl]
      · have := hlo i (by simpa using hi)
        simp only [List.getElem_map, List.getElem_range] at this
        simpa [Sym.eval] using this
      · have := hhi i (by simpa using hi)
        simp only [List.getElem_map, List.getElem_range] at this
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat] at this
        simpa [Sym.eval] using this
    vregs := fun r ls h ↦ hv (r, ls) (NativeRustcX64.Sym.Cfg.vlookup_mem h) }

end

public section
variable [Host]

omit [Host] in
theorem b5_length : b5.length = 136 := by rfl

omit [Host] in
theorem slice_length {i n : Nat} (h : i + n ≤ 136) : (slice b5 i n).length = n := by
  simp only [slice, List.length_take, List.length_drop, b5_length]
  omega

/-- **A part**, run from its directive `i` of `b5`. -/
theorem part {k : Nat} (hp : Placed code k) {i n : Nat} (hi : i ≤ b5.length)
    (hn : (slice b5 i n).length = n) {S S' : SState} {x : Exit}
    (hx : exec (slice b5 i n) S = some (S', x)) {env : Env} (hwf : env.WFRo)
    (hnc : ∀ l, x ≠ .call l) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset + i))
    (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + b5Offset + (i + n))) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨m, pc⟩ := st
  simp only at hpc hm
  subst hpc
  refine exec_then_ro (hk5.slice' i n hi) hx hwf (fun l h ↦ absurd h (hnc l)) hm fun st h1 h2 ↦
    cont st h1 ?_
  rwa [hn, Nat.add_assoc (k + b5Offset) i n] at h2

end

/-! ## The values -/

public section
variable [Kraken.Labels]

/-- An `F192`'s limbs at offset `o` of a region whose base is `a`. -/
theorem f192_loads {env : Env} {r o : Nat} {a : BitVec 64} {e : F192} (hb : env.base r = a)
    (h : F192At env.mem0 (a + BitVec.ofNat 64 o) e) :
    (Sym.load r o 8).eval env = e.c0 ∧ (Sym.load r (o + 8) 8).eval env = e.c1 ∧
      (Sym.load r (o + 16) 8).eval env = e.c2 := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨KeccakF.load_of_wordAt (by rw [hb]; exact h0), KeccakF.load_of_wordAt (by
    rw [hb, ← add_add_ofNat]; exact h1), KeccakF.load_of_wordAt (by rw [hb, ← add_add_ofNat]; exact h2)⟩

/-- The registers a part keeps, from its state. -/
theorem kept_of {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hk : ∀ r ∈ keptRegs, S.reg r = some (.reg r)) : ∀ r ∈ keptRegs, reg m r = env.regs r :=
  fun r hr ↦ hm.regs r _ (hk r hr)

/-- `RIn` at the next part, the registers kept as their own lanes. -/
theorem RIn.step {A : PolyArgs} {d d' : MachineData} {x : F192} (h : RIn (penv A d) x)
    (hv : ∀ r ∈ rRegs, VecOk (penv A d) (own r).2 (d'.zmms.get512 r)) : RIn (penv A d') x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have v0 := own_val (A := A) (hv .mm0 (by simp [rRegs]))
  have v1 := own_val (A := A) (hv .mm1 (by simp [rRegs]))
  have v2 := own_val (A := A) (hv .mm2 (by simp [rRegs]))
  have v4 := own_val (A := A) (hv .mm4 (by simp [rRegs]))
  exact ⟨v1.1.trans h0, v1.2.trans h1, v4.1.trans h2, v4.2.trans h3, v2.1.trans h4, v0.2.trans h5⟩

/-- Lanes `[a, b]` of a register, as `DIn`. -/
theorem DIn.of {env : Env} {A : PolyArgs} {d : MachineData} {v : RegMm} {a b : Sym} {dd : BitVec 128}
    (h : VecOk env [a, b] (d.zmms.get512 v)) (ha : a.eval env = lo64 dd) (hb : b.eval env = hi64 dd) :
    DIn (penv A d) v dd :=
  ⟨(own_val h).1.trans ha, (own_val h).2.trans hb⟩

end

/-! ## The run -/

@[expose] public section

/-- **What the run leaves** at `b6` or `b7`, from `d` at `b5`. -/
def PolyPost [Host] (k : Nat) (A : PolyArgs) (d : MachineData) (st : MachineState) : Prop :=
  F192At st.data.dmem A.vp A.horner ∧ SameOutside d.dmem st.data.dmem (InRange A.vp 24) ∧
    Kept d.dmem st.data.dmem ∧ (∀ r ∈ keptRegs, reg st.data r = reg d r) ∧
    reg st.data .r15 = (Sym.load 3 16 8).eval (penv A d) ∧ st.data.df = d.df ∧
    st.pc = if (Sym.load 3 16 8).eval (penv A d) = (Sym.load 3 0 8).eval (penv A d)
      then Host.addrOf (k + b7Offset) else Host.addrOf (k + b6Offset)

end

public section

variable [Kraken.Labels]

theorem lit0_eval {env : Env} : (Sym.lit 0).eval env = 0 := rfl

omit [Kraken.Labels] in
theorem zero_xor64 (x : BitVec 64) : (0 : BitVec 64) ^^^ x = x := BitVec.zero_xor

/-- A load in a part's environment reads the machine's memory. -/
theorem penv_load {A : PolyArgs} {d d' : MachineData} (h : d'.dmem = d.dmem) (r o n : Nat) :
    (Sym.load r o n).eval (penv A d') = (Sym.load r o n).eval (penv A d) := by
  simp only [Sym.eval, Env.load]
  rw [show (penv A d').mem0 = d'.dmem from rfl, show (penv A d).mem0 = d.dmem from rfl, h]
  rfl

/-- The coefficients' loads where memory is the entry's. -/
theorem coeff_loads {A : PolyArgs} {d d' : MachineData} (P : PolyPre A d) (h : d'.dmem = d.dmem) :
    CIn (penv A d') 0 A.c0 ∧ CIn (penv A d') 24 A.c1 ∧ CIn (penv A d') 48 A.c2 := by
  have hb : (penv A d').base 1 = A.cf := rfl
  have hm : (penv A d').mem0 = d.dmem := h
  refine ⟨f192_loads hb ?_, f192_loads hb ?_, f192_loads hb ?_⟩ <;> rw [hm]
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.cv0
  · exact P.cv1
  · exact P.cv2

/-- The challenge's loads at the entry. -/
theorem r_loads {A : PolyArgs} {d : MachineData} (P : PolyPre A d) :
    (rL 0).eval (penv A d) = A.r.c0 ∧ (rL 8).eval (penv A d) = A.r.c1 ∧
      (rL 16).eval (penv A d) = A.r.c2 :=
  f192_loads (o := 0) rfl (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.rv)

end

public section

variable [Host]

/-- **`poly_eval`, run** (`b5`): from `d` at directive `30`, `PolyPost` at `b6` or `b7`. -/
theorem poly_run {k : Nat} (hp : Placed code k) {A : PolyArgs} {d : MachineData} (P : PolyPre A d)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset)) (hd : st.data = d)
    {R : MachineState → Prop}
    (cont : ∀ st', PolyPost k A d st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  subst hd
  have hwf : ∀ d' : MachineData, d'.dmem = st.data.dmem → (penv A d').WFRo := fun d' he ↦
    penv_wf P.noWrap (fun e he' ↦ by rw [he]; exact P.mapped e he') P.vpApart
  have hregs : ∀ {d' : MachineData}, d'.dmem = st.data.dmem → (∀ r ∈ keptRegs, reg d' r = reg st.data r) →
      reg d' .r15 = A.vp → ∀ {vrs : List (RegMm × List Sym)},
      (∀ p ∈ vrs, VecOk (penv A d') p.2 (d'.zmms.get512 p.1)) → Match (penv A d') (polyS vrs) d' :=
    fun {d'} he hk h15 vrs hv ↦ match_polyS
      ((hk .r14 (by simp [keptRegs])).trans P.r14) ((hk .r12 (by simp [keptRegs])).trans P.r12) h15
      ((hk .rbx (by simp [keptRegs])).trans P.rbx) P.tab16 (by rw [he]; exact P.tabLo)
      (by rw [he]; exact P.tabHi) hv
  have hnf : ∀ l, Exit.fall ≠ .call l := fun l h ↦ by cases h
  obtain ⟨rl0, rl8, rl16⟩ := r_loads P
  -- `q1`: `r`'s limbs, the zero products.
  have m1 : Match (penv A st.data) s1 st.data :=
    hregs rfl (fun _ _ ↦ rfl) P.r15 (vrs := []) (fun p hp ↦ by cases hp)
  refine part hp (i := 0) (n := 22) (by rw [b5_length]; omega) (slice_length (by omega)) q1.run
    (hwf _ rfl) (by rw [q1_exit]; exact hnf) (by rw [hpc, Nat.add_zero]) m1 fun st1 hm1 hpc1 ↦ ?_
  rw [q1_exit] at hpc1
  obtain ⟨hmem1, -, hv1, hv4, hv2, hv0, hz9, hz3, hz5, hl9, hl3, hl5⟩ := q1_out
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro (hwf _ rfl) hmem1
  have hk1 : ∀ r ∈ keptRegs, reg st1.data r = reg st.data r := kept_of hm1 q1_keep
  have h15_1 : reg st1.data .r15 = A.vp := (hm1.regs .r15 _ q1_r15.1).trans P.r15
  have vk1 := hm1.vregs .mm1 _ hv1
  have vk4 := hm1.vregs .mm4 _ hv4
  have vk2 := hm1.vregs .mm2 _ hv2
  have vk0 := hm1.vregs .mm0 _ hv0
  have rin1 : RIn (penv A st1.data) A.r := by
    refine ⟨(own_val vk1).1.trans rl0, (own_val vk1).2.trans rl8, (own_val vk4).1.trans ?_,
      (own_val vk4).2.trans ?_, (own_val vk2).1.trans rl16, (own_val vk0).2.trans ?_⟩ <;>
    simp only [ProverX64V3Clmul.Field.Powers.eval_xr, rl0, rl8, rl16]
  -- `q2`: `acc = c2`.
  have m2 : Match (penv A st1.data) s2 st1.data :=
    hregs hd1 hk1 h15_1
      (vrs := [(RegMm.mm9, zero2), (RegMm.mm3, zero2), (RegMm.mm5, zero2)] ++ rRegs.map own)
      fun p hp ↦ by
        simp only [rRegs, own, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact zeroish_ok (fun ls h ↦ hm1.vregs .mm9 ls h) hz9 hl9
        · exact zeroish_ok (fun ls h ↦ hm1.vregs .mm3 ls h) hz3 hl3
        · exact zeroish_ok (fun ls h ↦ hm1.vregs .mm5 ls h) hz5 hl5
        · exact own_ok vk0
        · exact own_ok vk1
        · exact own_ok vk2
        · exact own_ok vk4
  refine part hp (i := 22) (n := 25) (by rw [b5_length]; omega) (slice_length (by omega)) q2.run
    (hwf _ hd1) (by rw [q2_exit]; exact hnf) hpc1 m2 fun st2 hm2 hpc2 ↦ ?_
  rw [q2_exit] at hpc2
  obtain ⟨hmem2, ht2, hacc2, hrdx2, hr2⟩ := q2_out
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq_ro (hwf _ hd1) hmem2).trans hd1
  have hk2 : ∀ r ∈ keptRegs, reg st2.data r = reg st.data r := fun r hr ↦
    (kept_of hm2 q2_keep r hr).trans (hk1 r hr)
  have h15_2 : reg st2.data .r15 = A.vp := (hm2.regs .r15 _ q1_r15.2.1).trans h15_1
  have vr2 : ∀ r ∈ rRegs, VecOk (penv A st1.data) (own r).2 (st2.data.zmms.get512 r) :=
    fun r hr ↦ hm2.vregs r _ (hr2 r hr)
  have rin2 := rin1.step vr2
  obtain ⟨⟨c00, c01, c02⟩, ⟨c10, c11, c12⟩, ⟨c20, c21, c22⟩⟩ := coeff_loads P hd1
  simp only [Nat.reduceAdd] at c01 c02 c11 c12 c21 c22
  have vt2 := hm2.vregs .mm3 _ ht2
  have v52 := hm2.vregs .mm5 _ hacc2
  have acc2 : AccIn (penv A st2.data) A.c2 := by
    refine ⟨(own_val v52).1.trans ?_, (own_val v52).2.trans ?_, (hm2.regs .rdx _ hrdx2).trans ?_⟩ <;>
    simp only [ProverX64V3Clmul.Field.Powers.eval_xr, c20, c21, c22, lit0_eval, zero_xor64]
  -- `q3`: the products of `c2` and `r`.
  have m3 : Match (penv A st2.data) s3 st2.data :=
    hregs hd2 hk2 h15_2 (vrs := (RegMm.mm3, tableLanes) :: own .mm5 :: rRegs.map own) fun p hp ↦ by
      simp only [rRegs, own, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact table_ok vt2
      · exact own_ok v52
      all_goals exact own_ok (vr2 _ (by simp [rRegs]))
  refine part hp (i := 47) (n := 18) (by rw [b5_length]; omega) (slice_length (by omega)) q3.run
    (hwf _ hd2) (by rw [q3_exit]; exact hnf) hpc2 m3 fun st3 hm3 hpc3 ↦ ?_
  rw [q3_exit] at hpc3
  obtain ⟨hmem3, ht3, h73, h63, h53, hr3⟩ := q3_out
  have hd3 : st3.data.dmem = st.data.dmem := (hm3.dmem_eq_ro (hwf _ hd2) hmem3).trans hd2
  have hk3 : ∀ r ∈ keptRegs, reg st3.data r = reg st.data r := fun r hr ↦
    (kept_of hm3 q3_keep r hr).trans (hk2 r hr)
  have h15_3 : reg st3.data .r15 = A.vp := (hm3.regs .r15 _ q1_r15.2.2.1).trans h15_2
  have vr3 : ∀ r ∈ rRegs, VecOk (penv A st2.data) (own r).2 (st3.data.zmms.get512 r) :=
    fun r hr ↦ hm3.vregs r _ (hr3 r hr)
  have rin3 := rin2.step vr3
  have vt3 := hm3.vregs .mm3 _ ht3
  obtain ⟨p0l, p0h, p1l, p1h, p2l, p2h⟩ := prod3 rin2 acc2
  have v73 := hm3.vregs .mm7 _ h73
  have v63 := hm3.vregs .mm6 _ h63
  have v53 := hm3.vregs .mm5 _ h53
  have d03 : DIn (penv A st3.data) .mm7 (mulUnreduced A.c2 A.r).d0 := DIn.of v73 p0l p0h
  have d13 : DIn (penv A st3.data) .mm6 (mulUnreduced A.c2 A.r).d1 := DIn.of v63 p1l p1h
  have d23 : DIn (penv A st3.data) .mm5 (mulUnreduced A.c2 A.r).d2 := DIn.of v53 p2l p2h
  -- `q4`: `acc = c2 r + c1`.
  have m4 : Match (penv A st3.data) s4 st3.data :=
    hregs hd3 hk3 h15_3
      (vrs := [(RegMm.mm3, tableLanes), own .mm7, own .mm6, own .mm5] ++ rRegs.map own) fun p hp ↦ by
      simp only [rRegs, own, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact table_ok vt3
      · exact own_ok v73
      · exact own_ok v63
      · exact own_ok v53
      all_goals exact own_ok (vr3 _ (by simp [rRegs]))
  refine part hp (i := 65) (n := 24) (by rw [b5_length]; omega) (slice_length (by omega)) q4.run
    (hwf _ hd3) (by rw [q4_exit]; exact hnf) hpc3 m4 fun st4 hm4 hpc4 ↦ ?_
  rw [q4_exit] at hpc4
  obtain ⟨hmem4, ht4, h54, hrdx4, hr4⟩ := q4_out
  have hd4 : st4.data.dmem = st.data.dmem := (hm4.dmem_eq_ro (hwf _ hd3) hmem4).trans hd3
  have hk4 : ∀ r ∈ keptRegs, reg st4.data r = reg st.data r := fun r hr ↦
    (kept_of hm4 q4_keep r hr).trans (hk3 r hr)
  have h15_4 : reg st4.data .r15 = A.vp := (hm4.regs .r15 _ q1_r15.2.2.2.1).trans h15_3
  have vr4 : ∀ r ∈ rRegs, VecOk (penv A st3.data) (own r).2 (st4.data.zmms.get512 r) :=
    fun r hr ↦ hm4.vregs r _ (hr4 r hr)
  have rin4 := rin3.step vr4
  have vt4 := hm4.vregs .mm3 _ ht4
  have v54 := hm4.vregs .mm5 _ h54
  obtain ⟨-, ⟨e10, e11, e12⟩, -⟩ := coeff_loads P hd3
  simp only [Nat.reduceAdd] at e11 e12
  have acc4 : AccIn (penv A st4.data) (F192.add (mul A.c2 A.r) A.c1) := by
    rw [step_limbs]
    refine ⟨(own_val v54).1.trans ?_, (own_val v54).2.trans ?_, (hm4.regs .rdx _ hrdx4).trans ?_⟩
    · rw [red4_eval (by rw [eval_spS _ _ (by decide)]; rfl), d03.1, d03.2, e10, reduce_words]
    · rw [red4_eval (by rw [eval_spS _ _ (by decide)]; rfl), d13.1, d13.2, e11, reduce_words]
    · rw [red2_eval, d23.1, d23.2, e12, reduce_words]
  -- `q5`: the products of `c2 r + c1` and `r`.
  have m5 : Match (penv A st4.data) s5 st4.data :=
    hregs hd4 hk4 h15_4 (vrs := (RegMm.mm3, tableLanes) :: own .mm5 :: rRegs.map own) fun p hp ↦ by
      simp only [rRegs, own, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact table_ok vt4
      · exact own_ok v54
      all_goals exact own_ok (vr4 _ (by simp [rRegs]))
  refine part hp (i := 89) (n := 18) (by rw [b5_length]; omega) (slice_length (by omega)) q5.run
    (hwf _ hd4) (by rw [q5_exit]; exact hnf) hpc4 m5 fun st5 hm5 hpc5 ↦ ?_
  rw [q5_exit] at hpc5
  obtain ⟨hmem5, ht5, h25, h05, h15⟩ := q5_out
  have hd5 : st5.data.dmem = st.data.dmem := (hm5.dmem_eq_ro (hwf _ hd4) hmem5).trans hd4
  have hk5 : ∀ r ∈ keptRegs, reg st5.data r = reg st.data r := fun r hr ↦
    (kept_of hm5 q5_keep r hr).trans (hk4 r hr)
  have h15_5 : reg st5.data .r15 = A.vp := (hm5.regs .r15 _ q1_r15.2.2.2.2).trans h15_4
  have vt5 := hm5.vregs .mm3 _ ht5
  obtain ⟨p0l, p0h, p1l, p1h, p2l, p2h⟩ := prod5 rin4 acc4
  have v25 := hm5.vregs .mm2 _ h25
  have v05 := hm5.vregs .mm0 _ h05
  have v15 := hm5.vregs .mm1 _ h15
  have d05 : DIn (penv A st5.data) .mm2 (mulUnreduced (F192.add (mul A.c2 A.r) A.c1) A.r).d0 :=
    DIn.of v25 p0l p0h
  have d15 : DIn (penv A st5.data) .mm0 (mulUnreduced (F192.add (mul A.c2 A.r) A.c1) A.r).d1 :=
    DIn.of v05 p1l p1h
  have d25 : DIn (penv A st5.data) .mm1 (mulUnreduced (F192.add (mul A.c2 A.r) A.c1) A.r).d2 :=
    DIn.of v15 p2l p2h
  -- `q6`: `acc = (c2 r + c1) r + c0`, stored; the length check.
  have m6 : Match (penv A st5.data) s6 st5.data :=
    hregs hd5 hk5 h15_5 (vrs := [(RegMm.mm3, tableLanes), own .mm2, own .mm0, own .mm1]) fun p hp ↦ by
      simp only [own, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact table_ok vt5
      · exact own_ok v25
      · exact own_ok v05
      · exact own_ok v15
  have hwf5 := hwf _ hd5
  refine part hp (i := 107) (n := 29) (by rw [b5_length]; omega) (slice_length (by omega)) q6.run
    hwf5 (by rw [q6_exit]; intro l h; cases h) hpc5 m6 fun st6 hm6 hpc6 ↦ cont st6 ?_
  rw [q6_exit] at hpc6
  obtain ⟨h15r, hmem6⟩ := q6_out
  obtain ⟨⟨f00, f01, f02⟩, -, -⟩ := coeff_loads P hd5
  simp only [Nat.reduceAdd] at f01 f02
  have hb2 : (penv A st5.data).regions[2]? = some (A.vp, 24) := rfl
  have hw : ∀ (o : Nat) (v : Sym), o + 8 ≤ 24 → (∀ i < 8, findWrite 2 (o + i) q6.out.mem = some (v, i)) →
      KeccakF.WordAt st6.data.dmem (A.vp + BitVec.ofNat 64 o) (v.eval (penv A st5.data)) :=
    fun o v ho hf ↦ hm6.bytesAt_write hb2 ho hf
  have w0 := hw 0 _ (by omega) fun i hi ↦ by rw [hmem6]; interval_cases i <;> rfl
  have w8 := hw 8 _ (by omega) fun i hi ↦ by rw [hmem6]; interval_cases i <;> rfl
  have w16 := hw 16 _ (by omega) fun i hi ↦ by rw [hmem6]; interval_cases i <;> rfl
  rw [red6_eval (by rw [eval_spS _ _ (by decide)]; rfl), d05.1, d05.2, f00, reduce_words] at w0
  rw [red6_eval (by rw [eval_spS _ _ (by decide)]; rfl), d15.1, d15.2, f01, reduce_words] at w8
  rw [red2_eval, d25.1, d25.2, f02, reduce_words] at w16
  have hso : SameOutside st5.data.dmem st6.data.dmem (InRange A.vp 24) := by
    refine (hm6.sameOutside_ro hwf5).mono fun a ⟨w, hwm, b, sz, hb, h1, h2⟩ ↦ ?_
    have hnw : NoWrap A.vp 24 := P.noWrap (A.vp, 24) (by simp [PolyArgs.regions])
    unfold NoWrap at hnw
    rw [hmem6] at hwm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
    rcases hwm with rfl | rfl | rfl <;> simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2 <;> omega
  refine ⟨⟨by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0; rw [PolyArgs.horner, step_limbs]; exact w0,
      by rw [PolyArgs.horner, step_limbs]; exact w8, by rw [PolyArgs.horner, step_limbs]; exact w16⟩,
    hd5 ▸ hso, ?_, fun r hr ↦ (kept_of hm6 q6_keep r hr).trans (hk5 r hr), ?_, ?_, ?_⟩
  · have := hm6.kept_ro hwf5
    rwa [show (penv A st5.data).mem0 = st5.data.dmem from rfl, hd5] at this
  · exact (hm6.regs .r15 _ h15r).trans (penv_load hd5 3 16 8)
  · exact hm6.df.trans (hm5.df.trans (hm4.df.trans (hm3.df.trans (hm2.df.trans hm1.df))))
  · have h4 : Kraken.label! label_4 = Host.addrOf (k + b7Offset) := by
      rw [hp.label label_4_at, show label_4Offset = b7Offset by decide]
    have h6 : k + b5Offset + (107 + 29) = k + b6Offset := by
      rw [show b6Offset = b5Offset + 136 by decide, Nat.add_assoc]
    rw [hpc6]
    simp only [SBool.eval, CmpOp.apply, low_W64, penv_load hd5, beq_iff_eq, h4, h6]

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind
