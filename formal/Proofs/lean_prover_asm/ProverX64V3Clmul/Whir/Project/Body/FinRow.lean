module

public import ProverX64V3Clmul.Whir.Project.Body.FinBits
public import ProverX64V3Clmul.Whir.Project.Body.FinFams
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: the ring's terms go to the row

- `ring_bits`: `memset`, the transposed sums, and `memcpy`: the words `ksW` in the copy (`Cp`).
- `to_vec`: the code's count of its vector turns. `vecs_run`: four words a turn, `ones_run` the last four, each added to its entry of the row: `rowR`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

/-- **The words of the ring's terms**, in the copy. -/
def Cp (x : Fx) (Q : Projection) (d : DataMem) : Prop := ∀ w < 192, W8 d (x.fb + BitVec.ofNat 64 (cpO w)) (ksW Q w).lane.toBitVec

section
variable [Kraken.Labels] (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection)

/-- The first `w` terms of the ring are in the row. -/
structure AtK (w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  f : AtF y t o b Q (rowR y Q w) g d
  cp : Cp x Q d.dmem

/-- **Before vector turn `n`.** -/
structure AtVe (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : AtK x y t o b Q (4 * n) g d
  hn : n < 47
  v185 : g 185 = b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + 4 * n))
  v187 : g 187 = b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + 188))

/-- **Before word `m`** of the last four. -/
structure AtOn (m : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : AtK x y t o b Q m g d
  hm : m < 192
  v185 : g 185 = b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + m))

end

mutual
/-- The word `X` replaced by the number `c`. -/
def subS (X : Sym) (c : Nat) : Sym → Sym
  | .bin o w a b => if Sym.bin o w a b = X then .lit c else .bin o w (subS X c a) (subS X c b)
  | .un o w a => .un o w (subS X c a)
  | .ite p a b => .ite (subB X c p) (subS X c a) (subS X c b)
  | s => s
def subB (X : Sym) (c : Nat) : SBool → SBool
  | .cmp o w a b => .cmp o w (subS X c a) (subS X c b)
  | .not p => .not (subB X c p)
  | .and p q => .and (subB X c p) (subB X c q)
  | .or p q => .or (subB X c p) (subB X c q)
  | p => p
end

/-- The bytes from the ring's first entry of the row to its end, as the code computes them. -/
def lenS : Sym := .bin .sub .W64 n53 (.bin .add .W64 (.bin .shl .W64 (.var 59) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.var 59) (.lit 3)) (.lit 2)))
def cntS : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 lenS (.lit 768614336404564651))) (.lit 32))
/-- The code's count less one, the count, its rest by four, and the words of the vector turns, for 4608 bytes. -/
def q1S : Sym := .bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.lit 4608) (.lit 768614336404564651))) (.lit 3)
def q2S : Sym := .ite (.not (.cmp .ult .W64 q1S (.lit 192))) (.bin .add .W64 (.lit 192) (.lit 1)) (.bin .add .W64 q1S (.lit 1))
def q3S : Sym := .bin .and .W32 (.un .trunc .W32 q2S) (.lit 3)
def q4S : Sym := .bin .sub .W64 q2S (.ite (.cmp .eq .W32 q3S (.lit 0)) (.lit 4) q3S)
/-- The second operand. -/
def argB : Sym → Sym
  | .bin _ _ _ b => b
  | s => s

end

public section

mutual
theorem subS_eval [Kraken.Labels] {E : Env} {X : Sym} {c : Nat} (h : X.eval E = BitVec.ofNat 64 c) : ∀ s : Sym, (subS X c s).eval E = s.eval E := fun s ↦ by
  unfold subS
  split
  · split
    · rename_i e; rw [e, h]; rfl
    · simp only [Sym.eval]; rw [subS_eval h, subS_eval h]
  · simp only [Sym.eval]; rw [subS_eval h]
  · simp only [Sym.eval]; rw [subB_eval h, subS_eval h, subS_eval h]
  · rfl
termination_by s => sizeOf s
theorem subB_eval [Kraken.Labels] {E : Env} {X : Sym} {c : Nat} (h : X.eval E = BitVec.ofNat 64 c) : ∀ s : SBool, (subB X c s).eval E = s.eval E := fun s ↦ by
  unfold subB
  split
  · simp only [SBool.eval]; rw [subS_eval h, subS_eval h]
  · simp only [SBool.eval]; rw [subB_eval h]
  · simp only [SBool.eval]; rw [subB_eval h, subB_eval h]
  · simp only [SBool.eval]; rw [subB_eval h, subB_eval h]
  · rfl
termination_by s => sizeOf s
end

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {i n m : Nat} {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## The code's count -/

omit [Host] in
theorem s4612 : rv E4612.S1 .rax = .bin .add .W64 (.var 75) (.bin .mul .W64 (.bin .add .W64 (.var 59) (.bin .mul .W64 (.var 59) (.lit 2))) (.lit 8)) ∧
    rv E4612.S1 .rdx = .bin .add .W64 (rv E4612.S1 .rax) (argB (rv E4612.S1 .rdx)) := by decide +kernel
omit [Host] in
theorem red4612 : subS lenS 4608 (rv E4612.S1 .rcx) = q4S ∧ subS lenS 4608 (argB (rv E4612.S1 .rdx)) = .bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 q4S (.bin .mul .W64 q4S (.lit 2)))) (.lit 8) := by decide +kernel
omit [Host] in
theorem cl4612 [Kraken.Labels] (E : Env) : (subS lenS 4608 (rv E4612.S1 .rcx)).eval E = BitVec.ofNat 64 188 ∧ (subS lenS 4608 (argB (rv E4612.S1 .rdx))).eval E = BitVec.ofNat 64 (24 * 188) := by
  have h1 : q1S.eval E = 191#64 := by unfold q1S; simp only [Sym.eval]; decide +kernel
  have c2 : (SBool.not (.cmp .ult .W64 q1S (.lit 192))).eval E = false := by simp only [SBool.eval, h1, Sym.eval]; decide +kernel
  have h2 : q2S.eval E = 192#64 := by unfold q2S; rw [Sym.eval, c2, ite_eq_right Bool.false_ne_true]; simp only [Sym.eval, h1]; decide +kernel
  have h3 : q3S.eval E = 0#64 := by unfold q3S; simp only [Sym.eval, h2]; decide +kernel
  have c4 : (SBool.cmp .eq .W32 q3S (.lit 0)).eval E = true := by simp only [SBool.eval, h3, Sym.eval]; decide +kernel
  have h4 : q4S.eval E = 188#64 := by unfold q4S; rw [Sym.eval, h2, Sym.eval, c4, ite_eq_left rfl]; simp only [Sym.eval]; decide +kernel
  rw [red4612.1, red4612.2]
  exact ⟨h4, by simp only [Sym.eval, h4]; decide +kernel⟩
omit [Host] in
theorem rc4649 : ∀ p ∈ (c4649 0).regs, p.1.idx = 2 → p = (.rcx, .lit 188) := by decide +kernel

/-! ## The calls -/

/-- Bytes of the frame above the callees' slot. -/
theorem fr_range (T : Tk x k kf ka kd y t o) {a n : Nat} (ha : 8 ≤ a) (hn : a + n ≤ 11984) : NoWrap (x.fb + BitVec.ofNat 64 a) n ∧ (∀ q, InRange (x.fb + BitVec.ofNat 64 a) n q → x.Bd q) ∧
    ∀ q, InRange (x.fb + BitVec.ofNat 64 a) n q → ∃ i < n, q = x.fb + BitVec.ofNat 64 (a + i) := by
  have h1 := T.ok.rsp
  have h2 := T.ok.room
  have hF := T.F
  have e : x.fb.toNat = (rspOf x.m0).toNat - 11984 := by unfold Fx.fb; rw [hF, toNat_sub (by omega)]
  have ea : (x.fb + BitVec.ofNat 64 a).toNat = (rspOf x.m0).toNat - 11984 + a := by rw [toNat_add_ofNat _ _ (by omega)]; omega
  have nw : NoWrap (x.fb + BitVec.ofNat 64 a) n := by unfold NoWrap; omega
  refine ⟨nw, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [inRange_iff nw, ea] at hq; unfold Fx.Bd; rw [hF]; omega
  · obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff nw).1 hq).1 ((inRange_iff nw).1 hq).2
    exact ⟨i, hi, by rw [shift_add]⟩

/-- The words of the transposed sums over the slot of a return address. -/
theorem Kw.call {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (h : Kw x Q i n st.data.dmem) (H : HAt x k A (six y t b) P g st) (T : Tk x k kf ka kd y t o) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S [(0, 0, 8)] = true) : Kw x Q i n st'.data.dmem := fun w hw' ↦ by
  obtain ⟨v, h1, h2⟩ := h w hw'
  refine ⟨v, h1.same fun u hu ↦ ?_, h2⟩
  rw [shift_add]
  refine H.frameB T.ok hm hw (by rw [T.F]; omega) fun q hq ↦ ?_
  obtain rfl := List.mem_singleton.mp hq
  rw [ite_eq_left rfl]; right; show 8 ≤ _; omega

/-- A callee that writes bytes of the frame alone. -/
theorem AtF.call {R : Array E} {g' : Nat → BitVec 64} {d d' : MachineData} (T : Tk x k kf ka kd y t o) (hp : Hp x (six y t b) d) (H : AtF y t o b Q R g d) (hg : ∀ j, 18 ≤ j → j < 93 → g' j = g j)
    {W : BitVec 64 → Prop} (hs : Same x (six y t b) d.dmem d'.dmem W) (hW : ∀ q, W q → x.Bd q) : AtF y t o b Q R g' d' := H.to hg hs fun q hq ⟨c, hc, h⟩ ↦ by
  have := hW q hq
  have h1 := T.ok.room
  exact (T.ok.blk_off (hp.byte hc h).2).1 ((T.ok.scrR q).2 (by unfold Fx.Bd at this; omega))

/-- **From the last pattern to the sums' first element**: the words are cleared. -/
theorem ring_start (T : Tk x k kf ka kd y t o) (H : HAt x k c4528 (six y t b) (AtF y t o b Q (rowP y Q y.P)) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4573p (six y t b) (AtBe x y t o b Q 0) g' st') st := by
  have A := H.p
  have n := T.nums
  have V := A.gh.nv n
  have v59 := V.v59; have v53 := V.v53; have n5 := n.nT; have n6 := n.first; have n4 := n.rg
  have hroom := T.room
  refine H.walk T.ok T.pc E4528 ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c; omega
  obtain ⟨r1, r2, r3, r4, r5⟩ := g4528
  obtain ⟨w1, w2, w3⟩ := fr_range T (a := 664) (n := 1536) (by decide) (by decide)
  have b0 : (c4528.envAt k g st.data).regions[0]? = some (x.fb, 11992) := by rw [← H.fbase]; show (c4528.regions g)[0]? = _; rw [Cut.regions_get]; rfl
  refine (H.memset (B := c4564) (σ := []) (res := []) (lim := []) (clim := [(0, 664, 2200)]) (P' := AtBf x y t o b Q 0 0) T.ok hl.1 hl.2.2 (by rw [T.F]; omega) r2
    (dst := x.fb + BitVec.ofNat 64 664) (n := 1536) ?_ (by rw [show NativeRustcX64.reg st1.data .rdx = _ from hl.1.regs .rdx _ r4]; rfl) w1 (by decide) (fun q hq ↦ .inl (w2 q hq)) rfl (by rw [T.F]; exact r1)
    (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, _, _, b0, ?_⟩) (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) fun d2 _ hs _ hz ↦ ⟨?_, fun w hw ↦ ⟨0, fun u hu ↦ ?_, fun b hb ↦ ?_⟩⟩).bindR
      fun st2 H2 ↦ ?_
  · refine (hl.1.regs .rdi _ r3).trans ?_
    exact congrArg (· + BitVec.ofInt 64 664) (Env.base_eq b0)
  · have h1 := T.ok.rsp
    have h2 := T.ok.room
    have e : x.fb.toNat = (rspOf x.m0).toNat - 11984 := by unfold Fx.fb; rw [T.F, toNat_sub (by have := T.F; omega)]
    have hF := T.F
    rw [inRange_iff w1, toNat_add_ofNat _ _ (by omega)] at hq
    simp only; omega
  · refine A.call T H.hp (fun _ _ _ ↦ rfl) hs fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact absurd hq lim_none
    · exact w2 q hq
  · have := hz (8 * w + u) (by omega)
    rw [shift_add, ← Nat.add_assoc] at this
    rw [shift_add, this, show NativeRustcX64.reg st1.data .rsi = _ from hl.1.regs .rsi _ r5]
    exact congrArg some (show _ = NativeRustcX64.Sym.byteOf 0#64 u from by simp [NativeRustcX64.Sym.byteOf, Sym.eval])
  · rw [kbit_start]; simp
  · refine H2.walk T.ok T.pc E4564 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, H2.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.b.f.gh) T.F hl g4564 fun _ hs ↦
      ⟨⟨H2.p.f.calm (fun v _ h ↦ gOf_out fun p hp ↦ ?_) hs, H2.p.ks.leaf H2 T hl.1 (by decide +kernel)⟩, by decide, rfl, rfl⟩⟩, trivial⟩
    simp only [f4564, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp only <;> omega

/-- **The transposed words, copied.** -/
theorem ring_copy (T : Tk x k kf ka kd y t o) (H : HAt x k c4606 (six y t b) (AtBf x y t o b Q 64 0) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4612 (six y t b) (AtK x y t o b Q 0) g' st') st := by
  have A := H.p
  have hroom := T.room
  refine H.walk T.ok T.pc E4606 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := g4606
  obtain ⟨w1, w2, w3⟩ := fr_range T (a := 3776) (n := 1536) (by decide) (by decide)
  obtain ⟨z1, z2, z3⟩ := fr_range T (a := 664) (n := 1536) (by decide) (by decide)
  have h1 := T.ok.rsp
  have h2 := T.ok.room
  have hF := T.F
  have e : x.fb.toNat = (rspOf x.m0).toNat - 11984 := by unfold Fx.fb; rw [T.F, toNat_sub (by omega)]
  have ea : ∀ a ≤ 11984, (x.fb + BitVec.ofNat 64 a).toNat = (rspOf x.m0).toNat - 11984 + a := fun a ha ↦ by rw [toNat_add_ofNat _ _ (by omega)]; omega
  have b0 : (c4606.envAt k g st.data).regions[0]? = some (x.fb, 11992) := by rw [← H.fbase]; show (c4606.regions g)[0]? = _; rw [Cut.regions_get]; rfl
  refine (H.memcpy (B := c4612) (σ := []) (res := []) (lim := []) (clim := [(0, 3776, 5312)]) (P' := AtK x y t o b Q 0) T.ok hl.1 hl.2.2 (by rw [T.F]; omega) r2
    (dst := x.fb + BitVec.ofNat 64 3776) (src := x.fb + BitVec.ofNat 64 664) (n := 1536) ?_ ?_ (by rw [show NativeRustcX64.reg st1.data .rdx = _ from hl.1.regs .rdx _ r5]; rfl) w1 z1 (by decide)
    (fun q hq ↦ .inl (w2 q hq)) (fun q hq ↦ .inl ?_) ?_ rfl (by rw [T.F]; exact r1)
    (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, _, _, b0, ?_⟩) (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) fun d2 _ hs _ hz ↦ ⟨?_, fun w hw u hu ↦ ?_⟩).monoR fun st2 H2 ↦ ⟨_, H2⟩
  · refine (hl.1.regs .rdi _ r3).trans ?_
    exact congrArg (· + BitVec.ofInt 64 3776) (Env.base_eq b0)
  · refine (hl.1.regs .rsi _ r4).trans ?_
    exact congrArg (· + BitVec.ofInt 64 664) (Env.base_eq b0)
  · have := z2 q hq; unfold Fx.Bd at this; unfold Fx.Fr; omega
  · unfold Apart; rw [ea _ (by decide), ea _ (by decide)]; omega
  · rw [inRange_iff w1, ea _ (by decide)] at hq
    simp only; omega
  · rw [rowR_zero]
    refine A.f.call T H.hp (fun _ _ _ ↦ rfl) hs fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact absurd hq lim_none
    · exact w2 q hq
  · obtain ⟨v, v1, v2⟩ := (Kw.call A.ks H T hl.1 (show writesWithin E4606.S0 [(0, 0, 8)] = true by decide +kernel)) w hw
    have := hz (8 * w + u) (by omega)
    rw [shift_add, shift_add, ← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [← ks_of_bits hw v2, shift_add]
    exact this.trans (v1.get hu)

/-! ## The ring's entries of the row -/

omit [Host] in
theorem limb_ofK (a : K) {l : Nat} (hl : l < 3) : limb (ofK a) l = if l = 0 then a.lane.toBitVec else 0 := by interval_cases l <;> rfl

omit [Host] in
theorem rowR_get (hr : y.ring.first = y.T.ranges.length) (w q : Nat) : (rowR y Q w).getD q 0 = (rowP y Q y.P).getD q 0 +
    if y.T.ranges.length ≤ q ∧ q < y.T.ranges.length + w ∧ q < y.nT then ofK (ksW Q (q - y.T.ranges.length)) else 0 := by
  have := (ProverAsm.Model.Whir.StackOpen.modify_loop y.ring.first (fun w ↦ ofK (ksW Q w)) (rowP y Q y.P) w).2 q
  rw [rowP_size] at this
  unfold rowR
  rw [hr] at this ⊢
  exact this

/-- **A turn's words in the row.** -/
theorem AtK.add (T : Tk x k kf ka kd y t o) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {w c : Nat} (H : HAt x k A (six y t b) P g st) (B : AtK x y t o b Q w g st.data) (hw : w + c ≤ 192) (hc : 0 < c)
    (hrs : A.rs[33]? = some (185, 24 * c)) (v185 : g 185 = b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + w))) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (s1 : (S.mem.all fun w ↦ Nat.beq w.r 33 && Nat.beq w.n 8 && Nat.beq (w.off % 24) 0) = true) (s2 : ∀ e < c, wok S 33 (24 * e) = true ∧ (wat S 33 (24 * e)).eval (A.envAt k g st.data) = (xorS e (w + e)).eval (A.envAt k g st.data))
    {g' : Nat → BitVec 64} (hg : ∀ j, 18 ≤ j → j < 93 → g' j = g j) (hs : Same x (six y t b) st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(33, 0, 24 * c)])) (hF : writesWithin S ((0, 0, 11984) :: [(33, 0, 24 * c)]) = true)
    (hro : 33 ∉ A.ro ∧ 24 * c ≤ sizeAt A.toCut 33) : AtK x y t o b Q (w + c) g' st'.data := by
  have n := T.nums
  have n5 := n.nT; have n4 := n.rg
  have hbl : Bl (six y t b) (b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + w))) (24 * c) := Bl.part mem_r (by show _ ≤ 24 * y.nT; omega) (by omega)
  have nw := (Bl.byte H.hp hbl).1
  have hb := env_reg (k := k) (d := st.data) (A := A) (r := 33) (p := (185, 24 * c)) hrs v185
  have hb' := (rs_base (k := k) (d := st.data) hrs).trans v185
  have f0 : (A.envAt k g st.data).base 0 = x.fb := (rs_base H.regs.fr).trans H.fbase
  have hal : wal S 33 = true := by
    simp only [wal, List.all_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true'] at s1 ⊢
    exact fun w hw ↦ .inr ⟨(s1 w hw).1.2, by have := (s1 w hw).2; omega⟩
  have rest : ∀ o, 8 ≤ o % 24 → findWrite 33 o S.mem = none := fun o ho ↦ by
    have : ∀ ws : List Write, (ws.all fun w ↦ Nat.beq w.r 33 && Nat.beq w.n 8 && Nat.beq (w.off % 24) 0) = true → findWrite 33 o ws = none := fun ws ↦ by
      induction ws with
      | nil => intro _; rfl
      | cons a ws ih =>
        intro h
        simp only [List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
        unfold findWrite
        rw [ite_eq_right (by omega)]
        exact ih (by simpa only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] using h.2)
    exact this _ s1
  have hF : writesWithin S [(33, 0, 24 * c)] = true := by
    simp only [writesWithin, List.all_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at s1 hF ⊢
    intro w hw
    have := (s1 w hw).1.1
    exact (hF w hw).resolve_left fun h ↦ by omega
  refine ⟨B.f.wr H.hp hg hs (s := y.T.ranges.length + w) (c := c) (by omega) hc (fun q hq ↦ lim_one hrs v185 nw hq) (by rw [rowR_size, rowR_size]) (fun j hj ↦ ?_) fun e he l hl ↦ ?_, fun w' hw' ↦ ?_⟩
  · rw [rowR_get n.first, rowR_get n.first]; congr 1
    by_cases h : y.T.ranges.length ≤ j ∧ j < y.T.ranges.length + w ∧ j < y.nT
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · have old := B.f.row (y.T.ranges.length + w + e) (by omega) l hl
    have e1 : (rowR y Q (w + c)).getD (y.T.ranges.length + w + e) 0 = (rowR y Q w).getD (y.T.ranges.length + w + e) 0 + ofK (ksW Q (w + e)) := by
      rw [rowR_get n.first, rowR_get n.first, ite_eq_left (by omega), ite_eq_right (by omega), add_zero, show y.T.ranges.length + w + e - y.T.ranges.length = w + e by omega]
    show W8 _ _ (limb ((rowR y Q (w + c)).getD (y.T.ranges.length + w + e) 0) l)
    rw [e1, limb_add, limb_ofK _ hl]
    have old' : W8 st.data.dmem (b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + w)) + BitVec.ofNat 64 (24 * e + 8 * l)) (limb ((rowR y Q w).getD (y.T.ranges.length + w + e) 0) l) := by
      rw [shift_add, show 24 * (y.T.ranges.length + w) + (24 * e + 8 * l) = 24 * (y.T.ranges.length + w + e) + 8 * l by omega]; exact old
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left rfl]
      have hw1 := wrote8 hm hb (o := 24 * e) (by omega) (by omega) hal (s2 e he).1
      rw [(s2 e he).2] at hw1
      have l1 : (Sym.load 33 (24 * e) 8).eval (A.envAt k g st.data) = _ := load8 hb' old'
      have l2 : (Sym.load 0 (cpO (w + e)) 8).eval (A.envAt k g st.data) = _ := load8 f0 (B.cp (w + e) (by omega))
      have : (xorS e (w + e)).eval (A.envAt k g st.data) = limb ((rowR y Q w).getD (y.T.ranges.length + w + e) 0) 0 ^^^ (ksW Q (w + e)).lane.toBitVec := by
        show BinOp.apply .xor .W64 _ _ = _
        rw [xor64, l1, l2]
      rw [this] at hw1; exact hw1
    · rw [ite_eq_right h0, show ∀ v : BitVec 64, v ^^^ 0 = v from fun _ ↦ BitVec.xor_zero]
      refine old'.same fun u hu ↦ ?_
      rw [shift_add, hm.mem 33 _ _ hb (24 * e + 8 * l + u) (by omega), memByte, rest _ (by omega)]; rfl
  · refine (B.cp w' hw').same fun u hu ↦ ?_
    rw [shift_add]
    refine H.frameB T.ok hm hF (by rw [T.F]; unfold cpO; omega) fun q hq ↦ ?_
    obtain rfl := List.mem_singleton.mp hq
    rw [ite_eq_right (show ¬ (33 : Nat) = 0 by decide)]; exact hro

/-! ## The turns -/

/-- The regions of the cuts of the turns. -/
theorem gd1 (T : Tk x k kf ka kd y t o) {W : List Write} {B : Cut2} {c w : Nat} (hs : Walk.Shape { L0 with words := W } [] [] [(185, 24 * c)] B) (ha : B.aliases = [(.var 185, 33, 0)] ++ jobA) (hc : 0 < c) (hw : w + c ≤ 192)
    {F : (Nat → BitVec 64) → MachineData → Prop} (h : ∀ g d, F g d → AtK x y t o b Q w g d ∧ g 185 = b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + w))) : Good x k B (six y t b) F :=
  T.good (rd := []) (ow := [(185, 24 * c)]) (al := [(.var 185, 33, 0)]) hs ha fun g d _ H ↦ ⟨(h g d H).1.f.gh, by simp, fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      show Bl _ (g 185) (24 * c)
      have n5 := T.nums.nT; have n4 := T.nums.rg
      rw [(h g d H).2]; exact Bl.part mem_r (by show _ ≤ 24 * y.nT; omega) (by omega), List.pairwise_singleton _ _, fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨(185, 24 * c), rfl, by decide, (BitVec.add_zero _).symm⟩⟩

theorem gdV (T : Tk x k kf ka kd y t o) : Good x k (c4649 n) (six y t b) (AtVe x y t o b Q n) := fun g d H hp ↦
  gd1 T (c := 4) (w := 4 * n) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by decide) (by have := H.hn; omega) (F := AtVe x y t o b Q n) (fun _ _ H ↦ ⟨H.k, H.v185⟩) g d H hp

theorem gdO (T : Tk x k kf ka kd y t o) : Good x k (c4665 m) (six y t b) (AtOn x y t o b Q m) := fun g d H hp ↦
  gd1 T (c := 1) (w := m) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by decide) (by have := H.hm; omega) (F := AtOn x y t o b Q m) (fun _ _ H ↦ ⟨H.k, H.v185⟩) g d H hp

omit [Host] in
theorem p96 {a : BitVec 64} {v w : Nat} (e : a = b.r + BitVec.ofNat 64 (24 * v)) (hw : w = v + 4) : BinOp.apply .add .W64 (BitVec.ofNat 64 96) a = b.r + BitVec.ofNat 64 (24 * w) := by
  rw [add64, e, BitVec.add_comm, shift_add, hw, Nat.mul_add]
omit [Host] in
theorem p24 {a : BitVec 64} {v w : Nat} (e : a = b.r + BitVec.ofNat 64 (24 * v)) (hw : w = v + 1) : BinOp.apply .add .W64 (BitVec.ofNat 64 24) a = b.r + BitVec.ofNat 64 (24 * w) := by
  rw [add64, e, BitVec.add_comm, shift_add, hw, Nat.mul_add]

omit [Host] in
theorem lanes_ge {S : SState} : ∀ p ∈ lanes0 S, 188 ≤ p.1 := fun p hp ↦ by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
  exact Nat.le_add_right _ _

/-- **The vector turns.** -/
theorem vecs_run (T : Tk x k kf ka kd y t o) : ∀ r n g st, r + n = 47 → HAt x k (c4649 n) (six y t b) (AtVe x y t o b Q n) g st →
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (c4665 188) (six y t b) (AtOn x y t o b Q 188) g' st') st
  | 0, _, _, _, hr, H => absurd H.p.hn (by omega)
  | r + 1, n, g, st, hr, H => by
    have B := H.p
    have hc := vecs n B.hn
    unfold vecC at hc
    split at hc
    case h_2 => cases hc
    rename_i c0 S0 i0 hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_eq_true (l := List.range 4), List.mem_range] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩ := hc
    refine H.walk T.ok T.pc hrun ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
    have add : ∀ (g' : Nat → BitVec 64), (∀ j, 18 ≤ j → j < 93 → g' j = g j) → Same x (six y t b) st.data.dmem st'.data.dmem (InLim ((c4649 n).envAt k g st.data) [(33, 0, 96)]) →
        writesWithin S0 ((0, 0, 11984) :: [(33, 0, 24 * 4)]) = true → AtK x y t o b Q (4 * n + 4) g' st'.data := fun g' hg hs hF ↦
      AtK.add (c := 4) T H B.k (by have := B.hn; omega) (by decide) rfl B.v185 hl.1 h4 (fun e he ↦ ⟨(h5 e he).1, by rw [← unjD_eval]; exact acEq_eval _ _ _ (h5 e he).2⟩) hg hs hF ⟨(show 33 ∉ (c4649 0).ro by decide), (show 24 * 4 ≤ sizeAt (c4649 0).toCut 33 by decide)⟩
    by_cases hn : n < 46
    · have e1 : nxV n = c4649 (n + 1) := ite_eq_left hn
      have e2 : fV n S0 = (185, .bin .add .W64 (.lit 96) (.var 185)) :: lanes0 S0 := ite_eq_left hn
      rw [e1, e2] at h3
      refine vecs_run T r (n + 1) _ st' (by omega) (H.to T.ok (gdV T) T.F (by rw [e1] at hl; exact hl) h3 fun _ hs ↦ ⟨add _ (fun j _ h ↦ gOf_out fun p hp ↦ ?_) hs (edgeC_spec h3).2.2.2.1, by omega, p96 B.v185 (by omega), B.v187⟩)
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only; omega
      · have := lanes_ge p hp; omega
    · have hn' : n = 46 := by have := B.hn; omega
      subst hn'
      have e1 : nxV 46 = c4665 188 := ite_eq_right (by decide)
      have e2 : fV 46 S0 = [(185, .var 187)] := ite_eq_right (by decide)
      rw [e1, e2] at h3
      rw [e1] at hl
      refine .done _ ⟨_, H.to T.ok (gdO T) T.F hl h3 fun _ hs ↦ ⟨add _ (fun j _ h ↦ gOf_out fun p hp ↦ ?_) hs (edgeC_spec h3).2.2.2.1, by decide, B.v187⟩⟩
      obtain rfl := List.mem_singleton.mp hp
      simp only; omega

omit [Host] in
theorem lst_iff [Kraken.Labels] {E : Env} {v : Bool} {r : BitVec 64} (h : lstT.eval E = v) (h1 : E.vars 185 = r + BitVec.ofNat 64 (24 * (y.T.ranges.length + m))) (h2 : E.vars 75 = r) (h3 : (E.vars 53).toNat = y.T.ranges.length + 192)
    (h4 : y.T.ranges.length < 2 ^ 58) (hm : m < 192) : v = true ↔ m ≠ 191 := by
  have e2 : endP.2.eval E = r + BitVec.ofNat 64 (24 * (y.T.ranges.length + 192)) := by
    show BinOp.apply .add .W64 (E.vars 75) (Sym.eval E (.bin .mul .W64 (.bin .add .W64 (.var 53) (.bin .mul .W64 (.var 53) (.lit 2))) (.lit 8))) = _
    rw [add64, h2]
    exact congrArg (r + ·) ((nv_eval _ (by num_simp)).trans (congrArg (BitVec.ofNat 64) (by num_simp; omega)))
  have e1 : Sym.eval E (.bin .add .W64 (.lit 24) (.var 185)) = r + BitVec.ofNat 64 (24 * (y.T.ranges.length + m + 1)) := p24 (b := ⟨0, 0, 0, 0, 0, r⟩) h1 rfl
  have : lstT.eval E = !decide (m = 191) := by
    show (!(SBool.cmp .eq .W64 _ endP.2).eval E) = _
    rw [ev_eq, e1, e2]; congr 1
    rw [decide_eq_decide, BitVec.add_right_inj]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)] at this; omega
    · rintro rfl; rfl
  rw [← h, this]; simp

/-- **The last words**, one a turn. -/
theorem ones_run (T : Tk x k kf ka kd y t o) : ∀ r m g st, r + m = 192 → 188 ≤ m → HAt x k (c4665 m) (six y t b) (AtOn x y t o b Q m) g st →
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4675 (six y t b) (AtF y t o b Q (rowR y Q 192)) g' st') st
  | 0, _, _, _, hr, _, H => absurd H.p.hm (by omega)
  | r + 1, m, g, st, hr, h188, H => by
    have B := H.p
    have n := T.nums
    have hc := ones m h188 B.hm
    unfold oneC at hc
    split at hc
    case h_2 => cases hc
    rename_i c0 S0 i0 c1 S1 i1 hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_cons, List.all_nil, beq_iff_eq, Bool.and_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h5⟩, h6⟩, ⟨⟨a1, a2⟩, a3⟩, ⟨b1, b2⟩, b3⟩ := hc
    have add : ∀ (S : SState) (st' : MachineState) (g' : Nat → BitVec 64), Match ((c4665 m).envAt k g st.data) S st'.data → (S.mem.all fun w ↦ Nat.beq w.r 33 && Nat.beq w.n 8 && Nat.beq (w.off % 24) 0) = true → wok S 33 0 = true →
        wat S 33 0 = xorS 0 m → (∀ j, 18 ≤ j → j < 93 → g' j = g j) → Same x (six y t b) st.data.dmem st'.data.dmem (InLim ((c4665 m).envAt k g st.data) [(33, 0, 24)]) →
        writesWithin S ((0, 0, 11984) :: [(33, 0, 24 * 1)]) = true → AtK x y t o b Q (m + 1) g' st'.data := fun S st' g' hm h1 h2 h3 hg hs hF ↦
      AtK.add (c := 1) T H B.k (by have := B.hm; omega) (by decide) rfl B.v185 hm h1 (fun e he ↦ by
        obtain rfl : e = 0 := Nat.lt_one_iff.mp he
        exact ⟨h2, by rw [Nat.add_zero]; exact congrArg (Sym.eval _) h3⟩) hg hs hF ⟨(show 33 ∉ (c4665 0).ro by decide), (show 24 * 1 ≤ sizeAt (c4665 0).toCut 33 by decide)⟩
    have v75 : g 75 = b.r := B.k.f.gh 75 (by decide) (by decide)
    have v53 := (B.k.f.gh.nv n).v53
    have lst := fun {v : Bool} (h : lstT.eval ((c4665 m).envAt k g st.data) = v) ↦ lst_iff (y := y) h B.v185 v75 (v53.trans n.nT) n.rg B.hm
    refine H.walk T.ok T.pc hrun ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have hm := (lst hl.2.1.1).1 rfl
      have hm2 := B.hm
      refine ones_run T r (m + 1) _ st' (by omega) (by omega) (H.to T.ok (gdO T) T.F hl h5 fun _ hs ↦ ⟨add _ _ _ hl.1 a1 a2 a3 (fun j _ h ↦ gOf_out fun p hp ↦ ?_) hs (edgeC_spec h5).2.2.2.1, by omega, p24 B.v185 (by omega)⟩)
      obtain rfl := List.mem_singleton.mp hp
      simp only; omega
    · have hm : m = 191 := Classical.not_not.mp (mt (lst hl.2.1.1).2 (by decide))
      refine .done _ ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.gh) T.F hl h6 fun _ hs ↦ ?_⟩
      have := (add _ _ (gOf [] ((c4665 m).envAt k g st.data)) hl.1 b1 b2 b3 (fun _ _ _ ↦ rfl) hs (edgeC_spec h6).2.2.2.1).f
      rwa [hm] at this

/-- **From the copy to the turns**: the code's count. -/
theorem to_vec (T : Tk x k kf ka kd y t o) (H : HAt x k c4612 (six y t b) (AtK x y t o b Q 0) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (c4649 0) (six y t b) (AtVe x y t o b Q 0) g' st') st := by
  have A := H.p
  have n := T.nums
  have V := A.f.gh.nv n
  have v59 := V.v59; have v53 := V.v53; have n5 := n.nT; have n6 := n.first; have n4 := n.rg
  have v75 : g 75 = b.r := A.f.gh 75 (by decide) (by decide)
  have hX : lenS.eval (c4612.envAt k g st.data) = BitVec.ofNat 64 4608 := ((nv_eval _ (by unfold lenS n53; num_simp; omega)).trans (congrArg (BitVec.ofNat 64) (by unfold lenS n53; num_simp; omega)))
  have hc : cntS.eval (c4612.envAt k g st.data) = true := by
    have e : (subB lenS 4608 cntS).eval (c4612.envAt k g st.data) = true := by
      rw [show subB lenS 4608 cntS = .not (.cmp .ult .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.lit 4608) (.lit 768614336404564651))) (.lit 32)) by decide +kernel]
      simp only [Sym.eval, SBool.eval]; decide +kernel
    rwa [subB_eval hX] at e
  refine H.walk T.ok T.pc E4612 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c; omega
  · obtain ⟨k1, k2⟩ := s4612
    have hb : ∀ v, gOf f4612 (c4612.envAt k g st.data) v = (sv f4612 v).eval (c4612.envAt k g st.data) := fun _ ↦ rfl
    have w185 : gOf f4612 (c4612.envAt k g st.data) 185 = b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + 4 * 0)) := by
      show (rv E4612.S1 .rax).eval _ = _
      rw [k1]
      show BinOp.apply .add .W64 (g 75) (Sym.eval _ (.bin .mul .W64 (.bin .add .W64 (.var 59) (.bin .mul .W64 (.var 59) (.lit 2))) (.lit 8))) = _
      rw [add64, v75]
      exact congrArg (b.r + ·) ((nv_eval _ (by num_simp)).trans (congrArg (BitVec.ofNat 64) (by num_simp; omega)))
    have w186 : gOf f4612 (c4612.envAt k g st.data) 186 = BitVec.ofNat 64 188 := by
      show (rv E4612.S1 .rcx).eval _ = _
      rw [← subS_eval hX]
      exact (cl4612 _).1
    have w187 : gOf f4612 (c4612.envAt k g st.data) 187 = b.r + BitVec.ofNat 64 (24 * (y.T.ranges.length + 188)) := by
      show (rv E4612.S1 .rdx).eval _ = _
      rw [k2]
      show BinOp.apply .add .W64 ((rv E4612.S1 .rax).eval _) ((argB (rv E4612.S1 .rdx)).eval _) = _
      rw [show (rv E4612.S1 .rax).eval _ = _ from w185, add64, ← subS_eval hX, (cl4612 _).2, shift_add]
      exact congrArg (fun z ↦ b.r + BitVec.ofNat 64 z) (by omega)
    have H1 := H.to (P' := AtVe x y t o b Q 0) T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.k.f.gh) T.F hl g4612 fun _ hs ↦
      ⟨⟨A.f.calm (fun v _ h ↦ gOf_out fun p hp ↦ by
          rcases List.mem_append.mp hp with hp | hp
          · simp only [r1, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> simp only <;> omega
          · have := lanes_ge p hp; omega) hs, fun w hw ↦ (A.cp w hw).same fun u hu ↦ by
          rw [shift_add]
          refine H.frameB T.ok hl.1 (show writesWithin E4612.S1 [(0, 5312, 5328)] = true by decide +kernel) (by rw [T.F]; unfold cpO; omega) fun q hq ↦ ?_
          obtain rfl := List.mem_singleton.mp hq
          rw [ite_eq_left rfl]; left; show cpO w + u < 5312; unfold cpO; omega⟩, by decide, w185, w187⟩
    have gd := gdV (b := b) (Q := Q) (n := 0) T _ _ H1.p H1.hp
    refine .done _ ⟨_, H1.recut T.ok [2] [] g4649 gd.1 gd.2 (fun p hp hi ↦ ?_) (fun _ _ h ↦ absurd h List.not_mem_nil) H1.p⟩
    have hp' : p = (.rcx, .lit 188) := rc4649 p hp (List.mem_singleton.mp hi)
    rw [hp']
    exact (H1.reg (r := .rcx) (v := .var 186) rfl).trans w186
  · exact absurd (hc.symm.trans hl.2.1.1) (by decide)

/-- **The ring's terms in the row.** -/
theorem ring_all (T : Tk x k kf ka kd y t o) (H : HAt x k c4528 (six y t b) (AtF y t o b Q (rowP y Q y.P)) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4675 (six y t b) (AtF y t o b Q (rowR y Q 192)) g' st') st :=
  (ring_start T H).bindR fun _ ⟨_, H1⟩ ↦ (elems T 64 0 _ _ rfl H1).bindR fun _ ⟨_, H2⟩ ↦ (ring_copy T H2).bindR fun _ ⟨_, H3⟩ ↦ (to_vec T H3).bindR fun _ ⟨_, H4⟩ ↦
    (vecs_run T 47 0 _ _ rfl H4).bindR fun _ ⟨_, H5⟩ ↦ ones_run T 4 188 _ _ rfl (by decide) H5

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
