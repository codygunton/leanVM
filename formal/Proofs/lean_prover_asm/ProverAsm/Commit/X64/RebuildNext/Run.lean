module

public import ProverAsm.Commit.X64.RebuildNext.Entry
public import ProverAsm.Commit.X64.RunLayers.Kit

/-!
# `Rebuild::new`'s iterator: the run's length

The code compares each element's coset with the one before it. `c12_step` starts the loop, `c32_step` is one pass, and
`run_known` is the whole search: `c42`, its ghost `32` the length of the slice's first run (`IsRun`).
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (bytes_of_usizeAt)
open ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Commit.X64.RunLayers (add64 mul64 shr64 eq64 load_eq wordOf_byteOf ofNat_word)
open ProverX64V3Clmul.Ntt.OpeningsRebuildNext

set_option Elab.async false

@[expose] public section

sym_walk w12 := run code (jumpTable code) cuts c12.i c12.S
sym_walk w32 := run code (jumpTable code) cuts c32.i c32.S

/-! ## Values -/

/-- An indexed operand's address. -/
theorem elt_eval [Kraken.Labels] {env : Env} {x i n : Nat} {b : BitVec 64} (hb : env.vars x = b)
    (hi : env.vars i = BitVec.ofNat 64 n) : (elt x i).eval env = b + BitVec.ofNat 64 (8 * n) := by
  show BinOp.apply .add .W64 (env.vars x) (BinOp.apply .mul .W64 (env.vars i) (BitVec.ofNat 64 8)) = _
  rw [hb, hi, add64, mul64, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- A coset: a shift by `g`. -/
theorem coset_eval {x g : Nat} (hx : x < 2 ^ 64) (hg : g < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 g) = BitVec.ofNat 64 (x / 2 ^ g) := by
  rw [shr64 _ _ hg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

/-- `g mod 64` at 32 bits. -/
theorem and63_eval : ∀ g < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 g) (BitVec.ofNat 64 63) = BitVec.ofNat 64 g := by
  decide +kernel

/-- Two words below `2 ^ 64` compared. -/
theorem eqb_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) {b : Bool}
    (h : CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = b) : b = true ↔ x = y := by
  rw [← h, eq64, beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

theorem add_ofNat (x y : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) =
    BitVec.ofNat 64 (x + y) := by
  rw [add64, BitVec.ofNat_add]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : NextArgs} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

omit [Host] in
theorem el_lt [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) {i : Nat} (hi : i < a.subs.length) : a.el i < 2 ^ 64 := by
  have := (hpre.2.2.2.2.2.2.2.2.2.2.2.1.2 i hi).1
  rwa [show a.subs[i] = a.el i by simp [NextArgs.el, hi]] at this

omit [Host] in
theorem g_lt [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) : a.g < 64 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **An element a walk loads.** -/
theorem load_el (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c P g st rel) (hx : ∀ p ∈ fixA a, g p.1 = p.2)
    (hc : Std c = true) (hd : LimN c c.dirty = true) {r i n : Nat} {b : BitVec 64}
    (hr : (c.regions g)[r]? = some (b, 8 * n)) (hb : SrcBlk a i n b) {t : Nat} (ht : t < n) :
    (c.envAt k g st.data).load r (8 * t) 8 = BitVec.ofNat 64 (a.el (i + t)) := by
  obtain ⟨-, hle, rfl⟩ := hb
  have hu := src_kept hpre hS hA hx hc hd (i := i + t) (by omega)
  rw [load_eq, Env.base_eq (show (c.envAt k g st.data).regions[r]? = _ from hr), addr_add,
    show 8 * i + 8 * t = 8 * (i + t) by ring]
  rw [show (c.envAt k g st.data).mem0 = st.data.dmem from rfl, wordOf_byteOf (bytes_of_usizeAt hu), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-! ## The loop -/

/-- The ghosts from `c42` on: the first element and the run's length. -/
def fixR [Kraken.Labels] (a : NextArgs) (r : Nat) : List (Nat × BitVec 64) :=
  fixA a ++ [(29, BitVec.ofNat 64 (a.el 0)), (32, BitVec.ofNat 64 r)]

/-- At `c32`, element `i` compared with the one before it. -/
def P32 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : NextArgs) (i : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Allocd rt σ0 m0 [] [] (fixA a) g d ∧ 0 < i ∧ i < a.subs.length ∧ g 29 = BitVec.ofNat 64 (a.el 0) ∧
    g 30 = BitVec.ofNat 64 a.g ∧ g 31 = BitVec.ofNat 64 (a.el (i - 1)) ∧ g 32 = BitVec.ofNat 64 i ∧
    g 33 = a.p + BitVec.ofNat 64 (8 * i) ∧ ∀ t < i, a.el t / 2 ^ a.g = a.el 0 / 2 ^ a.g

/-- `c42`, for some run. -/
def At42 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (a : NextArgs) (m0 : MachineData) (st : MachineState) :
    Prop :=
  ∃ r g, IsRun a.g a.subs r ∧ At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c42 (Allocd rt σ0 m0 [] [] (fixR a r)) g st
    (rtRel σ0.own)

omit [Host] in
theorem fixR_of [Kraken.Labels] {r : Nat} (hx : ∀ p ∈ fixA a, g p.1 = p.2) (h1 : g 29 = BitVec.ofNat 64 (a.el 0))
    (h2 : g 32 = BitVec.ofNat 64 r) : ∀ p ∈ fixR a r, g p.1 = p.2 := by
  intro p hp
  simp only [fixR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | rfl | rfl
  · exact hx p hp
  · exact h1
  · exact h2

/-- The first element and element `i` as the regions of `c32`. -/
theorem fresh32 (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) (hb : Base a m0 g) (hx : ∀ p ∈ fixA a, g p.1 = p.2)
    {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {i : Nat} (hi : i < a.subs.length)
    (h33 : g 33 = a.p + BitVec.ofNat 64 (8 * i)) :
    Fresh2 m0 d (Out 80 [] σ0 S m0) c32 g 8 ∧
      ∀ q ∈ c32.aliases, g 32 = BitVec.ofNat 64 i → q.1.eval (c32.envAt k g d) =
        (c32.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h21 : g 21 = a.p := (ghost hx).2.2.2.2.2.1
  have hr8 : (c32.regions g)[8]? = some (g 21, 8) := rfl
  have hr9 : (c32.regions g)[9]? = some (g 33, 8) := rfl
  refine ⟨fresh_tail hpre hS hb hx (by decide) (by decide) hk fun r b n hr h => ?_, fun q hq h32 => ?_⟩
  · have hlt : r < 10 := regions_lt (B := c32.toCut) h
    rcases show r = 8 ∨ r = 9 by omega with rfl | rfl
    · rw [hr8] at h
      cases h
      exact .inl ⟨by decide, by decide, 0, 1, ⟨by decide, by omega, by rw [h21]; exact (BitVec.add_zero _).symm⟩, rfl⟩
    · rw [hr9] at h
      cases h
      exact .inl ⟨by decide, by decide, i, 1, ⟨by decide, by omega, h33⟩, rfl⟩
  · simp only [c32, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g 21 = (c32.envAt k g d).base 8 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (c32.envAt k g d).regions[8]? = _ from hr8)]
      exact (BitVec.add_zero _).symm
    · show (elt 21 32).eval (c32.envAt k g d) = (c32.envAt k g d).base 9 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (c32.envAt k g d).regions[9]? = _ from hr9), h33,
        elt_eval (env := c32.envAt k g d) h21 h32]
      exact (BitVec.add_zero _).symm

/-- `c12`'s regions from `8` on: the first element. -/
theorem tail12 (hx : ∀ p ∈ fixA a, g p.1 = p.2) (h0 : 0 < a.subs.length) :
    ∀ r b n, 8 ≤ r → (c12.regions g)[r]? = some (b, n) → ∃ i m, SrcBlk a i m b ∧ n = 8 * m := fun r b n hr h => by
  obtain rfl : r = 8 := by have := regions_lt (B := c12.toCut) h; change r < 9 at this; omega
  rw [show (c12.regions g)[8]? = some (g 21, 8) from rfl, (ghost hx).2.2.2.2.2.1] at h
  cases h
  exact ⟨0, 1, ⟨by decide, by omega, (BitVec.add_zero _).symm⟩, rfl⟩

theorem tail32 (hx : ∀ p ∈ fixA a, g p.1 = p.2) {i : Nat} (hi : i < a.subs.length)
    (h33 : g 33 = a.p + BitVec.ofNat 64 (8 * i)) :
    ∀ r b n, 8 ≤ r → (c32.regions g)[r]? = some (b, n) → ∃ i m, SrcBlk a i m b ∧ n = 8 * m := fun r b n hr h => by
  have hlt : r < 10 := regions_lt (B := c32.toCut) h
  rcases show r = 8 ∨ r = 9 by omega with rfl | rfl
  · rw [show (c32.regions g)[8]? = some (g 21, 8) from rfl, (ghost hx).2.2.2.2.2.1] at h
    cases h
    exact ⟨0, 1, ⟨by decide, by omega, (BitVec.add_zero _).symm⟩, rfl⟩
  · rw [show (c32.regions g)[9]? = some (g 33, 8) from rfl] at h
    cases h
    exact ⟨i, 1, ⟨by decide, by omega, h33⟩, rfl⟩

omit [Host] in
/-- The code's test that a split is past the end fails. -/
theorem le_not_above [Kraken.Labels] {env : Env} {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hxy : x ≤ y) (hy : y < 2 ^ 64)
    (h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = true) : False := by
  change (!CmpOp.apply .ult .W64 (a.eval env) (b.eval env) && !CmpOp.apply .eq .W64 (a.eval env) (b.eval env)) = true at h
  rw [ha, hb, ProverAsm.Commit.X64.RunLayers.ult64, eq64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy,
    Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  exact h.2 (congrArg _ (by omega))

/-- **From `c12`**: the loop, or a run of the one element. -/
theorem c12_step (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c12 (P12 rt σ0 m0 a) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.AllocAbort st ∨ At42 k rt S σ0 a m0 st ∨
      ∃ g, At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c32 (P32 rt σ0 m0 a 1) g st (rtRel σ0.own)) st := by
  obtain ⟨hal, h0⟩ := hA.p
  have hx := hal.2.2.1
  have hg := ghost hx
  have hlen := len_lt hpre
  have hload : (c12.envAt k g st.data).load 8 0 8 = BitVec.ofNat 64 (a.el 0) :=
    load_el hpre hS hA hx (by decide) (by decide) (r := 8) (i := 0) (n := 1) (b := a.p)
      (by show some (g 21, 8) = _; rw [hg.2.2.2.2.2.1]) ⟨by decide, by omega, (BitVec.add_zero _).symm⟩
      (t := 0) (by decide)
  have h1 : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 22) (.lit 1)).eval (c12.envAt k g st.data) = b →
      (b = true ↔ a.subs.length = 1) := fun b hb => by
    change CmpOp.apply .eq .W64 (g 22) (BitVec.ofNat 64 1) = b at hb
    rw [hg.2.2.2.2.2.2.1] at hb
    exact eqb_iff hlen (by decide) hb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w12 ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hn1 : a.subs.length ≠ 1 := fun h => by
      have := (h1 _ rfl).mpr h
      have hc1 := hc.1
      simp only [SBool.eval] at hc1 this
      rw [this] at hc1
      exact absurd hc1 (by decide)
    let σ : List (Nat × Sym) := [(29, .load 8 0 8), (30, .bin .and .W32 (.var 27) (.lit 63)), (31, .load 8 0 8),
      (32, .lit 1), (33, .ptr 8 8)]
    let g' := gOf σ (c12.envAt k g st.data)
    have hx' : ∀ p ∈ fixA a, g' p.1 = p.2 := fixA_kept hx (by decide)
    have h33 : g' 33 = a.p + BitVec.ofNat 64 (8 * 1) := by
      show (c12.envAt k g st.data).base 8 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq (show (c12.envAt k g st.data).regions[8]? = some (g 21, 8) from rfl), hg.2.2.2.2.2.1]
      rfl
    have hP := alloc_leaf (fix' := fixA a) hpre hS hA hal hx (by decide) (tail12 hx h0) hm (lim := [])
      (by decide +kernel) (by decide +kernel) hx'
    obtain ⟨hfr, hals⟩ := fresh32 (k := k) (g := g') hpre hS (show Base a m0 g from base_of hpre hA.fixed) hx'
      (hA.kept.trans (hm.kept_ro hA.wf))
      (i := 1) (by omega) h33
    refine .done _ (.inr (.inr ⟨g', hA.next (B := c32) hm hpc (σ := σ) (p := 8) (lim := []) (by decide +kernel) hfr
      (fun q hq => hals q hq rfl) (fun q hq => by cases hq)
      (fun x h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hP, by decide, by omega, hload, ?_, hload, rfl, h33, fun t ht => by rw [show t = 0 by omega]⟩⟩))
    show BinOp.apply .and .W32 (g 27) (BitVec.ofNat 64 63) = _
    rw [hg.2.2.2.2.2.2.2.2.1]
    exact and63_eval _ (g_lt hpre)
  · exact (le_not_above (env := c12.envAt k g st.data) (a := .lit 1) (b := .var 22) (x := 1) rfl hg.2.2.2.2.2.2.1 (by omega) hlen hc.1).elim
  · have hn1 : a.subs.length = 1 := by
      have hc1 := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (h1 true hc1).mp rfl
    let σ : List (Nat × Sym) := [(29, .load 8 0 8), (32, .lit 1)]
    let g' := gOf σ (c12.envAt k g st.data)
    have hx' : ∀ p ∈ fixR a 1, g' p.1 = p.2 := fixR_of (fixA_kept hx (by decide)) hload rfl
    refine .done _ (.inr (.inl ⟨1, g', ⟨by decide, by omega, fun i hi => by rw [show i = 0 by omega],
      fun h => absurd h (by omega)⟩, hA.next (B := c42) hm hpc (σ := σ) (p := 8) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun x h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      (alloc_leaf hpre hS hA hal hx (by decide) (tail12 hx h0) hm (lim := []) (by decide +kernel) (by decide +kernel)
        hx')⟩))

/-- **From `c32`**: the next element, or the run's end. -/
theorem c32_step (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {i : Nat}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c32 (P32 rt σ0 m0 a i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.AllocAbort st ∨ At42 k rt S σ0 a m0 st ∨
      ∃ g, At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c32 (P32 rt σ0 m0 a (i + 1)) g st (rtRel σ0.own)) st := by
  obtain ⟨hal, h0, hi, h29, h30, h31, h32, h33, hrun⟩ := hA.p
  have hx := hal.2.2.1
  have hg := ghost hx
  have hlen := len_lt hpre
  have hT := tail32 hx hi h33
  have hload8 : (c32.envAt k g st.data).load 8 0 8 = BitVec.ofNat 64 (a.el 0) :=
    load_el hpre hS hA hx (by decide) (by decide) (r := 8) (i := 0) (n := 1) (b := a.p)
      (by show some (g 21, 8) = _; rw [hg.2.2.2.2.2.1]) ⟨by decide, by omega, (BitVec.add_zero _).symm⟩
      (t := 0) (by decide)
  have hload : (c32.envAt k g st.data).load 9 0 8 = BitVec.ofNat 64 (a.el i) :=
    load_el hpre hS hA hx (by decide) (by decide) (r := 9) (i := i) (n := 1) (b := g 33) rfl
      ⟨by decide, by omega, h33⟩ (t := 0) (by decide)
  have hsh : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 31) (.var 30))
      (.bin .shr .W64 (.load 9 0 8) (.var 30))).eval (c32.envAt k g st.data) = b →
        (b = true ↔ a.el i / 2 ^ a.g = a.el 0 / 2 ^ a.g) := fun b hb => by
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 31) (g 30))
      (BinOp.apply .shr .W64 ((c32.envAt k g st.data).load 9 0 8) (g 30)) = b at hb
    have e1 := el_lt hpre (i := i - 1) (by omega)
    have e2 := el_lt hpre hi
    rw [h31, h30, hload, coset_eval e1 (g_lt hpre), coset_eval e2 (g_lt hpre)] at hb
    rw [eqb_iff (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) e1) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) e2) hb,
      hrun (i - 1) (by omega)]
    exact eq_comm
  have hend : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 22) (.bin .add .W64 (.var 32) (.lit 1))).eval
      (c32.envAt k g st.data) = b → (b = true ↔ a.subs.length = i + 1) := fun b hb => by
    change CmpOp.apply .eq .W64 (g 22) (BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1)) = b at hb
    rw [hg.2.2.2.2.2.2.1, h32, add_ofNat] at hb
    exact eqb_iff hlen (by omega) hb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w32 ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (le_not_above (env := c32.envAt k g st.data) (a := .var 32) (b := .var 22) h32 hg.2.2.2.2.2.2.1 (by omega) hlen hc.1).elim
  · have hne : a.el i / 2 ^ a.g ≠ a.el 0 / 2 ^ a.g := fun h => by
      have := (hsh _ rfl).mpr h
      have hc1 := hc.2.1
      simp only [SBool.eval] at hc1 this
      rw [this] at hc1
      exact absurd hc1 (by decide)
    let σ : List (Nat × Sym) := [(29, .load 8 0 8)]
    let g' := gOf σ (c32.envAt k g st.data)
    have hx' : ∀ p ∈ fixR a i, g' p.1 = p.2 := fixR_of (fixA_kept hx (by decide)) hload8 h32
    exact .done _ (.inr (.inl ⟨i, g', ⟨h0, by omega, hrun, fun _ => hne⟩, hA.next (B := c42) hm hpc (σ := σ) (p := 8)
      (lim := []) (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun x h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      (alloc_leaf hpre hS hA hal hx (by decide) hT hm (lim := []) (by decide +kernel) (by decide +kernel) hx')⟩))
  · have hs : a.el i / 2 ^ a.g = a.el 0 / 2 ^ a.g := by
      have hc1 := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hsh true hc1).mp rfl
    have hn : a.subs.length ≠ i + 1 := fun h => by
      have := (hend _ rfl).mpr h
      have hc1 := hc.1
      simp only [SBool.eval] at hc1 this
      rw [this] at hc1
      exact absurd hc1 (by decide)
    let σ : List (Nat × Sym) := [(31, .load 9 0 8), (32, .bin .add .W64 (.var 32) (.lit 1)), (33, .ptr 9 8)]
    let g' := gOf σ (c32.envAt k g st.data)
    have hx' : ∀ p ∈ fixA a, g' p.1 = p.2 := fixA_kept hx (by decide)
    have h32' : g' 32 = BitVec.ofNat 64 (i + 1) := by
      show BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) = _
      rw [h32, add_ofNat]
    have h33' : g' 33 = a.p + BitVec.ofNat 64 (8 * (i + 1)) := by
      show (c32.envAt k g st.data).base 9 + BitVec.ofNat 64 8 = _
      rw [Env.base_eq (show (c32.envAt k g st.data).regions[9]? = some (g 33, 8) from rfl), h33, addr_add]
      rfl
    have hP := alloc_leaf (fix' := fixA a) hpre hS hA hal hx (by decide) hT hm (lim := [])
      (by decide +kernel) (by decide +kernel) hx'
    obtain ⟨hfr, hals⟩ := fresh32 (k := k) (g := g') hpre hS (show Base a m0 g from base_of hpre hA.fixed) hx'
      (hA.kept.trans (hm.kept_ro hA.wf))
      (i := i + 1) (by omega) h33'
    exact .done _ (.inr (.inr ⟨g', hA.next (B := c32) hm hpc (σ := σ) (p := 8) (lim := []) (by decide +kernel) hfr
      (fun q hq => hals q hq h32') (fun q hq => by cases hq)
      (fun x h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hP, by omega, by omega, h29, h30, hload, h32', h33', fun t ht => by
        rcases Nat.lt_or_ge t i with h | h
        · exact hrun t h
        · rw [show t = i by omega, hs]⟩⟩))
  · have hs : a.el i / 2 ^ a.g = a.el 0 / 2 ^ a.g := by
      have hc1 := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hsh true hc1).mp rfl
    have hn : a.subs.length = i + 1 := by
      have hc1 := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hend true hc1).mp rfl
    let σ : List (Nat × Sym) := [(32, .var 22)]
    let g' := gOf σ (c32.envAt k g st.data)
    have hx' : ∀ p ∈ fixR a (i + 1), g' p.1 = p.2 :=
      fixR_of (fixA_kept hx (by decide)) h29 (by show g 22 = _; rw [hg.2.2.2.2.2.2.1, hn])
    exact .done _ (.inr (.inl ⟨i + 1, g', ⟨by omega, by omega, fun t ht => by
        rcases Nat.lt_or_ge t i with h | h
        · exact hrun t h
        · rw [show t = i by omega]; exact hs, fun h => absurd h (by omega)⟩, hA.next (B := c42) hm hpc (σ := σ)
      (p := 8) (lim := []) (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun x h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      (alloc_leaf hpre hS hA hal hx (by decide) hT hm (lim := []) (by decide +kernel) (by decide +kernel) hx')⟩))

/-- **The run's length**, from `c12`. -/
theorem run_known (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c12 (P12 rt σ0 m0 a) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.AllocAbort st ∨ At42 k rt S σ0 a m0 st) st := by
  have key : ∀ n i g st, a.subs.length - i = n →
      At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c32 (P32 rt σ0 m0 a i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.AllocAbort st ∨ At42 k rt S σ0 a m0 st) st := by
    intro n
    induction n with
    | zero => intro i g st hn hA; have := hA.p.2.2.1; omega
    | succ n ih =>
      intro i g st hn hA
      refine Eventually.bind (c32_step hp hpre hS hA) fun st h => ?_
      rcases h with h | h | ⟨g, h⟩
      · exact .done _ (.inl h)
      · exact .done _ (.inr h)
      · exact ih (i + 1) g st (by omega) h
  refine Eventually.bind (c12_step hp hpre hS hA) fun st h => ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  · exact key _ 1 g st rfl h

end

end

end ProverAsm.Commit.X64.RebuildNext
