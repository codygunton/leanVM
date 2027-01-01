module

public import ProverX64V3Clmul.Shim.StartK.GroupsInv
public import ProverX64V3Clmul.Shim.StartK.GroupsCuts
public import ProverX64V3Clmul.Shim.StartK.Step
public import ProverX64V3Clmul.Shim.StartK.PhaseA
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.GroupsCuts

/-!
# `start`'s phase F: the run's count

From `head4` (`.LBB19_83`) to the run's count at `tw` (`.LBB19_84`), and its loop: record `j` at
the first's `pc` goes on to record `j + 1`; the first record at another `pc`, or the last one, ends
the count (`runLen`) and calls `vec_with::<RHint>` with it.

The panic at `.LBB19_88` (`subq %rbp, %rbx; jb`) is dead: the count is at most the records left
(`rbp ≤ rbx`, `run_no_borrow`), and the count past every record is the records left (`run_all`).

The records' words: `hint_word` reads the input's hint area (`InputWith`), `rec_word` a record's
`pc`, its bytes as at the entry (`SBase`); `rec_held` and `rec_fresh` give a record's 88 bytes as a
new read-only region of a cut.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

sym_walk wHead4 := run code jt cutsFG head4.i head4.S
sym_walk wTw := run code jt cutsFG tw.i tw.S

/-! ## The hint records' words -/

theorem flatten_length {L : List (List Nat)} (hL : ∀ r ∈ L, r.length = 11) :
    L.flatten.length = 11 * L.length := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.flatten_cons, List.length_append, hL r List.mem_cons_self,
      ih fun r' h' ↦ hL r' (List.mem_cons_of_mem _ h'), List.length_cons]
    omega

section
variable [Host] {c : SC}

theorem pH_lt (h : SHyp c) : c.pH < 2 ^ 64 := hdr_lt h (i := 2) (by decide)

/-- **Word `k` of the hint area**: its bytes the input's and data memory at the entry, the word the
flattened records' `k`th, not wrapping. -/
theorem hint_word (h : SHyp c) {k : Nat} (hk : k < 11 * c.A.hints.length) :
    (∀ t < 8, c.R (BitVec.ofNat 64 (c.pH + 8 * k) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pH + 8 * k) + BitVec.ofNat 64 t)).isSome) ∧
    wordOf c.m0.dmem (BitVec.ofNat 64 (c.pH + 8 * k)) 8 = c.A.hints.flatten.getD k 0 ∧
    c.pH + 8 * k + 8 ≤ 2 ^ 64 := by
  have hlen := flatten_length (hints_len h.input)
  have hw : WordArea c.R c.m0.dmem c.pH c.A.hints.length c.A.hints.flatten := h.input.2.2.2.1
  obtain ⟨-, -, hb, hall⟩ := hw.2 (by omega)
  have hk' : k < c.A.hints.flatten.length := by omega
  have hwk := hall k hk'
  have ha : at' (BitVec.ofNat 64 c.pH) (8 * k) = BitVec.ofNat 64 (c.pH + 8 * k) := by
    rw [at', BitVec.ofNat_add]
  rw [ha] at hwk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pH_lt h)] at hb
  refine ⟨fun t ht ↦ ?_, ?_, by omega⟩
  · have hbt := hwk.2.1 t (by simp [leBytes]; omega)
    have hR := hwk.2.2 t (by simp [leBytes]; omega)
    exact ⟨hR, by rw [hbt]; rfl⟩
  · rw [natAt_wordOf hwk, List.getD_eq_getElem _ _ hk']

/-- **Byte `t` of record `i`**: the input's, data memory at the entry. -/
theorem rec_byte (h : SHyp c) {i t : Nat} (hi : i < c.A.hints.length) (ht : t < 88) :
    c.R (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t)).isSome ∧
      c.pH + 88 * i + 88 ≤ 2 ^ 64 := by
  obtain ⟨hb, -, hnw⟩ := hint_word h (k := 11 * i + t / 8) (by omega)
  have hlast := (hint_word h (k := 11 * i + 10) (by omega)).2.2
  have he : BitVec.ofNat 64 (c.pH + 8 * (11 * i + t / 8)) + BitVec.ofNat 64 (t % 8) =
      BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [← he]
  exact ⟨(hb (t % 8) (by omega)).1, (hb (t % 8) (by omega)).2, by omega⟩

/-- **A record's byte is held**: the input's, no callee's. -/
theorem rec_held (h : SHyp c) {i t : Nat} (hi : i < c.A.hints.length) (ht : t < 88) :
    c.Held (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t) := by
  obtain ⟨hR, hm, -⟩ := rec_byte h hi ht
  obtain ⟨ho, hs, -⟩ := h.areas _ hR
  exact held_of h hm ho hs fun hsm ↦ (h.sm _ hsm).2.2.2.2.1 hR

/-- **A record's `pc`** in memory that keeps the input's bytes (`SBase`). -/
theorem rec_word (h : SHyp c) {todo : List HeapBlock} {d : MachineData} (hb : SBase c todo d)
    {i j : Nat} (hj : i + j < c.A.hints.length) :
    wordOf d.dmem (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 (88 * j)) 8 =
      pcOf ((c.A.hints.drop i).getD j []) := by
  have ha : BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 (88 * j) =
      BitVec.ofNat 64 (c.pH + 8 * (11 * (i + j) + 0)) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  obtain ⟨hby, hw, -⟩ := hint_word h (k := 11 * (i + j) + 0) (by omega)
  rw [ha, Shim.wordOf_congr fun t ht ↦ hb.2.2.1 _ (hby t ht).1 (hby t ht).2, hw,
    flatten_get (hints_len h.input) hj (by omega),
    show (c.A.hints.drop i).getD j [] = c.A.hints.getD (i + j) [] by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]]

/-- A record's address does not wrap. -/
theorem rec_toNat (h : SHyp c) {i : Nat} (hi : i < c.A.hints.length) :
    (BitVec.ofNat 64 (c.pH + 88 * i)).toNat = c.pH + 88 * i := by
  have := (rec_byte h hi (t := 0) (by omega)).2.2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

/-! ## Ghosts and conditions at a leaf -/

theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : σ.lookup j = none) : gOf σ env j = env.vars j := by
  show (sv σ j).eval env = _
  unfold sv
  rw [h]
  rfl

theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {x : Sym}
    (h : σ.lookup j = some x) : gOf σ env j = x.eval env := by
  show (sv σ j).eval env = _
  unfold sv
  rw [h]
  rfl

theorem cond_eq [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.not (SBool.cmp .eq .W64 a b)).eval env = false) : a.eval env = b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem cond_ne [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.not (SBool.cmp .eq .W64 a b)).eval env = true) : a.eval env ≠ b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem cond_ult [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .ult .W64 a b).eval env = true) : BitVec.ult (a.eval env) (b.eval env) = true := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem ofNat88 (j : Nat) : BitVec.ofNat 64 (88 * j) + 88#64 = BitVec.ofNat 64 (88 * (j + 1)) := by
  rw [show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl, ← BitVec.ofNat_add]
  congr 1

theorem ofNat_lt {x : Nat} (h : x < 2 ^ 64) {y : BitVec 64} (he : BitVec.ofNat 64 x = y) :
    y.toNat = x := by
  rw [← he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ## The cut `tw`'s regions -/

theorem tw_regions (g : Nat → BitVec 64) :
    tw.regions g =
      [(g 17, fsz + 8), (g 5, 296), (g 4, 192), (g 3, 32), (g 18, 8), (g 19, 32), (g 67, 88)] :=
  rfl

section
variable [Host] {c : SC}

/-- **A record as `tw`'s new read-only region `6`**: data memory, not wrapping, apart from the
frame, `res` and the output, no outer memory. -/
theorem rec_fresh (h : SHyp c) {g' : Nat → BitVec 64} (h17 : g' 17 = c.base) (h5 : g' 5 = c.res)
    (h3 : g' 3 = c.outp) {d : MachineData} (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) {i : Nat}
    (hi : i < c.A.hints.length) (h67 : g' 67 = BitVec.ofNat 64 (c.pH + 88 * i)) :
    Fresh2 c.m0 d c.Out tw g' 6 := by
  have hnw : NoWrap (BitVec.ofNat 64 (c.pH + 88 * i)) 88 := by
    unfold NoWrap
    rw [rec_toNat h hi]
    exact (rec_byte h hi (t := 0) (by omega)).2.2
  have hap : ∀ t < 88, ¬ scratchRet c.m0 (c.S + fsz) (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t) ∧
      ¬ InRange c.res 296 (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t) ∧
      ¬ InRange c.outp 32 (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t) :=
    fun t ht ↦ (h.areas _ (rec_byte h hi ht).1).2
  intro r hr b n hb
  rw [tw_regions] at hb
  have hr6 : r = 6 := by
    by_contra hne
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  subst hr6
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [h67]
  refine ⟨fun t ht ↦ hk.getRt (h.areas _ (rec_byte h hi ht).1).1 (rec_byte h hi ht).2.1, hnw, fun r2 b2 n2 hne hb2 hro ↦ ?_,
    fun _ t ht hout ↦ ?_, fun hborn ↦ absurd hborn (by decide)⟩
  · have hro2 : r2 ∉ tw.ro := hro.resolve_left (by decide)
    rw [tw_regions] at hb2
    have hr2 : r2 < 7 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb2
      cases hb2
    interval_cases r2 <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · rw [h17]
      exact apart_symm (apart_frame_of h hnw (by decide) fun t ht ↦ (hap t ht).1)
    · rw [h5]
      exact apart_symm (apart_of_bytes (nw_res h) hnw (by decide) (by decide)
        fun t ht ↦ (hap t ht).2.1)
    · exact absurd (by decide) hro2
    · rw [h3]
      exact apart_symm (apart_of_bytes (nw_outp h) hnw (by decide) (by decide)
        fun t ht ↦ (hap t ht).2.2)
    · exact absurd (by decide) hro2
    · exact absurd (by decide) hro2
    · exact absurd rfl hne
  · have hh := rec_held h hi ht
    rcases hout with ho | ho | ho
    · exact hh.2.1 ho
    · exact hh.2.2.1 ho
    · exact hh.2.2.2 ho

/-- The records left are fewer than `2 ^ 32`, at least one past the first's index. -/
theorem rest_facts (h : SHyp c) {i : Nat} {rest : List (List Nat)}
    (hrest : rest = c.A.hints.drop i) (hne : rest ≠ []) :
    i + rest.length = c.A.hints.length ∧ rest.length < 2 ^ 32 := by
  have h32 : c.A.hints.length < 2 ^ 32 := (area_ok h (j := 1) (by decide)).1
  subst hrest
  have : i < c.A.hints.length := by
    by_contra hc
    exact hne (List.drop_eq_nil_of_le (by omega))
  simp only [List.length_drop]
  omega

/-! ## `tw`'s two calls of `vec_with::<RHint>`: the leaves' checks

`wTw`'s states are checked here, in the walk's module: a `decide +kernel` on them from another
module does not reduce in the kernel. -/

/-- The count's end at another `pc`: RBX the records past the run, RBP its count. -/
def σVw1 : List (Nat × Sym) := [(60, .bin .sub .W64 (.var 60) (.var 66)), (68, .var 66)]

/-- The count past every record. -/
def σVw4 : List (Nat × Sym) := [(60, .bin .sub .W64 (.var 60) (.var 64)), (68, .var 64)]

/-- `vec_with`'s result's words at `16(%rsp)`. -/
def vwM : List (Nat × Nat × Nat) := [(0, 24, 69), (0, 32, 70), (0, 40, 71)]

/-- The checks of `tw`'s leaf `S` calling `vec_with::<RHint>` under `σs`, the count in ghost `n`. -/
def TwVwOk (S : SState) (σs : List (Nat × Sym)) (n : Nat) : Prop :=
  writesWithin S [(0, 0, 8)] = true ∧ S.reg .rsp = some (.ptr 0 (0 : Nat)) ∧
    S.reg .rdi = some (.ptr 0 (24 : Nat)) ∧ S.reg .rsi = some (.var n) ∧
    callOk2 σs [] vwM tw vw4 6 S [(0, 0, 8)] [(0, 24, 48)] [] = true

theorem twVw1_ok : TwVwOk wTw.S1 σVw1 66 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem twVw4_ok : TwVwOk wTw.S4 σVw4 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `head4` to `tw` -/

/-- `head4`'s substitution at `tw`: R13 the first record's `pc`, RCX `88 n`, RAX `run_all`'s
sum, RDX and RBP `0`, the record region `6` kept. -/
def σH4 : List (Nat × Sym) :=
  [(62, .load 6 0 8), (63, .bin .mul .W64 (.var 60) (.lit 88)),
    (64, .bin .add .W64 (.bin .and .W64 (.bin .add .W64 (.var 60) (.lit 2305843009213693951))
      (.lit 2305843009213693951)) (.lit 1)),
    (65, .lit 0), (66, .lit 0), (67, .var 61)]

/-- **`head4` to `tw`**: the count starts at the first record. -/
theorem head4_step (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64}
    (kTw : ∀ g' s, AtS c tw (PTw c) g' s → g' 61 = g 61 → Eventually (step1 Host.exe) Q s)
    {s : MachineState} (hA : AtS c head4 (PHead4 c) g s) : Eventually (step1 Host.exe) Q s := by
  obtain ⟨o, names, prog, m, lists, arms, rest, hlead, hF, hR, hne, h60⟩ := hA.p
  obtain ⟨⟨i, hrest, h61⟩, hcp, hgt⟩ := hR
  obtain ⟨hlen, h32⟩ := rest_facts h hrest hne
  have hpos : 0 < rest.length := List.length_pos_iff.mpr hne
  refine At2.walk hp hA wHead4 ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have henv : (head4.envAt c.k g s.data).vars = g := rfl
  have hbase6 : (head4.envAt c.k g s.data).base 6 = g 61 := Env.base_eq (n := 88) rfl
  have hlo := gOf_lo (σ := σH4) (by decide) henv
  refine kTw _ s1 (edge_step h rfl hA hF.base hm hpc (B := tw) (P' := PTw c) (σs := σH4) (p := 7)
    (lim := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fresh2_none (by decide))
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [tw, mk] at hq) fun hb1 hsame ↦ ?_)
    (by rw [gOf_none rfl, henv])
  · simp only [tw, mk, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (gOf σH4 (head4.envAt c.k g s.data) 61)
        (gOf σH4 (head4.envAt c.k g s.data) 65) =
      (tw.envAt c.k (gOf σH4 (head4.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 88) rfl, gOf_none (j := 61) rfl, gOf_some (j := 65) rfl,
      gOf_some (j := 67) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp [Sym.eval, BinOp.apply, henv]
  · have hdm : s1.data.dmem = s.data.dmem :=
      Std.ExtHashMap.ext_getElem? fun a ↦ by
        rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
        exact hsame a fun ⟨_, hq, _⟩ ↦ by cases hq
    have hw0 := rec_word h hF.base (i := i) (j := 0) (by omega)
    have hpc0 : pcOf (rest.getD 0 []) < 2 ^ 64 := by
      rw [hrest, ← hw0]; exact LibcWitness.wordOf_lt _ _
    have h60n : 1 ≤ (g 60).toNat ∧ (g 60).toNat < 2 ^ 32 := by
      have : 0 < rest.length := List.length_pos_iff.mpr hne
      omega
    refine ⟨o, names, prog, m, lists, arms, rest, hlead, ?_, ?_, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlo]
      exact hF.of_dmem hdm (by simpa using hb1)
    · rw [gOf_none rfl, henv]
      exact ⟨⟨i, hrest, h61⟩, hcp, hgt⟩
    · rw [gOf_none rfl, henv]; exact h60
    · rw [gOf_some rfl]
      simp only [Sym.eval]
      rw [load8, hbase6, h61, show (head4.envAt c.k g s.data).mem0 = s.data.dmem from rfl]
      simp only [Nat.mul_zero, BitVec.add_zero] at hw0 ⊢
      rw [hw0, hrest]
    · rw [gOf_some rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, h60, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 88 < 2 ^ 64 by decide), Nat.mul_comm,
        Nat.mod_eq_of_lt (lt64_88 (by omega))]
    · rw [gOf_some rfl, gOf_none rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv]
      exact run_all h60n.1 h60n.2
    · rw [gOf_some rfl]
      simp only [Sym.eval]
      show (BitVec.ofNat 64 0).toNat < rest.length
      simpa using List.length_pos_iff.mpr hne
    · rw [gOf_some rfl, gOf_some rfl]
      simp [Sym.eval]
    · intro j hj
      rw [gOf_some rfl] at hj
      simp [Sym.eval] at hj


/-! ## The run's count's loop -/

/-- The records not yet matched, `tw`'s measure. -/
def twLeft (g : Nat → BitVec 64) : Nat := (g 60).toNat - (g 66).toNat

/-- `tw`'s substitution to itself: the next record, region `6` at it. -/
def σTw : List (Nat × Sym) :=
  [(65, .bin .add .W64 (.lit 88) (.var 65)), (66, .bin .add .W64 (.var 66) (.lit 1)),
    (67, .bin .add .W64 (.var 61) (.bin .add .W64 (.lit 88) (.var 65)))]

/-- **A step of the run's count**: the panic at `.LBB19_88` dead (`run_no_borrow`), the next record
at `tw` with fewer left, or the call of `vec_with::<RHint>` with the count. -/
theorem tw_step (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {x : BitVec 64}
    (kVw : ∀ g s, AtS c tw (PTw c) g s → g 61 = x → ∀ s1 : MachineState,
      (Match (tw.envAt c.k g s.data) wTw.S1 s1.data ∧
        CondsOk (tw.envAt c.k g s.data) [(SBool.cmp .ult .W64 (.var 60) (.var 66), false),
          ((SBool.cmp .eq .W64 (.load 6 0 8) (.var 62)).not, true)] ∧
        Stop.Ok (tw.envAt c.k g s.data) c.k s1
          (.call "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa5RHintEB2_" 365)) ∨
      (Match (tw.envAt c.k g s.data) wTw.S4 s1.data ∧
        CondsOk (tw.envAt c.k g s.data) [(SBool.cmp .ult .W64 (.var 60) (.var 64), false),
          ((SBool.cmp .eq .W64 (.var 63) (.bin .add .W64 (.lit 88) (.var 65))).not, false),
          ((SBool.cmp .eq .W64 (.load 6 0 8) (.var 62)).not, false)] ∧
        Stop.Ok (tw.envAt c.k g s.data) c.k s1
          (.call "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa5RHintEB2_" 365)) →
      Eventually (step1 Host.exe) Q s1)
    (n : Nat) (s : MachineState) (hI : ∃ g, AtS c tw (PTw c) g s ∧ twLeft g = n ∧ g 61 = x) :
    Eventually (step1 Host.exe)
      (fun s' ↦ Q s' ∨ ∃ n' < n, ∃ g, AtS c tw (PTw c) g s' ∧ twLeft g = n' ∧ g 61 = x) s := by
  obtain ⟨g, hA, rfl, hx⟩ := hI
  obtain ⟨o, names, prog, m, lists, arms, rest, hlead, hF, hR, hne, h60, h62, h63, h64, h66, h65,
    hpre⟩ := hA.p
  obtain ⟨⟨i, hrest, h61⟩, hcp, hgt⟩ := hR
  obtain ⟨hlen, h32⟩ := rest_facts h hrest hne
  have hpos : 0 < rest.length := List.length_pos_iff.mpr hne
  have henv : (tw.envAt c.k g s.data).vars = g := rfl
  have hle : (g 66).toNat ≤ (g 60).toNat := by omega
  refine At2.walk hp hA wTw ⟨trivial, rfl, trivial, trivial, rfl, trivial⟩
    ⟨fun s1 ⟨_, hc, _⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ (kVw g s hA hx s1 (.inl ⟨hm, hc, hpc⟩)).mono
      fun _ hq ↦ .inl hq, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨_, hc, _⟩ ↦ ?_,
      fun s1 ⟨hm, hc, hpc⟩ ↦ (kVw g s hA hx s1 (.inr ⟨hm, hc, hpc⟩)).mono fun _ hq ↦ .inl hq, trivial⟩
  · -- `.LBB19_88` from the count's end at another `pc`: `rbx < rbp`, against `rbp ≤ rbx`
    have := cond_ult hc.1
    simp only [Sym.eval, henv] at this
    rw [run_no_borrow hle] at this
    cases this
  · -- record `j` at the first's `pc`, not the last: the next record
    have hne88 := cond_ne hc.1
    have heq := cond_eq hc.2.1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv] at hne88 heq
    have hj1 : (g 66).toNat + 1 < rest.length := by
      refine run_next h66 h32 fun he ↦ hne88 ?_
      rw [h63, h65, BitVec.add_comm, he]
    -- record `j`'s `pc` is the first's
    have hbase6 : (tw.envAt c.k g s.data).base 6 = g 61 + g 65 := by
      have := hA.m.aliases (.bin .add .W64 (.var 61) (.var 65)) 6 0 (by decide)
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv] at this
      rw [this]
      simp
    have hwj := rec_word h hF.base (i := i) (j := (g 66).toNat) (by omega)
    have hw0 := rec_word h hF.base (i := i) (j := 0) (by omega)
    simp only [Nat.mul_zero] at hw0
    rw [load8, hbase6, h61, h65, BitVec.add_zero,
      show (tw.envAt c.k g s.data).mem0 = s.data.dmem from rfl, hwj, h62] at heq
    have hpcj : pcOf (rest.getD (g 66).toNat []) = pcOf (rest.getD 0 []) := by
      have e1 : pcOf (rest.getD (g 66).toNat []) < 2 ^ 64 := by
        rw [hrest, ← hwj]; exact LibcWitness.wordOf_lt _ _
      have e2 : pcOf (rest.getD 0 []) < 2 ^ 64 := by
        rw [hrest, ← hw0]; exact LibcWitness.wordOf_lt _ _
      rw [← hrest] at heq
      have := congrArg BitVec.toNat heq
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e2] at this
    have hlo := gOf_lo (σ := σTw) (by decide) henv
    have hg66 : (gOf σTw (tw.envAt c.k g s.data) 66).toNat = (g 66).toNat + 1 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv]
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 1).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (lt64_of_lt32 (by omega))
    have hg65 : gOf σTw (tw.envAt c.k g s.data) 65 = BitVec.ofNat 64 (88 * ((g 66).toNat + 1)) := by
      rw [gOf_some rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv]
      rw [h65, BitVec.add_comm]
      exact ofNat88 _
    have hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have h17 : gOf σTw (tw.envAt c.k g s.data) 17 = c.base := by
      rw [gOf_none rfl, henv]; exact hA.fixed.base_eq
    have h5 : gOf σTw (tw.envAt c.k g s.data) 5 = c.res := by
      rw [gOf_none rfl, henv]; exact hA.fixed.regs .rdi
    have h3 : gOf σTw (tw.envAt c.k g s.data) 3 = c.outp := by
      rw [gOf_none rfl, henv]; exact hA.fixed.regs .rdx
    have h67 : gOf σTw (tw.envAt c.k g s.data) 67 =
        BitVec.ofNat 64 (c.pH + 88 * (i + ((g 66).toNat + 1))) := by
      rw [gOf_some rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv]
      rw [h61, h65, BitVec.add_comm (BitVec.ofNat 64 88), ofNat88, ← BitVec.ofNat_add]
      congr 1
      ring
    refine .done _ (.inr ⟨twLeft (gOf σTw (tw.envAt c.k g s.data)), ?_, _,
      edge_step h rfl hA hF.base hm hpc (B := tw) (P' := PTw c) (σs := σTw) (p := 6) (lim := [])
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (rec_fresh h h17 h5 h3 hk (i := i + ((g 66).toNat + 1)) (by omega) h67)
        (fun q hq ↦ ?_) (fun q hq ↦ by simp [tw, mk] at hq) fun hb1 hsame ↦ ?_, rfl,
        by rw [gOf_none rfl, henv]; exact hx⟩)
    · unfold twLeft
      rw [hg66, gOf_none rfl, henv]
      omega
    · simp only [tw, mk, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (gOf σTw (tw.envAt c.k g s.data) 61)
          (gOf σTw (tw.envAt c.k g s.data) 65) =
        (tw.envAt c.k (gOf σTw (tw.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
      rw [Env.base_eq (n := 88) rfl, gOf_none (j := 61) rfl, gOf_some (j := 65) rfl,
        gOf_some (j := 67) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp [Sym.eval, BinOp.apply, henv]
    · have hdm : s1.data.dmem = s.data.dmem :=
        Std.ExtHashMap.ext_getElem? fun a ↦ by
          rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
          exact hsame a fun ⟨_, hq, _⟩ ↦ by cases hq
      refine ⟨o, names, prog, m, lists, arms, rest, hlead, ?_, ?_, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlo]
        exact hF.of_dmem hdm (by simpa using hb1)
      · rw [gOf_none rfl, henv]
        exact ⟨⟨i, hrest, h61⟩, hcp, hgt⟩
      · rw [gOf_none rfl, henv]; exact h60
      · rw [gOf_none rfl, henv]; exact h62
      · rw [gOf_none rfl, henv]; exact h63
      · rw [gOf_none rfl, gOf_none rfl, henv]; exact h64
      · rw [hg66]; exact hj1
      · rw [hg65, hg66]
      · intro j hj
        rw [hg66] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hpre j hj
        · exact hpcj
  · -- `.LBB19_88` past every record: RAX is the records left
    have := cond_ult hc.1
    simp only [Sym.eval, henv] at this
    rw [h64, run_no_borrow (Nat.le_refl _)] at this
    cases this

/-- **The run's count**: from `tw`, the call of `vec_with::<RHint>` with the count. -/
theorem tw_loop (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {x : BitVec 64}
    (kVw : ∀ g s, AtS c tw (PTw c) g s → g 61 = x → ∀ s1 : MachineState,
      (Match (tw.envAt c.k g s.data) wTw.S1 s1.data ∧
        CondsOk (tw.envAt c.k g s.data) [(SBool.cmp .ult .W64 (.var 60) (.var 66), false),
          ((SBool.cmp .eq .W64 (.load 6 0 8) (.var 62)).not, true)] ∧
        Stop.Ok (tw.envAt c.k g s.data) c.k s1
          (.call "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa5RHintEB2_" 365)) ∨
      (Match (tw.envAt c.k g s.data) wTw.S4 s1.data ∧
        CondsOk (tw.envAt c.k g s.data) [(SBool.cmp .ult .W64 (.var 60) (.var 64), false),
          ((SBool.cmp .eq .W64 (.var 63) (.bin .add .W64 (.lit 88) (.var 65))).not, false),
          ((SBool.cmp .eq .W64 (.load 6 0 8) (.var 62)).not, false)] ∧
        Stop.Ok (tw.envAt c.k g s.data) c.k s1
          (.call "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa5RHintEB2_" 365)) →
      Eventually (step1 Host.exe) Q s1)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c tw (PTw c) g s) (hx : g 61 = x) :
    Eventually (step1 Host.exe) Q s :=
  NativeRustcX64.Sym.loop (fun n s ↦ ∃ g, AtS c tw (PTw c) g s ∧ twLeft g = n ∧ g 61 = x)
    (tw_step h hp kVw) ⟨g, hA, rfl, hx⟩

end

end

end ProverX64V3Clmul.Shim.StartK
