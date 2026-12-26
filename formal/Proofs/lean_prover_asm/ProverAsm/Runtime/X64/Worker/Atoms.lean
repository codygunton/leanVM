module

public import ProverAsm.Runtime.X64.Worker.Frame
import all Kraken.X64.Semantics

/-!
# The start's atomic accesses

- `Ok.count`: `lock inc` or `lock dec` of a reference count that `K` keeps between bounds; the flags then say that the
  new count is positive;
- `Ok.loadWord`: an atomic load of a shared word at a label;
- `load_step`: the load as the pool's `AtomicAt`, which is also what ends the start.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open Kraken.X64 (Operation)
open NativeRustcX64.Sym hiding toNat_sub_of_le

@[expose] public section

/-- At a count's `lock` instruction: region `0` the count, the register `r` at its offset `off`. -/
def countS (r : Reg64) (off : Int) : SState := init [8] [(r, .ptr 0 off)]

/-- The new count. -/
def newCount (inc : Bool) : Sym := .bin (if inc then .add else .sub) .W64 (.load 0 0 8) (.lit 1)

/-- After it: the new count, and its flags. -/
def countedS (r : Reg64) (off : Int) (inc : Bool) : SState :=
  { countS r off with
    mem := [⟨0, 0, 8, newCount inc⟩]
    flags := ⟨some .flagCF, some (.cmp .eq .W64 (newCount inc) (.lit 0)), some (.msb .W64 (newCount inc)),
      some (.cmp (if inc then .incV else .decV) .W64 (.load 0 0 8) (.load 0 0 8))⟩ }

/-- Directive `i` is the `lock inc` (`inc`) or `lock dec` of the count. -/
def countOk (code : List Directive) (i : Nat) (r : Reg64) (off : Int) (inc : Bool) : Bool :=
  lockAt code i (countS r off) == some (countedS r off inc, .ptr 0 0, 8)

/-- A load of a word at directive `i` that the symbolic executor steps: the state after it, the address and the width.
-/
def loadOf (code : List Directive) (i : Nat) (S : SState) : Option (SState × Sym × Nat) :=
  match code[i]? with
  | some (.instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem a))))) =>
    match stepOp (.mov (.reg r) (.regOrMem (.mem a)) : Operation w) S with
    | some (S', .fall) => (S.addr a).map fun x ↦ (S', x, w.bytes)
    | _ => none
  | _ => none

/-- Directive `i` loads the word at the label `l` into `r`. -/
def loadOk (code : List Directive) (i : Nat) (r : Reg64) (l : Label) : Bool :=
  loadOf code i (init [8] [] [(l, 0)]) ==
    some ((init [8] [] [(l, 0)]).setReg r (some (.load 0 0 8)), .label l, 8)

/-- What an atomic access leaves the thread: the next directive, its registers but those in `R`, its bytes. -/
structure Next [Host] {X : Type} (M : BitVec 64 → Prop) (j : Nat) (R : List Reg64) (c c' : OneThread X) : Prop where
  pc : c'.st.pc = Host.addrOf j
  regs : ∀ r, r ∉ R → reg c'.st.data r = reg c.st.data r
  mem : ∀ q, M q → c'.st.data.dmem.get? q = c.st.data.dmem.get? q

end

public section

/-! ## The flags of a new count -/

theorem inc_flags {x : BitVec 64} (h : x.toNat < 2 ^ 62) :
    (x + 1#64 ≠ 0#64) ∧ (x + 1#64).msb = false ∧ ((x + 1#64).toInt != x.toInt + 1) = false := by
  have h1 : (x + 1#64).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · rw [h0] at h1
    exact absurd h1 (by simp)
  · rw [BitVec.msb_eq_decide, h1]
    exact decide_eq_false (by omega)
  · rw [bne_eq_false_iff_eq, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega), h1]
    rfl

theorem dec_flags {x : BitVec 64} (h : x.toNat < 2 ^ 62) (h2 : 2 ≤ x.toNat) :
    (x - 1#64 ≠ 0#64) ∧ (x - 1#64).msb = false ∧ ((x - 1#64).toInt != x.toInt - 1) = false := by
  have h1 : (x - 1#64).toNat = x.toNat - 1 := BitVec.toNat_sub_of_le (by show 1 ≤ x.toNat; omega)
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · rw [h0] at h1
    have : (0#64).toNat = 0 := rfl
    omega
  · rw [BitVec.msb_eq_decide, h1]
    exact decide_eq_false (by omega)
  · rw [bne_eq_false_iff_eq, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega), h1]
    omega

/-! ## The steps -/

section
variable [Host] {code : List Directive} {k i n : Nat} {env : Env} {S S' : SState} {x : Sym} {st : MachineState}

/-- **A load**: the machine is about to make an atomic access of its operand, and one step takes it to the state the
executor gives. -/
theorem load_step (hp : NativeRustcX64.Placed code k) (h : loadOf code i S = some (S', x, n)) (hwf : env.WFRo)
    (hm : Match env S st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    AtomicAt Host.exe [(x.eval env, n)] st ∧
      step1 Host.exe st fun s ↦ Match env S' s.data ∧ s.pc = Host.addrOf (k + i + 1) := by
  unfold loadOf at h
  split at h
  · rename_i w r a hi
    split at h
    · rename_i S'' hs
      obtain ⟨x', hx, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hd : Host.prog[k + i]? = some (.instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem a))))) :=
        hp.1.getElem?_of hi rfl
      refine ⟨⟨k + i, _, _, by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, hpc.symm, _,
        List.mem_singleton_self _, ?_⟩, ?_⟩
      · exact ⟨rfl, hm.addr hx _⟩
      · have hdp : [Kraken.Directive.instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem a))))].IsInfixAt
            Host.prog (k + i) :=
          List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
            obtain rfl : j = 0 := by simpa using hj
            exact hd
        obtain ⟨d, pc⟩ := st
        simp only at hpc
        subst hpc
        exact stepOp_step1 hdp hwf hm hs nofun
    · cases h
  · cases h

/-- Directive `i` swaps a register with a word in memory: the state after it, the address and the width. -/
@[expose] def xchgAt (code : List Directive) (i : Nat) (S : SState) : Option (SState × Sym × Nat) :=
  match code[i]? with
  | some (.instr (.regular .W64 w (.xchg (.mem a) src))) =>
    match stepOp (.xchg (.mem a) src : Operation w) S with
    | some (S', .fall) => (S.addr a).map fun x ↦ (S', x, w.bytes)
    | _ => none
  | _ => none

/-- **A swap**: atomic without a prefix. -/
theorem xchg_step (hp : NativeRustcX64.Placed code k) (h : xchgAt code i S = some (S', x, n)) (hwf : env.WFRo)
    (hm : Match env S st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    AtomicAt Host.exe [(x.eval env, n)] st ∧
      step1 Host.exe st fun s ↦ Match env S' s.data ∧ s.pc = Host.addrOf (k + i + 1) := by
  unfold xchgAt at h
  split at h
  · rename_i w a src hi
    split at h
    · rename_i S'' hs
      obtain ⟨x', hx, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hd : Host.prog[k + i]? = some (.instr (.regular .W64 w (.xchg (.mem a) src))) := hp.1.getElem?_of hi rfl
      refine ⟨⟨k + i, _, _, by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, hpc.symm, _,
        List.mem_singleton_self _, ?_⟩, ?_⟩
      · exact ⟨rfl, hm.addr hx _⟩
      · have hdp : [Kraken.Directive.instr (.regular .W64 w (.xchg (.mem a) src))].IsInfixAt Host.prog (k + i) :=
          List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
            obtain rfl : j = 0 := by simpa using hj
            exact hd
        obtain ⟨d, pc⟩ := st
        simp only at hpc
        subst hpc
        exact stepOp_step1 hdp hwf hm hs nofun
    · cases h
  · cases h

end

/-- An aligned word does not wrap around. -/
theorem noWrap_aligned {a : BitVec 64} (h : a.toNat % 8 = 0) : NoWrap a 8 := by
  have := a.isLt
  unfold NoWrap
  omega

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {k i : Nat} {tb a : BitVec 64} {Post : OneThread X → Prop} {code : List Directive}

omit [Host] in
/-- The environment of one shared word. -/
theorem word_wf {m : MachineData} (hm : Mapped m.dmem a 8) (hn : NoWrap a 8) :
    (Env.ofMachine m [(a, 8)] (fun _ ↦ 0) 0).WFRo :=
  wfRo_split [(a, 8)] [] rfl rfl
    (fun r hr ↦ by
      rw [List.append_nil, List.mem_singleton] at hr
      subst hr
      exact ⟨hm, hn⟩) (List.pairwise_singleton _ _) fun _ _ _ hr ↦ nomatch hr

/-- **A `lock inc` or `lock dec` of a count**: `K` keeps the count below `2 ^ 62`, and at least `2` before a `dec`. -/
theorem Ok.countT (hs : Setting rt Pk H I M0) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hp : NativeRustcX64.Placed code k)
    {r : Reg64} {off : Int} {inc : Bool} (hc : countOk code i r off inc = true) (hpc : c.st.pc = Host.addrOf (k + i))
    (hr : reg c.st.data r = a + BitVec.ofInt 64 off) (hal : a.toNat % 8 = 0) (haA : ∀ q, InRange a 8 q → H.atom q)
    (hg : ∀ q, InRange a 8 q → GotApart q 1) {K' : X → DataMem → Prop} (hK' : Stable H J K')
    (hn : ∀ x d, K x d → ∃ n, WordAt d a 8 n ∧ n < 2 ^ 62 ∧ (inc = false → 2 ≤ n))
    (hput : ∀ x d d' n, K x d → WordAt d a 8 n → WordAt d' a 8 (if inc then n + 1 else n - 1) →
      SameOutside d d' (InRange a 8) → K' x d')
    (hgu : ∀ d d', SameOutside d d' (InRange a 8) → H.guar d d')
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K' c' → Next M (k + i + 1) [] c c' → c'.st.data.status.zf = false →
      c'.st.data.status.sf = c'.st.data.status.of → Runs rt Pk tb H I J Post c') :
    Turn rt Pk tb H I J Post c := by
  obtain ⟨n, hw, hlt, h2⟩ := hn _ _ h.know
  have hnw := noWrap_aligned hal
  have hwf := word_wf hw.1 hnw
  have hm : Match (Env.ofMachine c.st.data [(a, 8)] (fun _ ↦ 0) 0) (countS r off) c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hr, trivial⟩ trivial (bounds := []) trivial (aliases := []) trivial
  obtain ⟨hat, hst⟩ := lock_step hp (beq_iff_eq.mp hc) hwf hm hpc
  rw [show (Sym.ptr 0 0).eval (Env.ofMachine c.st.data [(a, 8)] (fun _ ↦ 0) 0) = a from BitVec.add_zero _] at hat
  have hload : (Sym.load 0 0 8).eval (Env.ofMachine c.st.data [(a, 8)] (fun _ ↦ 0) 0) = BitVec.ofNat 64 n :=
    load_eval (BitVec.add_zero _) hw
  have hx : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine h.atomicT hs hK' (a := (a, 8)) (fun b hb ↦ ?_) hat haA hg
    (Q := fun s ↦ s.pc = Host.addrOf (k + i + 1) ∧ (∀ r, reg s.data r = reg c.st.data r) ∧
      s.data.status.zf = false ∧ s.data.status.sf = s.data.status.of ∧
      SameOutside c.st.data.dmem s.data.dmem (InRange a 8))
    (step1_mono hst fun s ⟨hm', hpc'⟩ ↦ ?_) fun s c' ⟨hpc', hrg, hz, hsf, hso⟩ hc' ha _ ↦ ?_
  · rw [List.mem_singleton] at hb
    subst hb
    exact ⟨.inr (.inr (.inr rfl)), hal⟩
  · have hso : SameOutside c.st.data.dmem s.data.dmem (InRange a 8) := fun q hq ↦
      hm'.sameOutside_ro hwf q fun ⟨w, hw', b, sz, hb', h3, h4⟩ ↦ hq (by
        obtain rfl := List.mem_singleton.mp hw'
        cases hb'
        exact (Sym.inRange_iff hnw).mpr ⟨h3, h4⟩)
    have hrg : ∀ r', reg s.data r' = reg c.st.data r' := fun r' ↦ by
      obtain ⟨v, hv⟩ : ∃ v, (countS r off).reg r' = some v := by cases r' <;> exact ⟨_, rfl⟩
      exact (hm'.regs r' v hv).trans (hm.regs r' v hv).symm
    have hw' := word_written hm' (r := 0) (o := 0) (n := 8) (b := a) (sz := 8) rfl (by decide) (v := newCount inc)
      (fun j hj ↦ by
        have : ∀ j < 8, findWrite 0 (0 + j) [⟨0, 0, 8, newCount inc⟩] = some (newCount inc, j) := by
          intro j hj
          simp [findWrite, hj]
        exact this j hj) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw'
    have hz := hm'.flags.2.1 _ rfl
    have hsf := hm'.flags.2.2.1 _ rfl
    have hof := hm'.flags.2.2.2 _ rfl
    have fin : ∀ y : BitVec 64, (newCount inc).eval (Env.ofMachine c.st.data [(a, 8)] (fun _ ↦ 0) 0) = y →
        y ≠ 0#64 → y.msb = false → s.data.status.of = false → y.toNat = (if inc then n + 1 else n - 1) →
        (s.pc = Host.addrOf (k + i + 1) ∧ (∀ r, reg s.data r = reg c.st.data r) ∧ s.data.status.zf = false ∧
          s.data.status.sf = s.data.status.of ∧ SameOutside c.st.data.dmem s.data.dmem (InRange a 8)) ∧
          SameOutside c.st.data.dmem s.data.dmem (InRange a 8) ∧ Kept c.st.data.dmem s.data.dmem ∧
          s.data.df = false ∧ K' c.aux s.data.dmem ∧ H.guar c.st.data.dmem s.data.dmem := fun y hy h0 hms ho hyn ↦ by
      refine ⟨⟨hpc', hrg, ?_, ?_, hso⟩, hso, hm'.kept_ro hwf, (hm'.df.trans hm.df.symm).trans h.df,
        hput _ _ _ n h.know hw ?_ hso, hgu _ _ hso⟩
      · exact hz.trans (eq64.trans (decide_eq_false fun h' ↦ h0 (hy.symm.trans h')))
      · rw [ho, hsf]
        show (low .W64 ((newCount inc).eval _)).msb = false
        rw [hy, low_W64]
        exact hms
      · rw [hy, hyn] at hw'
        exact hw'
    cases inc with
    | true =>
      obtain ⟨f1, f2, f3⟩ := inc_flags (x := BitVec.ofNat 64 n) (by omega)
      refine fin (BitVec.ofNat 64 n + 1#64) ?_ f1 f2 (hof.trans ?_) ?_
      · show BinOp.apply .add .W64 ((Sym.load 0 0 8).eval _) 1#64 = _
        rw [hload]
        simp only [BinOp.apply, low_W64, ext_W64]
      · show CmpOp.apply .incV .W64 ((Sym.load 0 0 8).eval _) ((Sym.load 0 0 8).eval _) = false
        rw [hload]
        simp only [CmpOp.apply, low_W64]
        exact f3
      · rw [BitVec.toNat_add, hx, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        rfl
    | false =>
      have h2 := h2 rfl
      obtain ⟨f1, f2, f3⟩ := dec_flags (x := BitVec.ofNat 64 n) (by omega) (by omega)
      refine fin (BitVec.ofNat 64 n - 1#64) ?_ f1 f2 (hof.trans ?_) ?_
      · show BinOp.apply .sub .W64 ((Sym.load 0 0 8).eval _) 1#64 = _
        rw [hload]
        simp only [BinOp.apply, low_W64, ext_W64]
      · show CmpOp.apply .decV .W64 ((Sym.load 0 0 8).eval _) ((Sym.load 0 0 8).eval _) = false
        rw [hload]
        simp only [CmpOp.apply, low_W64]
        exact f3
      · rw [BitVec.toNat_sub_of_le (by show 1 ≤ (BitVec.ofNat 64 n).toNat; omega), hx]
        rfl
  · have hrg' : ∀ r, reg c'.st.data r = reg c.st.data r := fun r ↦ by
      show c'.st.data.regs.get64 r = _
      rw [ha.regs]
      exact hrg r
    have hst' : c'.st.data.status = s.data.status := by rw [ha.st]
    refine cont c' hc' ⟨ha.pc.trans hpc', fun r _ ↦ hrg' r, fun q hq ↦ (ha.mem q hq).trans (hso q fun h' ↦
      (hs.ro q (h.sub q hq)).2 (haA q h'))⟩ ?_ ?_
    · rw [hst']; exact hz
    · rw [hst']; exact hsf

/-- `Ok.countT`, as a run. -/
theorem Ok.count (hs : Setting rt Pk H I M0) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hp : NativeRustcX64.Placed code k)
    {r : Reg64} {off : Int} {inc : Bool} (hc : countOk code i r off inc = true) (hpc : c.st.pc = Host.addrOf (k + i))
    (hr : reg c.st.data r = a + BitVec.ofInt 64 off) (hal : a.toNat % 8 = 0) (haA : ∀ q, InRange a 8 q → H.atom q)
    (hg : ∀ q, InRange a 8 q → GotApart q 1) {K' : X → DataMem → Prop} (hK' : Stable H J K')
    (hn : ∀ x d, K x d → ∃ n, WordAt d a 8 n ∧ n < 2 ^ 62 ∧ (inc = false → 2 ≤ n))
    (hput : ∀ x d d' n, K x d → WordAt d a 8 n → WordAt d' a 8 (if inc then n + 1 else n - 1) →
      SameOutside d d' (InRange a 8) → K' x d')
    (hgu : ∀ d d', SameOutside d d' (InRange a 8) → H.guar d d')
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K' c' → Next M (k + i + 1) [] c c' → c'.st.data.status.zf = false →
      c'.st.data.status.sf = c'.st.data.status.of → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c :=
  .step _ _ (h.countT hs hp hc hpc hr hal haA hg hK' hn hput hgu cont) fun _ h ↦ h

/-- **An atomic load of the shared word at the label `l`** into `r`: the word `v` it had, and what `K` knew of `v`. -/
theorem Ok.loadWord (hs : Setting rt Pk H I M0) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hp : NativeRustcX64.Placed code k)
    {r : Reg64}
    {l : Label} (hc : loadOk code i r l = true) (hpc : c.st.pc = Host.addrOf (k + i))
    (hal : (addrOf l).toNat % 8 = 0) (haA : ∀ q, InRange (addrOf l) 8 q → H.atom q)
    (hg : ∀ q, InRange (addrOf l) 8 q → GotApart q 1) (hK : Stable H J K)
    {K' : BitVec 64 → X → DataMem → Prop} (hK' : ∀ v, Stable H J (K' v))
    (hput : ∀ x d v, K x d → WordAt d (addrOf l) 8 v.toNat → K' v x d)
    (cont : ∀ v c', Ok rt Pk H I M0 σ1 d1 M (K' v) c' → Next M (k + i + 1) [r] c c' → reg c'.st.data r = v →
      Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c := by
  have hnw := noWrap_aligned hal
  have hw : WordAt c.st.data.dmem (addrOf l) 8 (wordOf c.st.data.dmem (addrOf l) 8) :=
    wordAt_self fun j hj ↦ hK.mapped _ _ _ h.know (haA _ (inRange_at hnw hj))
  have hlt : wordOf c.st.data.dmem (addrOf l) 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  generalize wordOf c.st.data.dmem (addrOf l) 8 = n at hw hlt
  have hx : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hwf := word_wf hw.1 hnw
  have hm : Match (Env.ofMachine c.st.data [(addrOf l, 8)] (fun _ ↦ 0) 0) (init [8] [] [(l, 0)]) c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ (bounds := []) trivial (aliases := []) trivial
  obtain ⟨hat, hst⟩ := load_step hp (beq_iff_eq.mp hc) hwf hm hpc
  have hall : ∀ s : MachineState, Match (Env.ofMachine c.st.data [(addrOf l, 8)] (fun _ ↦ 0) 0)
      ((init [8] [] [(l, 0)]).setReg r (some (.load 0 0 8))) s.data →
      ∀ q, s.data.dmem.get? q = c.st.data.dmem.get? q := fun s hm' q ↦
    hm'.sameOutside_ro hwf q fun ⟨w, hw', _⟩ ↦ nomatch hw'
  refine h.atomic hs (hK' (BitVec.ofNat 64 n)) (a := (addrOf l, 8)) (fun b hb ↦ ?_) hat haA hg
    (Q := fun s ↦ s.pc = Host.addrOf (k + i + 1) ∧ (∀ r', r' ≠ r → reg s.data r' = reg c.st.data r') ∧
      reg s.data r = BitVec.ofNat 64 n ∧ ∀ q, s.data.dmem.get? q = c.st.data.dmem.get? q)
    (step1_mono hst fun s ⟨hm', hpc'⟩ ↦ ⟨⟨hpc', fun r' hr' ↦ ?_, ?_, hall s hm'⟩, fun q _ ↦ hall s hm' q,
      hm'.kept_ro hwf, (hm'.df.trans hm.df.symm).trans h.df, hput _ _ _
        ((hK.own _ _ _ h.know fun q _ ↦ hall s hm' q)) ?_, hs.guar _ _ fun q _ ↦ hall s hm' q⟩)
    fun s c' ⟨hpc', hrg, hrv, hmem⟩ hc' ha ↦ ?_
  · rw [List.mem_singleton] at hb
    subst hb
    exact ⟨.inr (.inr (.inr rfl)), hal⟩
  · have hv : ((init [8] [] [(l, 0)]).setReg r (some (.load 0 0 8))).reg r' = some (.reg r') := by
      cases r <;> cases r' <;> first | exact absurd rfl hr' | rfl
    exact hm'.regs r' _ hv
  · have hv : ((init [8] [] [(l, 0)]).setReg r (some (.load 0 0 8))).reg r = some (.load 0 0 8) := by
      cases r <;> rfl
    exact (hm'.regs r _ hv).trans (load_eval (BitVec.add_zero _) hw)
  · rw [hx]
    exact hw.of_agree fun j _ ↦ hall s hm' _
  · have hrg' : ∀ r', reg c'.st.data r' = reg s.data r' := fun r' ↦ by
      show c'.st.data.regs.get64 r' = _
      rw [ha.regs]
    exact cont _ c' hc' ⟨ha.pc.trans hpc', fun r' hr' ↦ (hrg' r').trans (hrg r' fun h' ↦ hr' (h' ▸
      List.mem_singleton_self _)), fun q hq ↦ (ha.mem q hq).trans (hmem q)⟩ ((hrg' r).trans hrv)

end

end

end ProverAsm.Runtime.Worker
