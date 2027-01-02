module

public import ProverAsm.Commit.X64.Rows.SubsCuts
public import ProverAsm.Commit.X64.Rows.PlacesEntry
public import ProverAsm.Commit.X64.Rows.PartsFacts
public import ProverAsm.Commit.X64.RegionsRo
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.SubsCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `rows` of a codeword that keeps nothing: the captures and the sub-blocks' numbers

`Rebuilt` is what the arm reads of its precondition: the plan, the lanes and the message. `subs_run` goes from the entry
to 303 or 307, or to a stop: the numbers `q >> log_sub` of all the positions are in a new block.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- The ghosts that the plan fixes. -/
def fixN (N start deep maxG nl n cnt : Nat) : List (Nat × BitVec 64) :=
  [(21, BitVec.ofNat 64 cnt), (22, BitVec.ofNat 64 n), (23, BitVec.ofNat 64 (N - deep)), (25, BitVec.ofNat 64 deep),
    (36, BitVec.ofNat 64 N), (38, BitVec.ofNat 64 start), (39, BitVec.ofNat 64 maxG), (40, BitVec.ofNat 64 nl)]

/-- The number of the sub-block of position `j`. -/
abbrev subOf (ps : List Nat) (ls : Nat) (j : Nat) : Nat := ps.getD j 0 / 2 ^ ls

section
variable [Host]

/-- **The codeword keeps nothing**: tag 2, the plan, and the message `msg` with its `nl` lanes. -/
structure Rebuilt (rt : Runtime) (S : Nat) (σ0 : RtState) (N start deep maxG nl n : Nat) (lane : Nat → Array K)
    (msg : List K) (ps : List Nat) (m0 : MachineData) : Prop
    extends ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0 where
  tag : UsizeAt m0.dmem (reg m0 .rdx) 2
  startAt : UsizeAt m0.dmem (off (reg m0 .rdx) 24) start
  deepAt : UsizeAt m0.dmem (off (reg m0 .rdx) 32) deep
  maxAt : UsizeAt m0.dmem (off (reg m0 .rdx) 40) maxG
  lanesAt : UsizeAt m0.dmem (off (reg m0 .rdx) 48) nl
  start_le : start ≤ deep
  deep_le : deep ≤ N
  N_le : N ≤ 63
  msgLen : (reg m0 .r8).toNat = msg.length
  words : KsAt m0.dmem (reg m0 .rcx) msg
  lanes : ∀ t, lane t = laneMsg msg nl n (2 ^ (N - start)) t
  dim0 : 0 < N
  fits : n * 2 ^ N < 2 ^ 60

/-- **With the plan on the frame**, and `i` numbers there. -/
def CapS (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∀ p ∈ fixN N start deep maxG nl n ps.length, g p.1 = p.2) ∧
    PlacesF rt σ0 m0 ps.length (subOf ps (N - deep)) i (g 24) d

/-- At the head of the loop of 16 words. -/
def AtS16 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapS rt σ0 m0 N start deep maxG nl n ps i g d ∧ TurnAt m0 ps.length 16 i g ∧ g 26 = BitVec.ofNat 64 (N - deep) ∧
    g 28 = BitVec.ofNat 64 (8 * i) ∧ g 29 = BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) ∧
    g 30 = BitVec.ofNat 64 (ps.length / 16 * 16)

/-- At the head of the loop of 4 words. -/
def AtS4 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapS rt σ0 m0 N start deep maxG nl n ps i g d ∧ TurnAt m0 ps.length 4 i g ∧ g 26 = BitVec.ofNat 64 (N - deep) ∧
    g 28 = BitVec.ofNat 64 i ∧ g 30 = BitVec.ofNat 64 (ps.length / 4 * 4)

/-- At the head of the loop of one word. -/
def AtS1 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapS rt σ0 m0 N start deep maxG nl n ps i g d ∧ TurnAt m0 ps.length 1 i g ∧ g 26 = BitVec.ofNat 64 (N - deep) ∧
    g 28 = BitVec.ofNat 64 i

/-- The goal of the loops: all the numbers are there, at 303, or at 307 with two positions or more. -/
abbrev FilledS (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat)
    (ps : List Nat) (st : MachineState) : Prop :=
  ∃ i, (i = 303 ∨ i = 307 ∧ 2 ≤ ps.length) ∧ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (sd i)
    (CapS rt σ0 m0 N start deep maxG nl n ps ps.length) g st (rtRel σ0.own)

variable {k : Nat} {rt : Runtime} {S Sr N start deep maxG nl n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {msg : List K} {ps : List Nat} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The facts of the arm for a codeword that keeps nothing.** -/
theorem Rebuilt.of_pre {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    (h : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hm : RowsMore S σ0 T pool wp sc N n ps m0)
    (h2 : UsizeAt m0.dmem (reg m0 .rdx) 2) :
    ∃ deep maxG nl, Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0 := by
  obtain ⟨hdf, hal, hrt, -, ev, tb, hntt, ⟨hN, hn, hst, deep, maxG, hdeep, hmax, hsd, hdN, harm⟩, hr8, hks, hcnt, hps0,
    hpos, -, hlt, hn0, hN63, hres, harg, -, -, -, hreg, -⟩ := h
  have hw2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt h2).2
  rcases harm with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, nl, hnl, hlane⟩
  · exact absurd (hw2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2) (by decide)
  · exact absurd (hw2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2) (by decide)
  have hdim : UsizeAt m0.dmem (off (reg m0 .rsi) 40) N := by
    obtain ⟨-, ⟨_, -, -, h40, -⟩, -⟩ := hntt
    simpa only [off, addr_add] using h40
  replace hreg := hreg.regions
  rw [rowsRegions, List.cons_append, List.cons_append] at hreg
  have hsub : ∀ r ∈ (objs ps msg.length (reg m0 .rcx) m0).tail,
      r ∈ [(reg m0 .rdx, codewordBytes), (reg m0 .rcx, 8 * msg.length), (reg m0 .r9, 8 * ps.length)] ++
        (CodewordBuf m0.dmem (reg m0 .rdx)).toList ++ nttRegions (reg m0 .rsi) ev tb N := fun r hr => by
    simp only [objs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hapart : ∀ r ∈ objs ps msg.length (reg m0 .rcx) m0,
      OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ0.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun r hr => by
    refine hreg.1 r ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub r hr)
  have hmapped : ∀ r ∈ objs ps msg.length (reg m0 .rcx) m0, Mapped m0.dmem r.1 r.2 := fun r hr => by
    simp only [objs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hres
    · exact RunLayers.ntt_mapped hntt
    · exact hm.record
    · exact mapped_words _ fun i hi => ⟨_, hpos i hi⟩
    · exact fun i hi => by
        rw [hks.2 i (by rw [Twiddle.length_flatMap_toBytes]; exact hi)]
        rfl
  exact ⟨deep, maxG, nl,
    { rtPre := hrt, df := hdf, al := hal, dim := hdim, cwN := hN, cwn := hn, cnt := ⟨harg, hcnt⟩, pos := hpos, lt := hlt
      n0 := hn0, ps0 := hps0, mapped := hmapped, apart := hapart
      res := fun r hr => (List.pairwise_cons.mp hreg.2).1 r (hsub r hr)
      arg := hm.arg, size := by rw [Nat.mul_comm n]; exact hm.size
      few := hm.few
      tag := h2, startAt := hst, deepAt := hdeep, maxAt := hmax, lanesAt := hnl, start_le := hsd, deep_le := hdN
      N_le := hN63, msgLen := hr8, words := hks, lanes := hlane, dim0 := hm.dim, fits := hm.fits }⟩

/-! ## The words -/

/-- A position, shifted. -/
theorem sub_lt (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) :
    ∀ j < ps.length, subOf ps (N - deep) j < 2 ^ 64 := fun j hj => by
  show ps.getD j 0 / _ < _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hW.pos j hj).1

/-- The word of the loop of one word. -/
theorem shr_ev {s i t : Nat} (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hc : TurnOk s c = true) (hT : TurnAt m0 ps.length s i g) (ht : t < s)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (h26 : g 26 = BitVec.ofNat 64 (N - deep)) :
    (Sym.bin .shr .W64 (.load 7 (8 * t) 8) (.var 26)).eval (c.envAt k g st.data) =
      BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := by
  have h1 := hT.1
  have hN := hW.N_le
  show BinOp.apply .shr .W64 ((Sym.load 7 (8 * t) 8).eval (c.envAt k g st.data)) (g 26) = _
  rw [turn_load hW.toArmPre hS hc hT ht hA, h26]
  exact shr_ofNat (by omega) (hW.toArmPre.lt64 _)

/-- The lane of the vector loops: zero from 64, which the count never is. -/
theorem srlv_ev {s i t : Nat} (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hc : TurnOk s c = true) (hT : TurnAt m0 ps.length s i g) (ht : t < s)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (h26 : g 26 = BitVec.ofNat 64 (N - deep)) :
    (Sym.ite (.cmp .ult .W64 (.var 26) (.lit 64)) (.bin .shr .W64 (.load 7 (8 * t) 8) (.var 26)) (.lit 0)).eval
      (c.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := by
  have hN := hW.N_le
  have h : (SBool.cmp .ult .W64 (.var 26) (.lit 64)).eval (c.envAt k g st.data) = true := by
    rw [ult_ev (m := N - deep) (n := 64) (show (Sym.var 26).eval (c.envAt k g st.data) = _ from h26) rfl (by omega)
      (by decide)]
    exact decide_eq_true (by omega)
  rw [← shr_ev hW hS hc hT ht hA h26]
  show (if (SBool.cmp .ult .W64 (.var 26) (.lit 64)).eval (c.envAt k g st.data) = true then _ else _) = _
  exact ite_eq_left h

omit [Host] in
/-- The fixed ghosts at other ghosts that agree on them. -/
theorem fixN_of {cnt : Nat} {g g' : Nat → BitVec 64} (h : ∀ p ∈ fixN N start deep maxG nl n cnt, g p.1 = p.2)
    (he : ∀ j ∈ [21, 22, 23, 25, 36, 38, 39, 40], g' j = g j) :
    ∀ p ∈ fixN N start deep maxG nl n cnt, g' p.1 = p.2 := fun p hp => by
  refine (he p.1 ?_).trans (h p hp)
  simp only [fixN, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## The loops -/

/-- The word that a turn of each loop writes at its place `t`. -/
def wordS1 (t : Nat) : Sym := .bin .shr .W64 (.load 7 (8 * t) 8) (.var 26)
def wordS4 (t : Nat) : Sym :=
  .ite (.cmp .ult .W64 (.var 26) (.lit 64)) (.bin .shr .W64 (.load 7 (8 * t) 8) (.var 26)) (.lit 0)
abbrev wordS16 (t : Nat) : Sym := wordS4 t

sym_walk wS1 := run code jtS cutsS s1.i s1.S

/-- **One word a turn**, to the end. -/
theorem runS1 (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S) :
    ∀ r i, i + r + 1 = ps.length → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) s1 (AtS1 rt σ0 m0 N start deep maxG nl n ps i) g st
        (rtRel σ0.own) →
      Eventually (step1 Host.exe) (FilledS k rt S σ0 m0 N start deep maxG nl n ps) st
  | r, i, hr, g, st, hA => by
    have hW1 := hW.toArmPre
    have hc : TurnOk 1 s1 = true := by decide +kernel
    have hc1 : Std1 s1 = true := by decide +kernel
    have hcl := hW1.cnt_lt
    obtain ⟨⟨hdf, f, hpl⟩, hT, h26, h28⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (s1.envAt k g st.data) = BitVec.ofNat 64 (i + 1) :=
      add_ev (env := s1.envAt k g st.data) (a := .var 28) (b := .lit 1) (m := i) (n := 1) h28 rfl
    have e21 : (Sym.var 21).eval (s1.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have hv0 : ∀ t < 1, (∀ u < 8, findWrite 8 (8 * t + u) wS1.S0.mem = some (wordS1 t, u)) ∧
        (wordS1 t).eval (s1.envAt k g st.data) =
          BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 1, ∀ u < 8, findWrite 8 (8 * t + u) wS1.S0.mem = some (wordS1 t, u)) t ht,
        shr_ev hW hS hc hT ht hA h26⟩
    refine At2.walk hp hA (cuts := cutsS) (jt := jtS) wS1 ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (s1.envAt k g st.data)) =
          true := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)))] s1 s1 7 wS1.S0
          [(0, 0, 608), (8, 0, 8)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv0
      have e8 : (Sym.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)).eval (s1.envAt k g st.data) =
          BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [mul_ev (env := s1.envAt k g st.data) (n := 8) e28 rfl, Nat.mul_comm]
      have hT1 : TurnAt m0 ps.length 1 (i + 1) (gOf [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)))]
          (s1.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e8]; rfl) (by rw [← e8]; rfl)
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        refine runS1 hp hW hS r (i + 1) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := s1) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT1, h26,
            e28⟩)
        exact e8
    · have heq : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (s1.envAt k g st.data)) =
          false := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
      have hok : edgeOk2 [] s1 (sd 303) 7 wS1.S0 [(0, 0, 608), (8, 0, 8)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv0
      rw [← heq] at hpl1
      exact .done _ ⟨303, .inl rfl, _, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := sd 303) hpc hok (by decide +kernel)
        (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩

sym_walk wS4 := run code jtS cutsS s4.i s4.S

/-- **4 words a turn**, then one a turn. -/
theorem runS4 (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S) :
    ∀ r i, i + 4 * r + 4 = ps.length / 4 * 4 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) s4 (AtS4 rt σ0 m0 N start deep maxG nl n ps i) g st
        (rtRel σ0.own) →
      Eventually (step1 Host.exe) (FilledS k rt S σ0 m0 N start deep maxG nl n ps) st
  | r, i, hr, g, st, hA => by
    have hW1 := hW.toArmPre
    have hc : TurnOk 4 s4 = true := by decide +kernel
    have hc1 : Std1 s4 = true := by decide +kernel
    have hcl := hW1.cnt_lt
    obtain ⟨⟨hdf, f, hpl⟩, hT, h26, h28, h30⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .add .W64 (.lit 4) (.var 28)).eval (s4.envAt k g st.data) = BitVec.ofNat 64 (4 + i) :=
      add_ev (env := s4.envAt k g st.data) (a := .lit 4) (b := .var 28) (m := 4) (n := i) rfl h28
    rw [Nat.add_comm] at e28
    have e21 : (Sym.var 21).eval (s4.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have e30 : (Sym.var 30).eval (s4.envAt k g st.data) = BitVec.ofNat 64 (ps.length / 4 * 4) := h30
    have hv0 : ∀ t < 4, (∀ u < 8, findWrite 8 (8 * t + u) wS4.S0.mem = some (wordS4 t, u)) ∧
        (wordS4 t).eval (s4.envAt k g st.data) =
          BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 4, ∀ u < 8, findWrite 8 (8 * t + u) wS4.S0.mem = some (wordS4 t, u)) t ht,
        srlv_ev hW hS hc hT ht hA h26⟩
    have hv1 : ∀ t < 4, (∀ u < 8, findWrite 8 (8 * t + u) wS4.S1.mem = some (wordS4 t, u)) ∧
        (wordS4 t).eval (s4.envAt k g st.data) =
          BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 4, ∀ u < 8, findWrite 8 (8 * t + u) wS4.S1.mem = some (wordS4 t, u)) t ht,
        srlv_ev hW hS hc hT ht hA h26⟩
    have e8 : (Sym.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)).eval (s4.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (i + 4)) := by
      rw [mul_ev (env := s4.envAt k g st.data) (n := 8) e28 rfl, Nat.mul_comm]
    have e80 : (Sym.bin .mul .W64 (.var 30) (.lit 8)).eval (s4.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (ps.length / 4 * 4)) := by
      rw [mul_ev (env := s4.envAt k g st.data) (n := 8) e30 rfl, Nat.mul_comm]
    have hend : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (s4.envAt k g st.data)) =
        false → ps.length / 4 * 4 = i + 4 := fun h => by
      rwa [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at h
    refine At2.walk hp hA (cuts := cutsS) (jt := jtS) wS4 ⟨trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (s4.envAt k g st.data)) =
          true := ht.1
      rw [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .add .W64 (.lit 4) (.var 28)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)))] s4 s4 7 wS4.S0
          [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv0
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        have hT1 : TurnAt m0 ps.length 4 (i + 4) (gOf [(28, .bin .add .W64 (.lit 4) (.var 28)),
            (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8))),
            (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)))]
            (s4.envAt k g st.data)) :=
          turnAt_of (by omega) (by rw [← h9, ← e8]; rfl) (by rw [← e8]; rfl)
        refine runS4 hp hW hS r (i + 4) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := s4) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT1, h26,
            e28, h30⟩)
        exact e8
    · have heq := hend ht.2.1
      have he : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (s4.envAt k g st.data) = true := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_true_eq] at he
      have hok : edgeOk2 [] s4 (sd 307) 7 wS4.S1 [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv1
      rw [← heq, ← he] at hpl1
      exact .done _ ⟨307, .inr ⟨rfl, by omega⟩, _, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := sd 307) hpc hok
        (by decide +kernel) (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel)
        ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩
    · have heq := hend ht.2.1
      have hne : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (s4.envAt k g st.data) = false := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .var 30), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] s4 s1 7 wS4.S1
          [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv1
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 1 (ps.length / 4 * 4) (gOf [(28, .var 30),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (s4.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine runS1 hp hW hS (ps.length - ps.length / 4 * 4 - 1) (ps.length / 4 * 4) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := s1) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT1, h26,
            h30⟩)
      exact e80

sym_walk wS16 := run code jtS cutsS s16.i s16.S

/-- **16 words a turn**, then the rest. -/
theorem runS16 (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S) :
    ∀ r i, i + 16 * r + 16 = ps.length / 16 * 16 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) s16 (AtS16 rt σ0 m0 N start deep maxG nl n ps i) g st
        (rtRel σ0.own) →
      Eventually (step1 Host.exe) (FilledS k rt S σ0 m0 N start deep maxG nl n ps) st
  | r, i, hr, g, st, hA => by
    have hW1 := hW.toArmPre
    have hc : TurnOk 16 s16 = true := by decide +kernel
    have hc1 : Std1 s16 = true := by decide +kernel
    have hsz := hW1.size
    have hcl : ps.length < 2 ^ 60 := by
      have : 1 * ps.length ≤ n * ps.length := Nat.mul_le_mul_right _ hW1.n0
      omega
    obtain ⟨⟨hdf, f, hpl⟩, hT, h26, h28, h29, h30⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .sub .W64 (.var 28) (.lit 18446744073709551488)).eval (s16.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (i + 16)) := by
      show BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 18446744073709551488) = _
      rw [h28]
      exact sub128
    have e21 : (Sym.var 21).eval (s16.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have e29 : (Sym.var 29).eval (s16.envAt k g st.data) = BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) := h29
    have e30 : (Sym.var 30).eval (s16.envAt k g st.data) = BitVec.ofNat 64 (ps.length / 16 * 16) := h30
    have hv0 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wS16.S0.mem = some (wordS16 t, u)) ∧
        (wordS16 t).eval (s16.envAt k g st.data) =
          BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wS16.S0.mem = some (wordS16 t, u)) t ht,
        srlv_ev hW hS hc hT ht hA h26⟩
    have hv1 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wS16.S1.mem = some (wordS16 t, u)) ∧
        (wordS16 t).eval (s16.envAt k g st.data) =
          BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wS16.S1.mem = some (wordS16 t, u)) t ht,
        srlv_ev hW hS hc hT ht hA h26⟩
    have hv2 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wS16.S2.mem = some (wordS16 t, u)) ∧
        (wordS16 t).eval (s16.envAt k g st.data) =
          BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wS16.S2.mem = some (wordS16 t, u)) t ht,
        srlv_ev hW hS hc hT ht hA h26⟩
    have hv3 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wS16.S3.mem = some (wordS16 t, u)) ∧
        (wordS16 t).eval (s16.envAt k g st.data) =
          BitVec.ofNat 64 (subOf ps (N - deep) (i + t)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wS16.S3.mem = some (wordS16 t, u)) t ht,
        srlv_ev hW hS hc hT ht hA h26⟩
    have e80 : (Sym.bin .mul .W64 (.var 30) (.lit 8)).eval (s16.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) := by
      rw [mul_ev (env := s16.envAt k g st.data) (n := 8) e30 rfl, Nat.mul_comm]
    have hend : (!(SBool.cmp .eq .W64 (.var 29) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))).eval
        (s16.envAt k g st.data)) = false → ps.length / 16 * 16 = i + 16 := fun h => by
      rw [eq_ev e29 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    refine At2.walk hp hA (cuts := cutsS) (jt := jtS) wS16 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
      fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 29) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))).eval
          (s16.envAt k g st.data)) = true := ht.1
      rw [eq_ev e29 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .sub .W64 (.var 28) (.lit 18446744073709551488)),
          (32, .bin .add .W64 (.var 9) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))),
          (33, .bin .add .W64 (.var 24) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488)))] s16 s16 7 wS16.S0
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv0
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        have hT1 : TurnAt m0 ps.length 16 (i + 16) (gOf [(28, .bin .sub .W64 (.var 28) (.lit 18446744073709551488)),
            (32, .bin .add .W64 (.var 9) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))),
            (33, .bin .add .W64 (.var 24) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488)))]
            (s16.envAt k g st.data)) :=
          turnAt_of (by omega) (by rw [← h9, ← e28]; rfl) (by rw [← e28]; rfl)
        refine runS16 hp hW hS r (i + 16) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := s16) hpc
          hok (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT1, h26,
            e28, h29, h30⟩)
        exact e28
    · have heq := hend ht.2.1
      have he : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (s16.envAt k g st.data) = true := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_true_eq] at he
      have hok : edgeOk2 [] s16 (sd 307) 7 wS16.S1 [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv1
      rw [← heq, ← he] at hpl1
      exact .done _ ⟨307, .inr ⟨rfl, by omega⟩, _, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := sd 307) hpc hok
        (by decide +kernel) (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel)
        ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩
    · have heq := hend ht.2.2.1
      have hne : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (s16.envAt k g st.data) = false := ht.2.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .var 30), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] s16 s1 7 wS16.S2
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv2
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 1 (ps.length / 16 * 16) (gOf [(28, .var 30),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (s16.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine runS1 hp hW hS (ps.length - ps.length / 16 * 16 - 1) (ps.length / 16 * 16) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := s1) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT1, h26,
            h30⟩)
      exact e80
    · have heq := hend ht.2.2.1
      have h12 := test12 (env := s16.envAt k g st.data) h21 ht.1
      have hok : edgeOk2 [(28, .var 30), (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] s16 s4 7 wS16.S3
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leafF hW1 hS (sub_lt hW) (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel)
        hv3
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 4 (ps.length / 16 * 16) (gOf [(28, .var 30),
          (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (s16.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine runS4 hp hW hS ((ps.length / 4 * 4 - ps.length / 16 * 16 - 4) / 4) (ps.length / 16 * 16) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := s4) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT1, h26,
            h30, ?_⟩)
      · exact e80
      · show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846972) (g 21) = _
        rw [h21]
        exact and4 hcl

/-! ## From the entry -/

/-- `sm`, as the call of `malloc` gives it. -/
def sm0 : Cut2 := { sm with aliases := [] }

sym_walk wCs := run code jtS cutsS (argR 101).i (argR 101).S

/-- **From the entry to the `malloc` of the numbers.** -/
theorem cs_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) sm0
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixN N start deep maxG nl n ps.length) 24
        (8 * ps.length)) g st (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hS : 608 ≤ S := by omega
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  obtain ⟨g, h20, hA⟩ := argR_at (k := k) hW1 hS (.inr rfl)
  have hc : Std1 (argR 101) = true := by decide +kernel
  have hstd := std7 hW1 hS hA hc rfl
  have hcl := hW1.cnt_lt
  have hp0 := hW1.ps0
  have b2 : ((argR 101).envAt k g m0).base 2 = reg m0 .rsi := Env.base_eq (n := 48) (region1_eq hA hc (by decide))
  have b3 : ((argR 101).envAt k g m0).base 3 = reg m0 .rdx := Env.base_eq (n := 72) (region1_eq hA hc (by decide))
  have b6 : ((argR 101).envAt k g m0).base 6 = off (rspOf m0) 8 := Env.base_eq (n := 8) (region1_eq hA hc (by decide))
  have l0 : (Sym.load 3 0 8).eval ((argR 101).envAt k g m0) = BitVec.ofNat 64 2 :=
    load_usize b3 (by rw [off, BitVec.add_zero]; exact hW.tag)
  have l8 : (Sym.load 3 8 8).eval ((argR 101).envAt k g m0) = BitVec.ofNat 64 N := load_usize b3 hW1.cwN
  have l40 : (Sym.load 2 40 8).eval ((argR 101).envAt k g m0) = BitVec.ofNat 64 N := load_usize b2 hW1.dim
  have l32 : (Sym.load 3 32 8).eval ((argR 101).envAt k g m0) = BitVec.ofNat 64 deep := load_usize b3 hW.deepAt
  have l6 : (Sym.load 6 0 8).eval ((argR 101).envAt k g m0) = BitVec.ofNat 64 ps.length :=
    ProverX64V3Clmul.Trace.eval_load (by rw [b6, BitVec.add_zero]; exact hW1.cnt)
  refine At2.walk hp hA (cuts := cutsS) (jt := jtS) wCs ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, trivial⟩
  · have h : (!(SBool.cmp .eq .W64 (.load 3 8 8) (.load 2 40 8)).eval ((argR 101).envAt k g m0)) = true := hc1.1
    rw [eq_ev l8 l40 hW1.cwN.1 hW1.cwN.1] at h
    simp at h
  · have h := (zero_test (.load 3 0 8) hc1.1).mp rfl
    rw [l0] at h
    exact absurd h (by decide)
  · have h := (zero_test (.load 6 0 8) hc1.1).mp rfl
    rw [l6] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have hdi : (reg st1.data .rdi).toNat = 8 * ps.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .mul .W64 (.load 6 0 8) (.lit 8)) rfl,
        mul_ev (env := (argR 101).envAt k g m0) (n := 8) l6 rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mul_comm]
    refine Eventually.mono (malloc_call_of_rt (fun _ h => h) (fun _ h => .inl (.inl h)) (fun _ h => .inl h)
      (B := sm0) hC hSr hmal hA hstd (by decide +kernel) (by decide) hm hpc rfl rfl hdi
      (σs := [(21, .load 6 0 8), (22, .load 3 16 8), (23, .bin .sub .W64 (.load 2 40 8) (.load 3 32 8)),
        (25, .load 3 32 8), (36, .load 2 40 8), (38, .load 3 24 8), (39, .load 3 40 8), (40, .load 3 48 8)])
      (j := 24) (p := 7) (lim := [(0, 0, 608)]) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide)
      (fix' := (20, off (rspOf m0) 8) :: fixN N start deep maxG nl n ps.length) (fun p hp d => ?_) (by omega)
      (ProverAsm.Runtime.CallRule.of hW1.al hW1.df))
      fun st2 h => ⟨_, h⟩
    simp only [fixN, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h20
    · exact l6
    · exact load_usize b3 hW1.cwn
    · exact sub_ev l40 l32 hW.deep_le
    · exact l32
    · exact l40
    · exact load_usize b3 hW.startAt
    · exact load_usize b3 hW.maxAt
    · exact load_usize b3 hW.lanesAt
  · have h : (!(low .W32 ((Sym.load 3 0 8).eval ((argR 101).envAt k g m0)) == low .W32 (BitVec.ofNat 64 1))) =
        false := hc1.1
    rw [l0] at h
    exact absurd h (by decide)

sym_walk wSm := run code jtS cutsS sm.i sm.S

/-- **From that `malloc` to the end of the loops**: a null block ends at `handle_error`. -/
theorem sm_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA0 : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) sm0
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixN N start deep maxG nl n ps.length) 24
        (8 * ps.length)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ FilledS k rt S σ0 m0 N start deep maxG nl n ps st') st := by
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  have hsz := hW1.size
  have hcl : ps.length < 2 ^ 60 := by
    have : 1 * ps.length ≤ n * ps.length := Nat.mul_le_mul_right _ hW1.n0
    omega
  have hp0 := hW1.ps0
  have hN := hW.N_le
  obtain ⟨g, hA⟩ : ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) sm
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixN N start deep maxG nl n ps.length) 24
        (8 * ps.length)) g st (rtRel σ0.own) := by
    refine ⟨_, hA0.next (B := sm) hA0.m hA0.pc (σ := []) (p := 7) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr) hA0.p⟩
    obtain rfl := List.mem_singleton.mp hq
    show g 17 + BitVec.ofInt 64 616 = g 20 + BitVec.ofInt 64 0
    rw [base17 hA0, hA0.p.2.2.1 (20, off (rspOf m0) 8) List.mem_cons_self,
      show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
    exact (BitVec.add_zero _).symm
  have hc : Std1 sm = true := by decide +kernel
  have hstd := std7 hW1 hS hA hc rfl
  obtain ⟨hdf, -, f', σ, hrt, -, hcase⟩ := hA.p
  have f : ∀ p ∈ fixN N start deep maxG nl n ps.length, g p.1 = p.2 := fun p hp => f' p (List.mem_cons_of_mem _ hp)
  have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
  have h23 : g 23 = BitVec.ofNat 64 (N - deep) := f (23, BitVec.ofNat 64 (N - deep)) (by simp [fixN])
  have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
  have e21 : (Sym.var 21).eval (sm.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
  have h26 : (Sym.bin .and .W32 (.var 23) (.lit 63)).eval (sm.envAt k g st.data) = BitVec.ofNat 64 (N - deep) := by
    show BinOp.apply .and .W32 (g 23) (BitVec.ofNat 64 63) = _
    rw [h23]
    exact and63 (by omega)
  have hpl : g 24 ≠ 0 → ∀ {Sy : SState} {st1 : MachineState}, Match (sm.envAt k g st.data) Sy st1.data →
      writesWithin Sy [] = true → PlacesF rt σ0 m0 ps.length (subOf ps (N - deep)) 0 (g 24) st1.data :=
    fun h0 Sy st1 hm hw => by
      obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
      exact ⟨⟨h0, h8, σ, rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt
        fun r hr b z hb => (no8 rfl (by omega) hb).elim, hl, hnb.kept (hm.kept_ro hA.wf)⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hnz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)).eval (sm.envAt k g st.data) = false →
      g 24 ≠ 0 := fun h h0 => by
    have := (zero_test (.var 24) h).mpr h0
    cases this
  have hno : ∀ r, 8 ≤ r → ∀ b z, (sm.regions g)[r]? = some (b, z) →
      ∀ j < z, σ0.own (b + BitVec.ofNat 64 j) ∨ Unm m0 (b + BitVec.ofNat 64 j) :=
    fun r hr b z hb => (no8 rfl (by omega) hb).elim
  refine At2.walk hp hA (cuts := cutsS) (jt := jtS) wSm ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
    fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.of_raw hpc.1 (by
      rw [show reg st1.data .rdi = 8#64 from hm.regs .rdi (.lit 8) rfl]
      decide) (ProverAsm.Runtime.cause_of_null hcase ((zero_test (.var 24) hc.1).mp rfl))))
  · have h16 : (!(SBool.cmp .ult .W64 (.var 21) (.lit 16)).eval (sm.envAt k g st.data)) = true := ht.1
    rw [ult_ev (n := 16) e21 rfl (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h16
    have hok : edgeOk2 [(26, .bin .and .W32 (.var 23) (.lit 63)), (28, .lit 0),
        (29, .bin .and .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 18446744073709551488)),
        (30, .bin .and .W64 (.lit 1152921504606846960) (.var 21)), (32, .var 9), (33, .var 24)]
        sm s16 7 wSm.S1 [] = true := by decide +kernel
    have hpl1 := hpl (hnz ht.2.2.1) hm (edgeOk2_within hok)
    have hT : TurnAt m0 ps.length 16 0 (gOf [(26, .bin .and .W32 (.var 23) (.lit 63)), (28, .lit 0),
        (29, .bin .and .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 18446744073709551488)),
        (30, .bin .and .W64 (.lit 1152921504606846960) (.var 21)), (32, .var 9), (33, .var 24)]
        (sm.envAt k g st.data)) :=
      ⟨by omega, h9.trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
    refine Eventually.mono (runS16 hp hW hS ((ps.length / 16 * 16 - 16) / 16) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := s16) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT, h26, rfl,
          ?_, ?_⟩)) fun _ h => .inr h
    · show BinOp.apply .and .W64 ((Sym.bin .mul .W64 (.var 21) (.lit 8)).eval (sm.envAt k g st.data))
        (BitVec.ofNat 64 18446744073709551488) = _
      rw [mul_ev (env := sm.envAt k g st.data) (n := 8) e21 rfl]
      exact and128 hcl
    · show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846960) (g 21) = _
      rw [h21]
      exact and16 hcl
  · have h4 : (!(SBool.cmp .ult .W64 (.var 21) (.lit 4)).eval (sm.envAt k g st.data)) = true := ht.2.1
    rw [ult_ev (n := 4) e21 rfl (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h4
    have hok : edgeOk2 [(26, .bin .and .W32 (.var 23) (.lit 63)), (28, .lit 0),
        (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)), (32, .var 9), (33, .var 24)] sm s4 7 wSm.S2 [] =
        true := by decide +kernel
    have hpl1 := hpl (hnz ht.2.2.1) hm (edgeOk2_within hok)
    have hT : TurnAt m0 ps.length 4 0 (gOf [(26, .bin .and .W32 (.var 23) (.lit 63)), (28, .lit 0),
        (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)), (32, .var 9), (33, .var 24)]
        (sm.envAt k g st.data)) :=
      ⟨by omega, h9.trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
    refine Eventually.mono (runS4 hp hW hS ((ps.length / 4 * 4 - 4) / 4) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := s4) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT, h26, rfl,
          ?_⟩)) fun _ h => .inr h
    show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846972) (g 21) = _
    rw [h21]
    exact and4 hcl
  · have hok : edgeOk2 [(26, .bin .and .W32 (.var 23) (.lit 63)), (28, .lit 0), (32, .var 9), (33, .var 24)] sm s1 7
        wSm.S3 [] = true := by decide +kernel
    have hpl1 := hpl (hnz ht.2.1) hm (edgeOk2_within hok)
    have hT : TurnAt m0 ps.length 1 0 (gOf [(26, .bin .and .W32 (.var 23) (.lit 63)), (28, .lit 0), (32, .var 9),
        (33, .var 24)] (sm.envAt k g st.data)) :=
      ⟨by omega, h9.trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
    exact Eventually.mono (runS1 hp hW hS (ps.length - 1) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := s1) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun j hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩, hT, h26, rfl⟩))
      fun _ h => .inr h

/-- **From the entry to the numbers of the sub-blocks.** -/
theorem subs_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) :
    Eventually (step1 Host.exe) (fun st => AllocAbort st ∨ FilledS k rt S σ0 m0 N start deep maxG nl n ps st)
      ⟨m0, Host.addrOf k⟩ :=
  Eventually.bind (cs_step hp hmal hSr hW) fun _ ⟨_, h⟩ => sm_step hp hW (by omega) h

end

#guard_axioms subs_run

end

end ProverAsm.Commit.X64.Rows
