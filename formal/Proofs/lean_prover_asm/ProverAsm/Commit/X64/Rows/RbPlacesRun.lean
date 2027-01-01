module

public import ProverAsm.Commit.X64.Rows.PlacesRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Commit.X64.Rows.RbPlacesCuts
public meta import ProverAsm.Commit.X64.Rows.RbPlacesCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `additive_ntt_f64::rows`, tag 2: the loops over the places (848, 872, 1808)

The loops of `PlacesRun` at the directives of tag 2. `Old` names the two blocks that are live at 756.
-/

namespace ProverAsm.Commit.X64.Rows.Tag2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- What 756 has and the code keeps: the address of the sub-blocks, that of the rows built, the number of their words, and the
address of `IN_TASK`'s byte. -/
structure Old where
  sub : BitVec 64
  built : BitVec 64
  tot : Nat
  it : BitVec 64

/-- The ghosts that the captures fix. -/
def fixB (N deep n : Nat) (X : Old) (cnt : Nat) : List (Nat × BitVec 64) :=
  [(21, BitVec.ofNat 64 cnt), (22, BitVec.ofNat 64 n), (23, BitVec.ofNat 64 (N - deep)), (25, BitVec.ofNat 64 deep),
    (26, BitVec.ofNat 64 (N - deep)), (36, BitVec.ofNat 64 N), (37, BitVec.ofNat 64 (n * 2 ^ (N - deep))),
    (70, X.sub), (71, X.built), (72, BitVec.ofNat 64 X.tot), (73, X.it)]

section
variable [Host]

/-- **With the captures on the frame**, and `i` places filled. -/
def Cap (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (X : Old) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∀ p ∈ fixB N deep n X ps.length, g p.1 = p.2) ∧ PlacesAt rt σ0 m0 ps (N - deep) i (g 24) d

/-- At the head of the loop of 16 words. -/
def At16 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (X : Old) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cap rt σ0 m0 N deep n X ps i g d ∧ TurnAt m0 ps.length 16 i g ∧ g 27 = maskN (N - deep) ∧
    g 31 = ~~~maskN (N - deep) ∧ g 28 = BitVec.ofNat 64 (8 * i) ∧
    g 29 = BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) ∧ g 30 = BitVec.ofNat 64 (ps.length / 16 * 16)

/-- At the head of the loop of 4 words. -/
def At4 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (X : Old) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cap rt σ0 m0 N deep n X ps i g d ∧ TurnAt m0 ps.length 4 i g ∧ g 27 = maskN (N - deep) ∧
    g 28 = BitVec.ofNat 64 i ∧ g 30 = BitVec.ofNat 64 (ps.length / 4 * 4)

/-- At the head of the loop of one word. -/
def At1 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (X : Old) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cap rt σ0 m0 N deep n X ps i g d ∧ TurnAt m0 ps.length 1 i g ∧ g 27 = maskN (N - deep) ∧ g 28 = BitVec.ofNat 64 i

end


section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {X : Old} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}


/-- The goal of the loops: all the places are filled. -/
abbrev Filled1 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (X : Old) (ps : List Nat)
    (st : MachineState) : Prop :=
  ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pd (Cap rt σ0 m0 N deep n X ps ps.length) g st (rtRel σ0.own)

omit [Host] in
theorem fixB_of {cnt : Nat} {g g' : Nat → BitVec 64} (h : ∀ p ∈ fixB N deep n X cnt, g p.1 = p.2)
    (h1 : g' 21 = g 21) (h2 : g' 22 = g 22) (h3 : g' 23 = g 23) (h4 : g' 25 = g 25) (h5 : g' 26 = g 26)
    (h6 : g' 36 = g 36) (h7 : g' 37 = g 37) (h8 : g' 70 = g 70)
    (h9 : g' 71 = g 71) (h10 : g' 72 = g 72) (h11 : g' 73 = g 73) : ∀ p ∈ fixB N deep n X cnt, g' p.1 = p.2 := fun p hp => by
  have := h p hp
  simp only [fixB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1.trans this
  · exact h2.trans this
  · exact h3.trans this
  · exact h4.trans this
  · exact h5.trans this
  · exact h6.trans this
  · exact h7.trans this
  · exact h8.trans this
  · exact h9.trans this
  · exact h10.trans this
  · exact h11.trans this

sym_walk wP1 := run code jtP cutsP p1.i p1.S

/-- **One word a turn**, to the end. -/
theorem run1 (hp : Placed code k) (hW1 : ArmPre rt S σ0 N n ps xs w m0) (hN : N ≤ 63) (hS : 608 ≤ S) :
    ∀ r i, i + r + 1 = ps.length → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) p1 (At1 rt σ0 m0 N deep n X ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Filled1 k rt S σ0 m0 N deep n X ps) st
  | r, i, hr, g, st, hA => by
    have hc : TurnOk 1 p1 = true := by decide +kernel
    have hc1 : Std1 p1 = true := by decide +kernel
    have hcl := hW1.cnt_lt
    obtain ⟨⟨hdf, f, hpl⟩, hT, h27, h28⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixB])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (p1.envAt k g st.data) = BitVec.ofNat 64 (i + 1) :=
      add_ev (env := p1.envAt k g st.data) (a := .var 28) (b := .lit 1) (m := i) (n := 1) h28 rfl
    have e21 : (Sym.var 21).eval (p1.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have hv : ∀ t < 1, (∀ u < 8, findWrite 8 (8 * t + u) wP1.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8)).eval (p1.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 1, ∀ u < 8, findWrite 8 (8 * t + u) wP1.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) t ht,
        word_ev hW1 hS hc hT ht (by omega) hA (not_ev h27)⟩
    refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wP1 ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (p1.envAt k g st.data)) =
          true := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)))] p1 p1 7 wP1.S0
          [(0, 0, 608), (8, 0, 8)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      have e8 : (Sym.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)).eval (p1.envAt k g st.data) =
          BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [mul_ev (env := p1.envAt k g st.data) (n := 8) e28 rfl, Nat.mul_comm]
      have hT1 : TurnAt m0 ps.length 1 (i + 1) (gOf [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)))]
          (p1.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e8]; rfl) (by rw [← e8]; rfl)
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        refine run1 hp hW1 hN hS r (i + 1) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p1) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, e28⟩)
        exact e8
    · have heq : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (p1.envAt k g st.data)) =
          false := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
      have hok : edgeOk2 [] p1 pd 7 wP1.S0 [(0, 0, 608), (8, 0, 8)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      rw [← heq] at hpl1
      exact .done _ ⟨_, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := pd) hpc hok (by decide +kernel)
        (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩

sym_walk wP4 := run code jtP cutsP p4.i p4.S

/-- **4 words a turn**, then one a turn. -/
theorem run4 (hp : Placed code k) (hW1 : ArmPre rt S σ0 N n ps xs w m0) (hN : N ≤ 63) (hS : 608 ≤ S) :
    ∀ r i, i + 4 * r + 4 = ps.length / 4 * 4 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) p4 (At4 rt σ0 m0 N deep n X ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Filled1 k rt S σ0 m0 N deep n X ps) st
  | r, i, hr, g, st, hA => by
    have hc : TurnOk 4 p4 = true := by decide +kernel
    have hc1 : Std1 p4 = true := by decide +kernel
    have hcl := hW1.cnt_lt
    obtain ⟨⟨hdf, f, hpl⟩, hT, h27, h28, h30⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixB])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .add .W64 (.lit 4) (.var 28)).eval (p4.envAt k g st.data) = BitVec.ofNat 64 (4 + i) :=
      add_ev (env := p4.envAt k g st.data) (a := .lit 4) (b := .var 28) (m := 4) (n := i) rfl h28
    rw [Nat.add_comm] at e28
    have e21 : (Sym.var 21).eval (p4.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have e30 : (Sym.var 30).eval (p4.envAt k g st.data) = BitVec.ofNat 64 (ps.length / 4 * 4) := h30
    have hv : ∀ t < 4, (∀ u < 8, findWrite 8 (8 * t + u) wP4.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8)).eval (p4.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 4, ∀ u < 8, findWrite 8 (8 * t + u) wP4.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) t ht,
        word_ev hW1 hS hc hT ht (by omega) hA (not_ev h27)⟩
    have hv1 : ∀ t < 4, (∀ u < 8, findWrite 8 (8 * t + u) wP4.S1.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8)).eval (p4.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 4, ∀ u < 8, findWrite 8 (8 * t + u) wP4.S1.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have e8 : (Sym.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)).eval (p4.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (i + 4)) := by
      rw [mul_ev (env := p4.envAt k g st.data) (n := 8) e28 rfl, Nat.mul_comm]
    have e80 : (Sym.bin .mul .W64 (.var 30) (.lit 8)).eval (p4.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (ps.length / 4 * 4)) := by
      rw [mul_ev (env := p4.envAt k g st.data) (n := 8) e30 rfl, Nat.mul_comm]
    refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wP4 ⟨trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (p4.envAt k g st.data)) =
          true := ht.1
      rw [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .add .W64 (.lit 4) (.var 28)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)))] p4 p4 7 wP4.S0
          [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        have hT1 : TurnAt m0 ps.length 4 (i + 4) (gOf [(28, .bin .add .W64 (.lit 4) (.var 28)),
            (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8))),
            (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)))]
            (p4.envAt k g st.data)) :=
          turnAt_of (by omega) (by rw [← h9, ← e8]; rfl) (by rw [← e8]; rfl)
        refine run4 hp hW1 hN hS r (i + 4) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p4) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, e28, h30⟩)
        exact e8
    · have heq : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (p4.envAt k g st.data)) =
          false := ht.2.1
      rw [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
      have hne : (!(SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p4.envAt k g st.data)) = true := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .var 30), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] p4 p1 7 wP4.S1
          [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv1
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 1 (ps.length / 4 * 4) (gOf [(28, .var 30),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (p4.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine run1 hp hW1 hN hS (ps.length - ps.length / 4 * 4 - 1) (ps.length / 4 * 4) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p1) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h30⟩)
      exact e80
    · have heq : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (p4.envAt k g st.data)) =
          false := ht.2.1
      rw [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
      have he : (!(SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p4.envAt k g st.data)) = false := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at he
      have hok : edgeOk2 [] p4 pd 7 wP4.S1 [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv1
      rw [← heq, ← he] at hpl1
      exact .done _ ⟨_, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := pd) hpc hok (by decide +kernel)
        (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩

sym_walk wP16 := run code jtP cutsP p16.i p16.S

/-- **16 words a turn**, then the rest. -/
theorem run16 (hp : Placed code k) (hW1 : ArmPre rt S σ0 N n ps xs w m0) (hN : N ≤ 63) (hS : 608 ≤ S) :
    ∀ r i, i + 16 * r + 16 = ps.length / 16 * 16 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) p16 (At16 rt σ0 m0 N deep n X ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Filled1 k rt S σ0 m0 N deep n X ps) st
  | r, i, hr, g, st, hA => by
    have hc : TurnOk 16 p16 = true := by decide +kernel
    have hc1 : Std1 p16 = true := by decide +kernel
    have hsz := hW1.size
    have hn0 := hW1.n0
    have hcl : ps.length < 2 ^ 60 := by
      have : 1 * ps.length ≤ n * ps.length := Nat.mul_le_mul_right _ hn0
      omega
    obtain ⟨⟨hdf, f, hpl⟩, hT, h27, h31, h28, h29, h30⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixB])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .sub .W64 (.var 28) (.lit 18446744073709551488)).eval (p16.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (i + 16)) := by
      show BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 18446744073709551488) = _
      rw [h28]
      exact sub128
    have e21 : (Sym.var 21).eval (p16.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have e29 : (Sym.var 29).eval (p16.envAt k g st.data) = BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) := h29
    have e30 : (Sym.var 30).eval (p16.envAt k g st.data) = BitVec.ofNat 64 (ps.length / 16 * 16) := h30
    have hv : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S0.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S0.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht,
        word_ev hW1 hS hc hT ht (by omega) hA h31⟩
    have hv1 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S1.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S1.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have hv2 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S2.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S2.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have hv3 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S3.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S3.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have e80 : (Sym.bin .mul .W64 (.var 30) (.lit 8)).eval (p16.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) := by
      rw [mul_ev (env := p16.envAt k g st.data) (n := 8) e30 rfl, Nat.mul_comm]
    have hend : (!(SBool.cmp .eq .W64 (.var 29) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))).eval
        (p16.envAt k g st.data)) = false → ps.length / 16 * 16 = i + 16 := fun h => by
      rw [eq_ev e29 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wP16 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
      fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 29) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))).eval
          (p16.envAt k g st.data)) = true := ht.1
      rw [eq_ev e29 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .sub .W64 (.var 28) (.lit 18446744073709551488)),
          (32, .bin .add .W64 (.var 9) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))),
          (33, .bin .add .W64 (.var 24) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488)))] p16 p16 7 wP16.S0
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        have hT1 : TurnAt m0 ps.length 16 (i + 16) (gOf [(28, .bin .sub .W64 (.var 28) (.lit 18446744073709551488)),
            (32, .bin .add .W64 (.var 9) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))),
            (33, .bin .add .W64 (.var 24) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488)))]
            (p16.envAt k g st.data)) :=
          turnAt_of (by omega) (by rw [← h9, ← e28]; rfl) (by rw [← e28]; rfl)
        refine run16 hp hW1 hN hS r (i + 16) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p16) hpc
          hok (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h31, e28, h29, h30⟩)
        exact e28
    · have heq := hend ht.2.1
      have he : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p16.envAt k g st.data) = true := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_true_eq] at he
      have hok : edgeOk2 [] p16 pd 7 wP16.S1 [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv1
      rw [← heq, ← he] at hpl1
      exact .done _ ⟨_, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := pd) hpc hok (by decide +kernel)
        (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩
    · have heq := hend ht.2.2.1
      have hne : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p16.envAt k g st.data) = false := ht.2.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .var 30), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] p16 p1 7 wP16.S2
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv2
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 1 (ps.length / 16 * 16) (gOf [(28, .var 30),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (p16.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine run1 hp hW1 hN hS (ps.length - ps.length / 16 * 16 - 1) (ps.length / 16 * 16) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p1) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h30⟩)
      exact e80
    · have heq := hend ht.2.2.1
      have h12 := test12 (env := p16.envAt k g st.data) h21 ht.1
      have hok : edgeOk2 [(28, .var 30), (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] p16 p4 7 wP16.S3
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv3
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 4 (ps.length / 16 * 16) (gOf [(28, .var 30),
          (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (p16.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine run4 hp hW1 hN hS ((ps.length / 4 * 4 - ps.length / 16 * 16 - 4) / 4) (ps.length / 16 * 16) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p4) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h30, ?_⟩)
      · exact e80
      · show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846972) (g 21) = _
        rw [h21]
        exact and4 hcl

end

end

end ProverAsm.Commit.X64.Rows.Tag2
