module

public import ProverAsm.Whir.X64.PcsOpen.Start
import all ProverAsm.Whir.X64.PcsOpen.Edges

/-!
# `pcs::open`: the entry of `WHIR_QUERIES`

`start_step`: from the entry to cut 45, where RBP is the address of the counts' array and `208(%rsp)` its length. The
code has only written its frame, and the call holds no block.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (word_of_usizeAt usizeAt_of_wordAt bytes_of_usizeAt UsizeAt.of_eq)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- The counts' array that the code reads: its label and its counts. -/
abbrev slotOf (a : PcsOpenArgs) : Label × List Nat := querySlot (slotIdx a.μ a.ρ)

/-- The ghosts of the configuration. -/
structure Cfg [Kraken.Labels] (a : PcsOpenArgs) (g : Nat → BitVec 64) : Prop where
  mu : g 21 = BitVec.ofNat 64 a.μ
  rho : g 22 = BitVec.ofNat 64 a.ρ
  arr : g 23 = addrOf (slotOf a).1
  cnt : g 24 = BitVec.ofNat 64 (slotOf a).2.length

theorem add64 (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by
  show ext .W64 (low .W64 x + low .W64 y) = _
  rw [ext64, low64, low64]

theorem add_rot (x q y z : BitVec 64) : x + (q + y) + z = q + (x + y + z) := by ac_rfl

/-- RCX and RAX at 42. -/
theorem rcx42 : rv w0.S5 .rcx = .bin .add .W64 (.lit 18446744073709551376)
    (.bin .add .W64 (.label queriesTableLabel) (.bin .mul .W64 (.load 1 232 8) (.lit 240))) := by decide +kernel

theorem rax42 : rv w0.S5 .rax =
    .bin .shl .W64 (.bin .add .W64 (.load 1 224 8) (.lit 18446744073709551600)) (.lit 4) := by decide +kernel

theorem frame0 : writesWithin w0.S5 [dF] = true := by decide +kernel

theorem frame42 : writesWithin w42.S0 [dF] = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat}

/-- The address of the table's entry. -/
def slotAddr [Kraken.Labels] (a : PcsOpenArgs) : BitVec 64 := off (addrOf queriesTableLabel) (16 * slotIdx a.μ a.ρ)

/-- Memory that the code has only changed in its frame. -/
def OnlyFrame (S : Nat) (m0 d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (scratchRet m0 S) ∧ Kept m0.dmem d.dmem ∧ d.df = false

/-- The facts at 42. -/
def P42 (S : Nat) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ j < 21, g j = g0 m0 j) ∧ g 21 = BitVec.ofNat 64 a.μ ∧ g 22 = BitVec.ofNat 64 a.ρ ∧ g 32 = slotAddr a ∧ OnlyFrame S
      m0 d

/-- The facts at 45 before the body's cuts. -/
def P45 (S : Nat) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ j < 21, g j = g0 m0 j) ∧ Cfg a g ∧ OnlyFrame S m0 d

/-- A byte of the table's entry: in the table, off the stack. -/
theorem slot_byte (hE : Entry rt S σ0 a m0) {i : Nat} (hi : i < 16) :
    slotAddr a + BitVec.ofNat 64 i = queriesRegion.1 + BitVec.ofNat 64 (16 * slotIdx a.μ a.ρ + i) ∧
      16 * slotIdx a.μ a.ρ + i < queriesRegion.2 := by
  refine ⟨by unfold slotAddr off queriesRegion; rw [BitVec.add_assoc, ← BitVec.ofNat_add], ?_⟩
  have := slotIdx_lt hE.adm
  show _ < 16 * queriesSlots.length
  omega

theorem slot_facts (hE : Entry rt S σ0 a m0) : NoWrap (slotAddr a) 16 ∧ Mapped m0.dmem (slotAddr a) 16 ∧
    OffStack m0 S (slotAddr a) 16 ∧ ∀ i < 16, ¬scratchRet m0 S (slotAddr a + BitVec.ofNat 64 i) := by
  have hlt := slotIdx_lt hE.adm
  obtain ⟨h1, h2⟩ := hE.qo
  have hst := stk hE
  have hN : (slotAddr a).toNat = queriesRegion.1.toNat + 16 * slotIdx a.μ a.ρ := by
    unfold NoWrap queriesRegion at h1
    unfold slotAddr off queriesRegion
    simp only at h1 ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
  have h1' : queriesRegion.1.toNat + 16 * queriesSlots.length ≤ 2 ^ 64 := h1
  have h2' : queriesRegion.1.toNat + 16 * queriesSlots.length ≤ (rspOf m0 - BitVec.ofNat 64 S).toNat ∨
      (rspOf m0 - BitVec.ofNat 64 S).toNat + (S + 8) ≤ queriesRegion.1.toNat := h2
  have hnw : NoWrap (slotAddr a) 16 := by
    show _ + 16 ≤ _
    omega
  have hap : Apart (slotAddr a) 16 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold Apart
    omega
  refine ⟨hnw, fun i hi => ?_, ⟨hnw, hap⟩, fun i hi hq => ?_⟩
  · have hq := hE.qs _ hlt
    by_cases h : i < 8
    · exact hq.1.1 i h
    · have := hq.2.1 (i - 8) (by omega)
      rwa [show off (addrOf queriesTableLabel) (16 * slotIdx a.μ a.ρ + 8) + BitVec.ofNat 64 (i - 8) =
        slotAddr a + BitVec.ofNat 64 i by
          unfold slotAddr off
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          congr 2
          omega] at this
  · refine not_both_of_apart hap hnw (?_ : NoWrap _ _) (inRange_lt hi) hq
    show _ + (S + 8) ≤ _
    rw [rsp_sub hE le_rfl]
    omega

/-- A leaf's writes to the frame, after writes to the frame. -/
theorem only_frame (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {g : Nat → BitVec 64} {d d' : MachineData}
    (hwf : (A.envAt k g d).WFRo) (hf : Fixed m0 336 g) (h0 : A.rs[0]? = some (17, 344)) {Sy : SState}
    (hm : Match (A.envAt k g d) Sy d') (hw : writesWithin Sy [dF] = true) (h : OnlyFrame S m0 d) : OnlyFrame S m0
        d' := by
  refine ⟨(h.1.trans (hm.sameOutside_within hwf hw)).mono fun q hq => hq.elim id fun hq => ?_,
    h.2.1.trans (hm.kept_ro hwf), hm.df.trans h.2.2⟩
  refine (range_ok (new := []) hE hS hf (lim := [dF]) (fun p hp => ?_) hq).elim id fun ⟨_, hx, _⟩ => by cases hx
  rw [List.mem_singleton.mp hp]
  exact .inl ⟨h0, by decide⟩

/-- The first six regions of a cut, at the entry's ghosts. -/
theorem low_regions (k : Nat) (hE : Entry rt S σ0 a m0) {B : Cut2} (hcB : cutOk B = true) {g : Nat → BitVec 64}
    (hg : ∀ j < 21, g j = g0 m0 j) {r : Nat} (hr : r < 6) : (B.regions g)[r]? =
      [(rspOf m0 - BitVec.ofNat 64 336, 344), (a.committed, committedBytes), (a.stackVec, 24), (gotAddr "malloc", 8),
        (gotAddr "memcpy", 8), (gotAddr "free", 8)][r]? := by
  rw [← entry_regions (k := k) (d := m0) hE]
  show _ = (entry.regions (g0 m0))[r]?
  rw [Cut.regions_get, Cut.regions_get, rs_low (cutOk_spec hcB).1 hr]
  show _ = (baseRs[r]?).map _
  interval_cases r <;> simp only [baseRs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some] <;>
    rw [hg _ (by decide)]

/-- **From the entry to 42**: the checks pass. -/
theorem to_c42 (hp : NativeRustcX64.Placed code k) (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 336 NoOut NoH c42 (P42 S a m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hE hS
  obtain ⟨i, j, hμ, hρ⟩ := admissible_iff.mp hE.adm
  have hμ1 : 16 ≤ a.μ ∧ a.μ ≤ 30 := by have := i.isLt; omega
  have hr := entry_regions (k := k) hE (d := m0)
  have hb1 : (entry.envAt k (g0 m0) m0).base 1 = a.committed := Env.base_eq (by rw [hr]; rfl)
  have hb2 : (entry.envAt k (g0 m0) m0).base 2 = a.stackVec := Env.base_eq (by rw [hr]; rfl)
  have w224 : (entry.envAt k (g0 m0) m0).load 1 224 8 = BitVec.ofNat 64 a.μ := load_usize hb1 hE.com.2.2.2.1
  have w232 : (entry.envAt k (g0 m0) m0).load 1 232 8 = BitVec.ofNat 64 a.ρ := load_usize hb1 hE.com.2.2.2.2
  obtain ⟨⟨c, -, -, h16, -⟩, -⟩ := hE.vec
  have w16 : (entry.envAt k (g0 m0) m0).load 2 16 8 = BitVec.ofNat 64 a.stack.length := load_usize hb2 h16
  have hlen : a.stack.length ≤ 2 ^ a.μ := by
    rw [hE.len, show a.μ = 6 + (a.μ - 6) by omega, Nat.pow_add, show 6 + (a.μ - 6) - 6 = a.μ - 6 by omega]
    exact Nat.mul_le_mul_right _ hE.lanes
  have c1 := mask_ok hμ1.1 hμ1.2 (Dvd.intro_left _ hE.len.symm) h16.1
  have c2 := len_ok hμ1.1 hμ1.2 hlen
  have c3 := rho_ok j
  have c4 := mu_lo i
  have c5 := mu_hi i
  rw [← hρ, ← w232] at c3
  rw [← hμ, ← w224] at c4 c5
  rw [← w224, ← w16] at c1 c2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w0 ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
      fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (laneMask ((entry.envAt k (g0 m0) m0).load 1 224 8))
        ((entry.envAt k (g0 m0) m0).load 2 16 8)) (BitVec.ofNat 64 0)) = true := hc.1
    rw [c1] at h
    exact absurd h (by decide)
  · exact absurd (c2.symm.trans hc.1) (by decide)
  · exact absurd (c3.symm.trans hc.1) (by decide)
  · exact absurd (c4.symm.trans hc.1) (by decide)
  · exact absurd (c5.symm.trans hc.1) (by decide)
  · have hσ : σ42.all (fun q => decide (21 ≤ q.1)) = true := by decide
    have hlow : ∀ j < 21, gOf σ42 (entry.envAt k (g0 m0) m0) j = g0 m0 j := fun j hj => gOf_low hσ hj
    have h32 : gOf σ42 (entry.envAt k (g0 m0) m0) 32 = slotAddr a := by
      show (mkAdd64 (rv w0.S5 .rcx) (rv w0.S5 .rax)).eval (entry.envAt k (g0 m0) m0) = _
      rw [eval_mkAdd64, rcx42, rax42]
      show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551376)
          (BinOp.add.apply .W64 (addrOf queriesTableLabel)
            (BinOp.mul.apply .W64 ((entry.envAt k (g0 m0) m0).load 1 232 8) (BitVec.ofNat 64 240))) +
        BinOp.shl.apply .W64 (BinOp.add.apply .W64 ((entry.envAt k (g0 m0) m0).load 1 224 8)
          (BitVec.ofNat 64 18446744073709551600)) (BitVec.ofNat 64 4) = _
      have hs := slot_off i j
      rw [← hμ, ← hρ] at hs
      rw [w224, w232, add64 (BitVec.ofNat 64 18446744073709551376), add64 (addrOf queriesTableLabel)]
      unfold slotAddr off
      rw [← hs]
      exact add_rot _ _ _ _
    obtain ⟨f1, f2, f3, f4⟩ := slot_facts hE
    refine .done _ ⟨_, hA.next_out (B := c42) (H' := NoH) hm hpc e42 (fun r hr6 b n hb => ?_) (fun q hq => ?_)
      (bounds_step hE hS fixed_g0 (by decide +kernel) (hlow 17 (by decide)))
      (fun q hq => hq.elim (fun hq => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) hq)) fun hq =>
          hq.elim)
      ⟨hlow, w224, w232, h32, only_frame hE hS hA.wf fixed_g0 rfl hm frame0
        ⟨SameOutside.refl _ _, Kept.refl _, hE.df⟩⟩⟩
    · have hr6' : r = 6 := by
        have := regions_lt hb
        have : r < 7 := this
        omega
      subst hr6'
      have hb' : (gOf σ42 (entry.envAt k (g0 m0) m0) 32, 16) = (b, n) := Option.some.inj hb
      rw [h32, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine ⟨f2.of_kept (hm.kept_ro hA.wf), f1, fun r2 b2 n2 hne hb2 hro => ?_, fun _ _ _ h => h, fun h => by cases h⟩
      have hr2 : r2 < 7 := regions_lt hb2
      have h0 : r2 = 0 := by
        rcases hro with h | h
        · exact absurd (by decide : 6 ∈ c42.ro) h
        · have : r2 ∉ [1, 2, 3, 4, 5, 6] := h
          clear hb2
          interval_cases r2 <;> first | rfl | exact absurd (by decide) this
      subst h0
      rw [show (c42.regions _)[0]? = _ from low_regions k hE (by decide +kernel) hlow (by decide)] at hb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact flip (frame_apart hE hS f3)
    · obtain rfl := List.mem_singleton.mp hq
      rw [eval_mkAdd64]
      show (rv w0.S5 .rcx).eval _ + (rv w0.S5 .rax).eval _ = gOf σ42 (entry.envAt k (g0 m0) m0) 32 + BitVec.ofInt 64 0
      show _ = (mkAdd64 (rv w0.S5 .rcx) (rv w0.S5 .rax)).eval _ + _
      rw [eval_mkAdd64]
      exact (BitVec.add_zero _).symm

/-- **From 42 to 45**: the array's address and length. -/
theorem to_c45 (hp : NativeRustcX64.Placed code k) (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 336 NoOut NoH c42 (P42 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 336 NoOut NoH c45 (P45 S a m0) g st) st := by
  obtain ⟨hlow, h21, h22, h32, hof⟩ := hA.p
  have hb6 : (c42.envAt k g st.data).base 6 = slotAddr a := Env.base_eq (n := 16) (by rw [← h32]; rfl)
  obtain ⟨-, -, -, f4⟩ := slot_facts hE
  have hq := hE.qs _ (slotIdx_lt hE.adm)
  have hu1 := usizeAt_of_wordAt hq.1 (BitVec.isLt _)
  have hu2 := usizeAt_of_wordAt hq.2 (by
    have := slot_length hE.adm
    have h : ∀ i : Fin 60, (querySlot i.val).2.length < 2 ^ 64 := by decide +kernel
    exact h ⟨_, slotIdx_lt hE.adm⟩)
  have u1 : UsizeAt st.data.dmem (off (slotAddr a) 0) (addrOf (slotOf a).1).toNat := by
    rw [show off (slotAddr a) 0 = slotAddr a from BitVec.add_zero _]
    exact UsizeAt.of_eq hu1 fun i hi => hof.1 _ (f4 i (by omega))
  have u2 : UsizeAt st.data.dmem (off (slotAddr a) 8) (slotOf a).2.length := by
    rw [show off (slotAddr a) 8 = off (addrOf queriesTableLabel) (16 * slotIdx a.μ a.ρ + 8) by
      unfold slotAddr off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    refine UsizeAt.of_eq hu2 fun i hi => hof.1 _ ?_
    rw [show off (addrOf queriesTableLabel) (16 * slotIdx a.μ a.ρ + 8) + BitVec.ofNat 64 i =
      slotAddr a + BitVec.ofNat 64 (8 + i) by
        unfold slotAddr off
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]]
    exact f4 _ (by omega)
  have w1 : (c42.envAt k g st.data).load 6 0 8 = addrOf (slotOf a).1 := by
    rw [load_usize hb6 u1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have w2 : (c42.envAt k g st.data).load 6 8 8 = BitVec.ofNat 64 (slotOf a).2.length := load_usize hb6 u2
  have hσ : σ45.all (fun q => decide (21 ≤ q.1)) = true := by decide
  have hlow' : ∀ j < 21, gOf σ45 (c42.envAt k g st.data) j = g j := fun j hj => gOf_low hσ hj
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w42 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_,
      trivial⟩
  exact .done _ ⟨_, hA.next_out (B := c45) (H' := NoH) hm hpc e45 (fresh2_none (by decide)) (fun q hq => by cases hq)
    (bounds_step hE hS hA.fixed (by decide +kernel) (hlow' 17 (by decide)))
    (fun q hq => hq.elim (fun hq => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) hq)) fun hq =>
        hq.elim)
    ⟨fun j hj => (hlow' j hj).trans (hlow j hj), ⟨h21, h22, w1, w2⟩,
      only_frame hE hS hA.wf hA.fixed rfl hm frame42 hof⟩⟩

/-- The facts at 45: the configuration's ghosts, and no block. -/
def Q45 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop := Cfg a g ∧ HeapAt rt S σ0 m0 [] [] [] d

/-- **Cut 45 with the body's outer memory.** -/
theorem c45_at (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 336 NoOut NoH c45 (P45 S a m0) g st) : AtC a m0 k c45 (Q45 rt S σ0 a m0) g st := by
  obtain ⟨hlow, hc, hof⟩ := hA.p
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.toRel.kept, hA.frame.mono fun q hq => ?_, fun r b n hb _ i hi hq => hq ?_,
    (fun r hr => by cases hr), hc, ⟨σ0, (Heap.init (St := scratchRet m0 S) ⟨hE.rtPre.2.1, hE.rtPre.2.2.1,
      hE.rtPre.2.2.2.2.1⟩).write (stOk hE fun _ h => no_old h) hof.1 hof.2.1 (fun _ hq => .inl hq) fun _ ht => by
          cases ht⟩, hof.2.2, List.Pairwise.nil⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact hq.elim
    · exact hq.elim
    · exact .inr (.inr (.inr hq))
  · have hr : r < 6 := regions_lt hb
    rw [low_regions k hE (by decide +kernel) hlow hr] at hb
    refine ⟨(b, n), ?_, inRange_lt hi⟩
    have := List.mem_of_getElem? hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    unfold mineRs
    rcases this with h | h | h | h | h | h <;> rw [h] <;> simp

/-- **From the entry to 45.** -/
theorem start_step (hp : NativeRustcX64.Placed code k) (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtC a m0 k c45 (Q45 rt S σ0 a m0) g st) ⟨m0, Host.addrOf k⟩ :=
  Eventually.bind (to_c42 hp hE hS) fun _ ⟨_, hA⟩ =>
    (to_c45 hp hE hS hA).mono fun _ ⟨g, hA⟩ => ⟨g, c45_at hE hA⟩

end

end

end ProverAsm.Whir.X64.PcsOpen
