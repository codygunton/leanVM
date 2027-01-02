module

public import ProverAsm.Runtime.X64.Hrk.Steps
import all ProverAsm.Runtime.X64.Hrk.Walks

/-!
# `hashmap_random_keys`: the `getrandom` loops

`Loop`: the heads of the two loops, the C library's `getrandom` and the system call. `at_head`: from a head, one call
and what the function does with its result: a return, a stop, the way to `/dev/urandom`, or a head again (`Next`) with
fewer bytes left, `GRND_INSECURE_AVAILABLE` cleared, or one retry less left. `rand_loop`: from a head the function
reaches its end, by induction on those.
-/

namespace ProverAsm.Runtime.Hrk.Main

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys (code jumpTargets)

@[expose] public section

/-- `g` is the C library's `getrandom`, which its slot holds at the entry `m0`. -/
def Found [Kraken.Labels] (m0 : MachineData) (g : BitVec 64) : Prop :=
  g ≠ 0#64 ∧ SlotBound m0 "getrandom" ∧ g = la "getrandom"

/-- **What the slot of `getrandom` held**: the function, or `0` where the C library has none. -/
def Weak [Kraken.Labels] (m0 : MachineData) (g : BitVec 64) : Prop := g ≠ 0#64 → Found m0 g

/-- **A loop's head**: before the test of the slot's word, in RCX; after it, the word not `0`; or the head of the
system call's loop, the word in R12. -/
def Loop [Host] (m0 : MachineData) (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 17) ∧ Weak m0 (reg st.data .rcx)) ∨
    (st.pc = Host.addrOf (k + 20) ∧ Found m0 (reg st.data .rcx)) ∨
      (st.pc = Host.addrOf (k + 54) ∧ Weak m0 (reg st.data .r12))

/-- `GRND_INSECURE_AVAILABLE` is `b`, a `bool`. -/
def Ins [Kraken.Labels] (m : MachineData) (b : Nat) : Prop := b ≤ 1 ∧ WordAt m.dmem (la hrkInsecure) 1 b

/-- **A head again** at `st'` in the runtime's state `σ'`, from a call that left `v` bytes to read plus the flag:
fewer of them, or as many and the call's result one std retries (`again`). -/
def Next [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k v : Nat) (again : RtState →
    MachineData → Prop) (σ' : RtState) (st' : MachineState) : Prop :=
  Loop m0 k st' ∧ Mid rt S σ0 m0 σ' st'.data ∧ Buf m0 st'.data ∧ ∃ b, Ins st'.data b ∧
    ((reg st'.data .rbx).toNat + b < v ∨ (reg st'.data .rbx).toNat + b = v ∧ again σ' st'.data)

/-- The leaves after a call, `__errno_location`'s returning to directive `c`. -/
def callLeaves (c : Nat) : List Leaf :=
  [⟨[(.cmp .ult .W64 (.reg .rbx) (.reg .rax), true),
      (.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615)), true)], w33.S0, .at 182⟩,
    ⟨[(.not (.cmp .eq .W64 (.reg .rbx) (.reg .rax)), true), (.cmp .ult .W64 (.reg .rbx) (.reg .rax), false),
      (.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615)), true)], w33.S1, .at 17⟩,
    ⟨[(.not (.cmp .eq .W64 (.reg .rbx) (.reg .rax)), false), (.cmp .ult .W64 (.reg .rbx) (.reg .rax), false),
      (.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615)), true)], w33.S2, .ret (.load 0 112 8)⟩,
    ⟨[(.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615)), false)], w33.S3, .call "__errno_location" c⟩]

/-- `errno - 1`, as the code computes it. -/
def idxS : Sym := .un .trunc .W32 (.bin .add .W64 (.load 12 0 4) (.lit 18446744073709551615))

/-- The test that `errno - 1` is above `37`. -/
def idxB : SBool := .and (.not (.cmp .ult .W32 idxS (.lit 37))) (.not (.cmp .eq .W32 idxS (.lit 37)))

/-- The leaves after `__errno_location`, the jump on `errno` at directive `j`. -/
def errLeaves (j : Nat) : List Leaf := [⟨[(idxB, true)], w36.S0, .at 168⟩, ⟨[(idxB, false)], w36.S0, .at j⟩]

/-- The jump's target, from the table `t`, region `r`. -/
def jumpT (t : Label) (r : Nat) : Sym :=
  .bin .add .W64 (.label t) (.un (.sext .W32) .W64 (.loadx r 0 (.bin .mul .W64 (.reg .rcx) (.lit 4)) 4))

end

public section

theorem c33 : run code jumpTargets [17, 182] 33 (cut 0 body [] []) = some (callLeaves 36) := w33
theorem c68 : run code jumpTargets [17, 182] 68 (cut 0 body [] []) = some (callLeaves 71) := w68
theorem e36 : run code jumpTargets [40, 168] 36 errS = some (errLeaves 40) := w36
theorem e71 : run code jumpTargets [75, 168] 71 errS = some (errLeaves 75) := w71

/-- `errno - 1` in 32 bits, for `errno` not `0`. -/
theorem idx_nat {v N : Nat} (hv : v < 2 ^ 32) (hN : N + 1 = 2 ^ 64) (h0 : v ≠ 0) :
    ((BitVec.ofNat 64 v + BitVec.ofNat 64 N).setWidth 32).toNat = v - 1 := by
  have hv' : (BitVec.ofNat 64 v).toNat = v := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ofNat_neg_one hN, BitVec.toNat_setWidth, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, hv']
    show 1 ≤ v
    omega), hv']
  show (v - 1) % 2 ^ 32 = v - 1
  omega

/-- **An `errno` that the code does not jump on**: `0`, or above `38`. -/
theorem err_big {v N : Nat} (hv : v < 2 ^ 32) (hN : N + 1 = 2 ^ 64) {c : BitVec 64}
    (hc : c = ((BitVec.ofNat 64 v + BitVec.ofNat 64 N).setWidth 32).setWidth 64)
    (h : (!(c.setWidth 32).ult ((BitVec.ofNat 64 37).setWidth 32) &&
      !(c.setWidth 32 == (BitVec.ofNat 64 37).setWidth 32)) = true) : v = 0 ∨ 38 < v := by
  by_cases h0 : v = 0
  · exact .inl h0
  refine .inr ?_
  have h1 := idx_nat hv hN h0
  have h2 : (c.setWidth 32).toNat = v - 1 := by
    rw [hc, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1]
    omega
  have h37 : ((BitVec.ofNat 64 37).setWidth 32).toNat = 37 := by decide
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true_iff).mp h
  have h3 : ¬ (c.setWidth 32).toNat < _ := of_decide_eq_false ((Bool.not_eq_true' _).mp h3)
  have h4 : c.setWidth 32 ≠ _ := beq_eq_false_iff_ne.mp ((Bool.not_eq_true' _).mp h4)
  have h5 : (c.setWidth 32).toNat ≠ 37 := fun h ↦ h4 (BitVec.eq_of_toNat_eq (h.trans h37.symm))
  omega

/-- **The index of the jump on `errno`**, `v`, when the code takes it: below `38`, and `v` less one. -/
theorem err_idx {v N : Nat} (hv : v < 2 ^ 32) (hN : N + 1 = 2 ^ 64) {c : BitVec 64}
    (hc : c = ((BitVec.ofNat 64 v + BitVec.ofNat 64 N).setWidth 32).setWidth 64)
    (h : (!(c.setWidth 32).ult ((BitVec.ofNat 64 37).setWidth 32) &&
      !(c.setWidth 32 == (BitVec.ofNat 64 37).setWidth 32)) = false) :
    c.toNat < 38 ∧ v = c.toNat + 1 := by
  have h37 : ((BitVec.ofNat 64 37).setWidth 32).toNat = 37 := by decide
  have h38 : (c.setWidth 32).toNat ≤ 37 := by
    rcases (Bool.and_eq_false_iff).mp h with h | h
    · have := of_decide_eq_true ((Bool.not_eq_false' _).mp h)
      omega
    · have := beq_iff_eq.mp ((Bool.not_eq_false' _).mp h)
      exact Nat.le_of_eq ((congrArg BitVec.toNat this).trans h37)
  by_cases h0 : v = 0
  · subst h0
    rw [ofNat_neg_one hN] at hc
    subst hc
    exact absurd h38 (by decide)
  · have h2 : c.toNat = v - 1 := by
      rw [hc, BitVec.toNat_setWidth, idx_nat hv hN h0]
      omega
    rw [BitVec.toNat_setWidth, h2] at h38
    omega

section
variable [Host] {N : MachineState → Prop} {On : MachineState → Prop} {V : Seen} {rt : Runtime} {R : Retries rt} {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {S S0 : Nat} {σ0 σ σ' : RtState} {m0 m m1 : MachineData}
  {e : BitVec 64} {k : Nat}

/-- The flag through a stretch that writes the low frame. -/
theorem Ins.low {b : Nat} (h : Ins m b) (he : Entry rt S σ0 m0) (hM : Body rt S σ0 m0 σ m)
    (hr : Run rt σ σ' (Low S m0) m m1) : Ins m1 b := by
  have hw : (la hrkInsecure, 1) ∈ hrkWrites := by simp [hrkWrites, getrandomStatics, hrkInsecure]
  have hs : ∀ i < 1, Stat (la hrkInsecure + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨_, hw, inRange_at (he.st _ hw).2.1 hi⟩
  exact ⟨h.1, hr.word h.2 (fun i hi ↦ hM.wr_own he (.inr (hs i hi))) fun i hi hl ↦
    (he.stat_ok (hs i hi)).2.2 (he.scr (low_scratch he.rt.1.1 hl))⟩

/-- **The jump on `errno`**, through the table `t`, region `r`. -/
theorem jump (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {j r : Nat} {t : Label} {tg : Nat → Label}
    {S1 : SState} (hw : run code jumpTargets [] j jumpS = some [⟨[], S1, .jmpAt (jumpT t r)⟩])
    (hmem : writesWithin S1 [(0, 0, 64)] = true) (hsp : S1.reg .rsp = some (.ptr 0 8))
    (hbp : S1.reg .rbp = some (.ptr 0 104)) (h15 : S1.reg .r15 = some (.reg .r15) ∧ S1.reg .r13 = some (.reg .r13))
    (hkeep : S1.reg .rbx = some (.reg .rbx) ∧ S1.reg .r12 = some (.reg .r12) ∧ S1.reg .r14 = some (.reg .r14))
    (ht : (la t, 152) ∈ rds) (hb : ∀ m ret, (envAt m0 m ret none).base r = la t) (hjmp : JumpAt m0.dmem t tg)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hM : Mid rt S σ0 m0 σ st.data)
    (hi : (reg st.data .rcx).toNat < 38) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Kraken.label! (tg (reg st.data .rcx).toNat) → Mid rt S σ0 m0 σ st'.data →
      Quiet σ st.data st'.data → Run rt σ σ (Low S m0) st.data st'.data → SameR st.data st'.data →
      reg st'.data .r15 = reg st.data .r15 → reg st'.data .r13 = reg st.data .r13 →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine mwalk he hS hp hM.toBody none (fun _ h ↦ nomatch h) hw 0 [(0, 0, 64)] rfl
    (by rw [List.all_cons, hmem]; rfl) hpc (body_ok hM.toBody) ⟨hi, trivial⟩ (fun _ h ↦ nomatch h)
    fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hM1, hq1⟩ := leaf_mid he hS hM h.1 hk hs hsp hbp
  refine cont st1 ?_ hM1 hq1 (run_low he hS hM.toBody hk hs).1
    ⟨h.1.regs .rbx _ hkeep.1, h.1.regs .r12 _ hkeep.2.1, h.1.regs .r14 _ hkeep.2.2⟩ (h.1.regs .r15 _ h15.1) (h.1.regs .r13 _ h15.2)
  generalize hE : envAt m0 st.data (Host.addrOf (k + 0)).toBitVec none = E at h
  have hrcx : E.regs .rcx = reg st.data .rcx := by rw [← hE]; rfl
  obtain ⟨v, hv, hsum⟩ := hjmp _ hi
  have hwv : WordAt st.data.dmem (la t + BitVec.ofNat 64 (4 * (reg st.data .rcx).toNat)) 4 v.toNat :=
    run_word he hM.run ht (by simp only; omega) hv
  have hidx : ((Sym.bin .mul .W64 (.reg .rcx) (.lit 4)).eval E).toNat = 4 * (reg st.data .rcx).toNat := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hrcx, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hld : (Sym.loadx r 0 (.bin .mul .W64 (.reg .rcx) (.lit 4)) 4).eval E = BitVec.ofNat 64 v.toNat := by
    have h1 : (Sym.loadx r 0 (.bin .mul .W64 (.reg .rcx) (.lit 4)) 4).eval E =
        E.load r (0 + ((Sym.bin .mul .W64 (.reg .rcx) (.lit 4)).eval E).toNat) 4 := by simp only [Sym.eval]
    rw [h1, hidx, Nat.zero_add]
    subst hE
    exact load_word (by rw [hb]) hwv
  have hsx : (Sym.un (.sext .W32) .W64 (.loadx r 0 (.bin .mul .W64 (.reg .rcx) (.lit 4)) 4)).eval E =
      v.signExtend 64 := by
    have h1 : (Sym.un (.sext .W32) .W64 (.loadx r 0 (.bin .mul .W64 (.reg .rcx) (.lit 4)) 4)).eval E =
        ((((Sym.loadx r 0 (.bin .mul .W64 (.reg .rcx) (.lit 4)) 4).eval E).setWidth 32).signExtend 64).setWidth 64 := by
      simp only [Sym.eval, UnOp.apply]
      rfl
    have h2 : (BitVec.ofNat 64 v.toNat).setWidth 32 = v := by
      apply BitVec.eq_of_toNat_eq
      have := v.isLt
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [h1, hld, h2, BitVec.setWidth_eq]
  have hpc1 : st1.pc = Int64.ofBitVec ((jumpT t r).eval E) := h.2.2
  rw [hpc1, jumpT, add64, hsx]
  exact (congrArg Int64.ofBitVec hsum).trans (Int64.ofBitVec_toBitVec _)

/-- **What the jump's targets do**: `EINTR`'s goes to a head, `EINVAL`'s clears the flag and goes to a head, or panics
if it was clear; the others go to `/dev/urandom` or panic. `P` is what holds of the slot's word, in R12. -/
structure Arm (N : MachineState → Prop) (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat)
    (P : BitVec 64 → Prop) (tg : Nat → Label) : Prop where
  intr : ∀ σ st, st.pc = Kraken.label! (tg 3) → Mid rt S σ0 m0 σ st.data → P (reg st.data .r12) →
    (∀ st', Loop m0 k st' → Mid rt S σ0 m0 σ st'.data → Quiet σ st.data st'.data →
      Run rt σ σ (Low S m0) st.data st'.data → SameR st.data st'.data →
      Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st') → Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st
  inval : ∀ σ st b, st.pc = Kraken.label! (tg 21) → Mid rt S σ0 m0 σ st.data → P (reg st.data .r12) →
    b ≤ 1 → reg st.data .r15 = BitVec.ofNat 64 b → (b = 0 → Refused V e) →
    (∀ st', Loop m0 k st' → Mid rt S σ0 m0 σ st'.data → SameR st.data st'.data → b = 1 → Ins st'.data 0 →
      Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st') → Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st
  other : ∀ i < 38, i ≠ 3 → i ≠ 21 → tg i = ".LLinuxHashmapRandomKeys_26" ∧ (i = 0 ∨ i = 37) ∨
    tg i = ".LLinuxHashmapRandomKeys_24" ∧ i = 10 ∨
      tg i = ".LLinuxHashmapRandomKeys_10" ∧ i ≠ 0 ∧ i ≠ 10 ∧ i ≠ 37

/-- `EINVAL` from a clear flag panics, from a set one clears it. -/
theorem inval_step (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {j h : Nat} {Sa Sb : SState}
    (ha : run code jumpTargets [h, 168] j (cut 0 (body ++ [(.r15, .lit 0)]) [] []) = some [⟨[], Sa, .at 168⟩])
    (hb : run code jumpTargets [h, 168] j (cut 0 (body ++ [(.r15, .lit 1)]) [] []) = some [⟨[], Sb, .at h⟩])
    (hma : writesWithin Sa [(0, 0, 64)] = true) (hmb : Sb.mem = [⟨2, 0, 1, .lit 0⟩])
    (hsa : Sa.reg .rsp = some (.ptr 0 8) ∧ Sa.reg .rbp = some (.ptr 0 104))
    (hsb : Sb.reg .rsp = some (.ptr 0 8) ∧ Sb.reg .rbp = some (.ptr 0 104))
    (hkeep : Sb.reg .rbx = some (.reg .rbx) ∧ Sb.reg .r12 = some (.reg .r12) ∧ Sb.reg .r14 = some (.reg .r14))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hM : Mid rt S σ0 m0 σ st.data) {b : Nat} (hb1 : b ≤ 1)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 b) (hbad : b = 0 → Refused V e)
    (cont : ∀ st', st'.pc = Host.addrOf (k + h) → Mid rt S σ0 m0 σ st'.data → SameR st.data st'.data →
      (∀ v, Sb.reg .rcx = some v → reg st'.data .rcx = v.eval (envAt m0 st.data (Host.addrOf (k + 0)).toBitVec none)) →
      b = 1 → Ins st'.data 0 → Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st') :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with rfl | rfl
  · refine mwalk he hS hp hM.toBody none (fun _ h ↦ nomatch h) ha 0 [(0, 0, 64)] rfl
      (by rw [List.all_cons, hma]; rfl) hpc ⟨hM.rsp, hM.rbp, h15, trivial⟩ trivial (fun _ h ↦ nomatch h)
      fun lf hlf st1 h1 hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact panic_end he hS hp (leaf_body he hS hM.toBody h1.1 hk hs hsa.1 hsa.2) (hbad rfl) h1.2.2
  · refine mwalk he hS hp hM.toBody none (fun _ h ↦ nomatch h) hb 0 [(2, 0, 1)] rfl
      (by rw [List.all_cons, writesWithin, hmb]; rfl) hpc ⟨hM.rsp, hM.rbp, h15, trivial⟩ trivial
      (fun _ h ↦ nomatch h) fun lf hlf st1 h1 hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    have hw : WordAt st1.data.dmem (la hrkInsecure) 1 0 := by
      have hw := word_written h1.1 (r := 2) (o := 0) (n := 1) (b := la hrkInsecure) (sz := 1) rfl (Nat.le_refl _)
        (v := .lit 0) (fun i hi ↦ by
          obtain rfl : i = 0 := by omega
          show findWrite 2 (0 + 0) Sb.mem = _
          rw [hmb]
          rfl) (by simp only [Sym.eval]; decide)
      rw [show la hrkInsecure + BitVec.ofNat 64 0 = la hrkInsecure from BitVec.add_zero _] at hw
      exact hw
    obtain ⟨hM1, -⟩ := leaf_stat he hS hM h1.1 hk (r := 1) (n := 1) (w := (la hrkInsecure, 1)) rfl
      (Nat.le_refl _) hs hsb.1 hsb.2 (fun h ↦ nomatch h) (fun _ ↦ ⟨0, by decide, hw⟩) (by decide) (fun h ↦ nomatch h)
    exact cont st1 h1.2.2 hM1
      ⟨h1.1.regs .rbx _ hkeep.1, h1.1.regs .r12 _ hkeep.2.1, h1.1.regs .r14 _ hkeep.2.2⟩
      (fun v hv ↦ h1.1.regs .rcx v hv) rfl ⟨by decide, hw⟩

/-- The targets of the first jump. -/
theorem arm_lib (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) :
    Arm N V e rt S σ0 m0 k (Found m0) hrkJump where
  intr σ st hpc hM hg cont := by
    have hpc' : st.pc = Host.addrOf (k + 48) := hpc.trans (hp.label (j := 48) rfl)
    refine mwalk he hS hp hM.toBody none (fun _ h ↦ nomatch h) w48 0 [(0, 0, 64)] rfl rfl hpc' (body_ok hM.toBody)
      trivial (fun _ h ↦ nomatch h) fun lf hlf st1 h hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hM1, hq1⟩ := leaf_mid he hS hM h.1 hk hs rfl rfl
    have hcx : reg st1.data .rcx = reg st.data .r12 := h.1.regs .rcx _ rfl
    exact cont st1 (.inr (.inl ⟨h.2.2, by rw [hcx]; exact hg⟩)) hM1 hq1 (run_low he hS hM.toBody hk hs).1
      ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩
  inval σ st b hpc hM hg hb h15 hbad cont := by
    have hpc' : st.pc = Host.addrOf (k + 44) := hpc.trans (hp.label (j := 44) rfl)
    exact inval_step he hS hp w44a w44b rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hpc' hM hb h15 hbad
      fun st1 hpc1 hM1 hr1 hcx h1 hi ↦
        have hcx' : reg st1.data .rcx = reg st.data .r12 := hcx (.reg .r12) rfl
        cont st1 (.inr (.inl ⟨hpc1, by rw [hcx']; exact hg⟩)) hM1 hr1 h1 hi
  other i _ h3 h21 := by
    unfold hrkJump
    split
    · next h => exact .inl ⟨rfl, h⟩
    · split
      · next h => exact .inr (.inl ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, by omega⟩)

/-- The targets of the second jump. -/
theorem arm_sys (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) :
    Arm N V e rt S σ0 m0 k (Weak m0) hrkJumpSys where
  intr σ st hpc hM hg cont :=
    cont st (.inr (.inr ⟨hpc.trans (hp.label (j := 54) rfl), hg⟩)) hM (fun _ _ ↦ rfl)
      (Run.of_writes hM.run.rtAt (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ hM.wr_own he (low_wr he h))
        (fun _ h ↦ hM.wr_map he (low_wr he h)) (fun l hl i hi h ↦ he.wr_got l hl i hi (low_wr he h)) .refl) ⟨rfl, rfl, rfl⟩
  inval σ st b hpc hM hg hb h15 hbad cont := by
    have hpc' : st.pc = Host.addrOf (k + 79) := hpc.trans (hp.label (j := 79) rfl)
    exact inval_step he hS hp w79a w79b rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hpc' hM hb h15 hbad
      fun st1 hpc1 hM1 hr1 _ h1 hi ↦ cont st1 (.inr (.inr ⟨hpc1, by rw [hr1.2.1]; exact hg⟩)) hM1 hr1 h1 hi
  other i _ h3 h21 := by
    unfold hrkJumpSys
    split
    · next h => exact .inl ⟨rfl, h⟩
    · split
      · next h => exact .inr (.inl ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, by omega⟩)

/-- The way to `/dev/urandom` after `ENOSYS` or `EPERM`, which `getrandom` returns where it does not exist. -/
theorem to_urandom (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 102)) (hM : Mid rt S σ0 m0 σ st.data) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + 112) → Mid rt S σ0 m0 σ st'.data → SameR st.data st'.data →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine mwalk he hS hp hM.toBody none (fun _ h ↦ nomatch h) w102 0 [(1, 0, 1)] rfl rfl hpc (body_ok hM.toBody)
    trivial (fun _ h ↦ nomatch h) fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hw := word_written h.1 (r := 1) (o := 0) (n := 1) (b := la hrkAvail) (sz := 1) rfl (Nat.le_refl _)
    (v := .lit 0) (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rfl) (by simp only [Sym.eval]; decide)
  rw [show la hrkAvail + BitVec.ofNat 64 0 = la hrkAvail from BitVec.add_zero _] at hw
  obtain ⟨hM1, -⟩ := leaf_stat he hS hM h.1 hk (r := 0) (n := 1) (w := (la hrkAvail, 1)) rfl (Nat.le_refl _) hs rfl
    rfl (fun _ ↦ ⟨0, by decide, hw⟩) (fun h ↦ nomatch h) (by decide) (fun h ↦ nomatch h)
  exact cont st1 h.2.2 hM1 ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩

/-- **After a call of `getrandom` or of the system call** at `st`, its count `CountOk`, the flag `b` in R15. -/
theorem after_call (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) (hE : ErrnoLocationSpec rt S0 e)
    {i c j r : Nat} {t : Label} {tg : Nat → Label} {S1 : SState}
    {P : BitVec 64 → Prop} (hP : ∀ g, P g → Weak m0 g)
    (hwc : run code jumpTargets [17, 182] i (cut 0 body [] []) = some (callLeaves c))
    (hwe : run code jumpTargets [j, 168] c errS = some (errLeaves j))
    (hj : run code jumpTargets [] j jumpS = some [⟨[], S1, .jmpAt (jumpT t r)⟩])
    (hj1 : writesWithin S1 [(0, 0, 64)] = true ∧ S1.reg .rsp = some (.ptr 0 8) ∧ S1.reg .rbp = some (.ptr 0 104) ∧
      (S1.reg .r15 = some (.reg .r15) ∧ S1.reg .r13 = some (.reg .r13)) ∧ S1.reg .rbx = some (.reg .rbx) ∧
      S1.reg .r12 = some (.reg .r12) ∧ S1.reg .r14 = some (.reg .r14))
    (ht : (la t, 152) ∈ rds) (hb : ∀ m ret, (envAt m0 m ret none).base r = la t) (hjmp : JumpAt m0.dmem t tg)
    (harm : Arm N V e rt S σ0 m0 k P tg)
    (hrest : ∀ σ st, st.pc = Host.addrOf (k + 112) → Mid rt S σ0 m0 σ st.data → Buf m0 st.data →
      (WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack V e) → Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hM : Mid rt S σ0 m0 σ st.data) (hB : Buf m0 st.data)
    (hg : P (reg st.data .r12)) {b : Nat} (hins : Ins st.data b)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 b)
    (h13 : (reg st.data .r13).setWidth 8 = 0#8 ↔ b = 1)
    (hdid : reg st.data .rax = -1#64 → RandFailed V e (wordOf st.data.dmem e 4) (BitVec.ofNat 64 (3 * b + 1)))
    (hcnt : CountOk (reg st.data .rbx).toNat st.data)
    (H : ∀ st', Next rt S σ0 m0 k ((reg st.data .rbx).toNat + b)
      (fun σ' m' ↦ σ' = σ ∧ (FailedIntr e st.data ∨ reg st.data .rax = 0) ∧ Quiet σ st.data m') σ st' →
        Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st') :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  have hle : reg st.data .rax ≠ -1#64 → (reg st.data .rax).toNat ≤ (reg st.data .rbx).toNat := hcnt.resolve_left
  refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) hwc c [(0, 0, 64)] (by simp [rets, callLeaves]) rfl hpc
    (body_ok hM.toBody) trivial (fun _ h ↦ nomatch h) fun lf hlf st1 h hk hs ↦ ?_
  simp only [callLeaves, List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · -- A count above the count asked.
    have h1 : (reg st.data .rbx).toNat < (reg st.data .rax).toNat := of_decide_eq_true (ult64.symm.trans h.2.1.1)
    have h2 := of_decide_eq_false (eq64.symm.trans (eval_of_not_true h.2.1.2.1))
    have := hle fun h ↦ h2 (h.trans neg1.symm)
    omega
  · -- Bytes left.
    have h1 : reg st.data .rbx ≠ reg st.data .rax :=
      of_decide_eq_false (eq64.symm.trans (eval_of_not_true h.2.1.1))
    have h2 : ¬ (reg st.data .rbx).toNat < (reg st.data .rax).toNat :=
      of_decide_eq_false (ult64.symm.trans h.2.1.2.1)
    have hlt : (reg st.data .rax).toNat < (reg st.data .rbx).toNat :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp h2) fun h ↦ h1 (BitVec.eq_of_toNat_eq h.symm)
    obtain ⟨hM1, hq1⟩ := leaf_mid he hS' hM h.1 hk hs rfl rfl
    obtain ⟨hB1, hn1⟩ := hB.next hlt ((h.1.regs .rbx _ rfl).trans sub64) ((h.1.regs .r14 _ rfl).trans add64)
    have hcx : reg st1.data .rcx = reg st.data .r12 := h.1.regs .rcx _ rfl
    refine H st1 ⟨.inl ⟨h.2.2, by rw [hcx]; exact hP _ hg⟩, hM1, hB1, b,
      hins.low he hM.toBody (run_low he hS' hM.toBody hk hs).1, ?_⟩
    by_cases h0 : (reg st.data .rax).toNat = 0
    · exact .inr ⟨by omega, rfl, .inr (BitVec.eq_of_toNat_eq h0), hq1⟩
    · exact .inl (by omega)
  · exact ret_goal hM (env_wf (ex := none) he hS' hM.toBody fun _ h ↦ nomatch h) h.1 rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ h.2.2
  · -- `-1`.
    have hax : reg st.data .rax = -1#64 :=
      (of_decide_eq_true (eq64.symm.trans (eval_of_not_false h.2.1.1))).trans neg1
    have hc := called_of he hS' hM.toBody h.1 hk hs rfl rfl
    have hr1 : SameR st.data st1.data := ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩
    have h151 : reg st1.data .r15 = reg st.data .r15 := h.1.regs .r15 _ rfl
    have h131 : reg st1.data .r13 = reg st.data .r13 := h.1.regs .r13 _ rfl
    have hdid := hdid hax
    refine errno_call he hS hE hM hc h.2.2 fun st2 hpc2 hM2 hq2 hrun2 hsv2 hrax hown ↦ ?_
    have hr2 := hr1.trans (.of_saved hsv2)
    have hex : ∀ a, some e = some a → ErrnoOwned σ st2.data.dmem a := fun a h ↦ Option.some.inj h ▸ hown
    refine mwalk he hS' hp hM2.toBody (some e) hex hwe 0 [(0, 0, 64)] rfl rfl hpc2
      ⟨hM2.rsp, hM2.rbp, hrax.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h)
      fun lf hlf st3 h3 hk3 hs3 ↦ ?_
    -- The index.
    have hbd : wordOf st2.data.dmem e 4 < 2 ^ 32 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 4) (by decide)
    rw [← hq2.errno hown.2.2] at hdid
    have hb1 := hins.1
    have hidx : idxS.eval (envAt m0 st2.data (Host.addrOf (k + 0)).toBitVec (some e)) =
        ((BitVec.ofNat 64 (wordOf st2.data.dmem e 4) + BitVec.ofNat 64 18446744073709551615).setWidth 32).setWidth
          64 := by
      have hld : (envAt m0 st2.data (Host.addrOf (k + 0)).toBitVec (some e)).load 12 0 4 =
          BitVec.ofNat 64 (wordOf st2.data.dmem e 4) := load_word (BitVec.add_zero _) (wordAt_self hown.1)
      rw [idxS]
      show ((((Sym.bin .add .W64 (.load 12 0 4) (.lit 18446744073709551615)).eval _).setWidth 32).setWidth 64) = _
      rw [add64, ← hld]
      rfl
    simp only [errLeaves, List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · have hv := err_big hbd (by decide) hidx h3.2.1.1
      exact panic_end he hS' hp (leaf_body he hS' hM2.toBody h3.1 hk3 hs3 rfl rfl)
        ⟨_, _, hdid, by omega, by omega, by omega, by omega, by omega⟩ h3.2.2
    obtain ⟨hM3, hq3⟩ := leaf_mid he hS' hM2 h3.1 hk3 hs3 rfl rfl
    have hrun3 := (run_low he hS' hM2.toBody hk3 hs3).1
    have hr3 := hr2.trans ⟨h3.1.regs .rbx _ rfl, h3.1.regs .r12 _ rfl, h3.1.regs .r14 _ rfl⟩
    have hcx : reg st3.data .rcx = _ := h3.1.regs .rcx idxS rfl
    obtain ⟨hlt, h4⟩ := err_idx hbd (by decide) hidx h3.2.1.1
    rw [← hcx] at hlt h4
    -- The jump.
    refine jump he hS' hp hj hj1.1 hj1.2.1 hj1.2.2.1 hj1.2.2.2.1 hj1.2.2.2.2 ht hb hjmp h3.2.2 hM3 hlt
      fun st4 hpc4 hM4 hq4 hrun4 hr4 h154 h134 ↦ ?_
    have hr := hr3.trans hr4
    have hrun := (hrun2.trans hrun3).trans hrun4
    have hq := (hq2.trans hq3).trans hq4
    have hB4 := hr.buf hB
    have hg4 : P (reg st4.data .r12) := by
      rw [hr.2.1]
      exact hg
    by_cases h3i : (reg st3.data .rcx).toNat = 3
    · rw [h3i] at hpc4
      refine harm.intr σ st4 hpc4 hM4 hg4 fun st5 hl5 hM5 hq5 hrun5 hr5 ↦ ?_
      have hr' := hr.trans hr5
      refine H st5 ⟨hl5, hM5, hr'.buf hB, b, hins.low he hM.toBody (hrun.trans hrun5), .inr ⟨by rw [hr'.1], rfl,
        .inl ⟨hax, ?_⟩, hq.trans hq5⟩⟩
      unfold Interrupted
      rw [← hq2.errno hown.2.2]
      omega
    by_cases h21 : (reg st3.data .rcx).toNat = 21
    · rw [h21] at hpc4
      have h15' : reg st4.data .r15 = BitVec.ofNat 64 b :=
        h154.trans ((h3.1.regs .r15 _ rfl).trans ((hsv2 .r15 rfl).trans (h151.trans h15)))
      refine harm.inval σ st4 b hpc4 hM4 hg4 hins.1 h15'
        (fun h0 ↦ ⟨_, _, hdid, by omega, by omega, by omega, by omega, fun _ ↦ by rw [h0]⟩) fun st5 hl5 hM5 hr5 hb1 hi5 ↦ ?_
      have hr' := hr.trans hr5
      exact H st5 ⟨hl5, hM5, hr'.buf hB, 0, hi5, .inl (by rw [hr'.1]; omega)⟩
    rcases harm.other _ hlt h3i h21 with ⟨h, hi⟩ | ⟨h, hi⟩ | ⟨h, hi⟩ <;> rw [h] at hpc4
    · exact to_urandom he hS' hp (hpc4.trans (hp.label (j := 102) rfl)) hM4 fun st5 hpc5 hM5 hr5 ↦
        hrest σ st5 hpc5 hM5 (hr5.buf hB4) (.inr ⟨_, _, hdid, by omega⟩)
    · have h13' : (reg st4.data .r13).setWidth 8 = 0#8 ↔ b = 1 := by
        rw [h134.trans ((h3.1.regs .r13 _ rfl).trans ((hsv2 .r13 rfl).trans h131))]
        exact h13
      refine mwalk he hS' hp hM4.toBody none (fun _ h ↦ nomatch h) w109 0 [(0, 0, 64)] rfl rfl
        (hpc4.trans (hp.label (j := 109) rfl)) (body_ok hM4.toBody) trivial (fun _ h ↦ nomatch h)
        fun lf hlf st5 h5 hk5 hs5 ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      · refine panic_end he hS' hp (leaf_body he hS' hM4.toBody h5.1 hk5 hs5 rfl rfl)
          ⟨_, _, hdid, by omega, by omega, by omega, fun _ ↦ ?_, by omega⟩ h5.2.2
        rw [h13'.mp (of_decide_eq_true (zero8.symm.trans h5.2.1.1))]
      · refine hrest σ st5 h5.2.2 (leaf_mid he hS' hM4 h5.1 hk5 hs5 rfl rfl).1
          (hB4.congr (h5.1.regs .rbx _ rfl) (h5.1.regs .r14 _ rfl)) (.inr ⟨_, _, hdid, .inr (.inr ⟨by omega, ?_⟩)⟩)
        have hn1 : ¬ b = 1 := fun h ↦ of_decide_eq_false (zero8.symm.trans h5.2.1.1) (h13'.mpr h)
        rw [show b = 0 by omega]
    · exact panic_end he hS' hp hM4.toBody ⟨_, _, hdid, by omega, by omega, by omega, by omega, by omega⟩ (hpc4.trans (hp.label (j := 168) rfl))

/-- The flag's byte, as a walk's state names it. -/
theorem Ins.known {b : Nat} (h : Ins m b) {ret : BitVec 64} :
    ∀ w ∈ [(⟨2, 0, 1, .lit b⟩ : Write)], ∀ i < w.n,
      m.dmem.get? ((envAt m0 m ret none).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (envAt m0 m ret none)) i) := fun w hw ↦ by
  rw [List.mem_singleton] at hw
  subst hw
  have hb : ((Sym.lit b).eval (envAt m0 m ret none)).toNat = b := by
    show (BitVec.ofNat 64 b).toNat = b
    rw [BitVec.toNat_ofNat]
    have := h.1
    omega
  have hw : WordAt m.dmem (la hrkInsecure + BitVec.ofNat 64 0) 1 ((Sym.lit b).eval (envAt m0 m ret none)).toNat := by
    rw [hb, show la hrkInsecure + BitVec.ofNat 64 0 = la hrkInsecure from BitVec.add_zero _]
    exact h.2
  exact hw.bytes

omit [Host] in
/-- The flags the code passes. -/
theorem flags_ok {b : Nat} (hb : b ≤ 1) : FlagsOk (BitVec.ofNat 64 (3 * b + 1)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **The C library's `getrandom`**, from its head after the test of its address. -/
theorem at20 (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) {W F : Seen} {A : Label → Int64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 m0 k E D)
    (hA1 : A "getrandom" (Host.addrOf (k + 33))) (hW : HrkCallsWith rt Cm U S0 e W)
    (hrest : ∀ q F', Seen.Le F F' → ∀ σ st, st.pc = Host.addrOf (k + 112) → Mid rt S σ0 m0 σ st.data → Buf m0 st.data →
      (WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F' e) → Eventually (step1 Host.exe) (E q F') st)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 20)) (hM : Mid rt S σ0 m0 σ st.data) (hB : Buf m0 st.data)
    (hg : Found m0 (reg st.data .rcx)) {b : Nat} (hins : Ins st.data b) {q : Nat} (hn : I σ st.data.dmem q)
    (H : ∀ n' σ' st', Next rt S σ0 m0 k ((reg st.data .rbx).toNat + b) (fun σ' m' ↦ n' < q ∧ I σ' m'.dmem n') σ' st' →
      Eventually (step1 Host.exe) (E n' F) st') :
    Eventually (step1 Host.exe) (E q F) st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  -- The call and what follows it.
  have key : ∀ st1 : MachineState, Called rt S σ0 m0 σ st.data st1.data →
      st1.pc = Int64.ofBitVec (reg st.data .rcx) → retOf st1.data = Host.addrOf (k + 33) →
      reg st1.data .rbx = reg st.data .rbx → reg st1.data .r14 = reg st.data .r14 →
      reg st1.data .rsi = reg st.data .rbx → reg st1.data .rdi = reg st.data .r14 →
      reg st1.data .r12 = reg st.data .rcx → reg st1.data .r15 = BitVec.ofNat 64 b →
      ((reg st1.data .r13).setWidth 8 = 0#8 ↔ b = 1) → reg st1.data .rdx = BitVec.ofNat 64 (3 * b + 1) →
      Eventually (step1 Host.exe) (E q F) st1 := by
    intro st1 hc hpc1 hret hbx h14 hsi hdi h12 h15 h13 hfl
    obtain ⟨hcb, hG⟩ := hc.buffer he hS hM.toBody hB
    -- The slot still holds the function.
    have hslot : SlotBound st1.data "getrandom" := by
      have h0 : gotAddr "getrandom" + BitVec.ofNat 64 0 = gotAddr "getrandom" := BitVec.add_zero _
      have hw := run_word he (hM.run.trans (hc.run.mono fun p hp ↦ low_wr he hp)) (r := (gotAddr "getrandom", 8))
        (by simp [rds]) (o := 0) (n := 8) (by simp) (v := (la "getrandom").toNat) (by rw [h0]; exact hg.2.1)
      rw [h0] at hw
      exact hw
    have hlab : st1.pc = Kraken.label! "getrandom" := hpc1.trans (by rw [hg.2.2]; exact Int64.ofBitVec_toBitVec _)
    refine hX.call hlab (by rw [hret]; exact hA1) (by rw [show rspOf st1.data = _ from hc.rsp]; exact own_frame) (fun h ↦ absurd h (by decide)) (CallSpec.apply (hW.getrandom σ) hlab
      ⟨⟨hslot, fun h0 ↦ hg.1 (hg.2.2.trans h0)⟩, hc.pre he hS hM.toBody, by rw [hsi]; exact ⟨hB.1, hB.2.1⟩, by rw [hfl]; exact flags_ok hins.1,
        by rw [hdi, hsi]; exact hcb⟩)
      fun st2 hpc2 ⟨hrsp2, hio, hcnt, hdid⟩ Y hE hD ↦ ?_
    have hdid : (F.sup (W.one "getrandom" st1.data st2.data)).getrandom st1.data st2.data := .inr ⟨hdid, rfl, rfl, rfl⟩
    have hle : Seen.Le F (F.sup (W.one "getrandom" st1.data st2.data)) := .left
    generalize F.sup (W.one "getrandom" st1.data st2.data) = F' at hdid hle ⊢
    rw [hdi, hsi] at hio
    rw [hsi] at hcnt
    obtain ⟨σ', hM2, hsv, hrun, hag⟩ := io_back he hS hM hc hG hio hrsp2
    have hbx2 : reg st2.data .rbx = reg st.data .rbx := (hsv .rbx rfl).trans hbx
    have hB2 := hB.congr hbx2 ((hsv .r14 rfl).trans h14)
    have h122 : reg st2.data .r12 = reg st.data .rcx := (hsv .r12 rfl).trans h12
    rw [← hbx2] at hcnt
    refine goal_cut hX hE (C := fun st' ↦ (∃ σ, st'.pc = Host.addrOf (k + 112) ∧ Mid rt S σ0 m0 σ st'.data ∧ Buf m0 st'.data ∧ (WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F' e)) ∨
      Next rt S σ0 m0 k ((reg st2.data .rbx).toNat + b) (fun σ'' m' ↦ σ'' = σ' ∧ (FailedIntr e st2.data ∨ reg st2.data .rax = 0) ∧ Quiet σ' st2.data m') σ' st') ?_ fun st' hC ↦ hC.elim
        (fun ⟨σ, h1, h2, h3, h4⟩ ↦ (hrest q F' hle σ st' h1 h2 h3 h4).mono (hE F')) fun ⟨h1, h2, h3, b', h4, h5⟩ ↦ by
          rw [hbx2] at h5
          rcases h5 with h5 | ⟨h5, -, h6, h7⟩
          · exact (H q σ' st' ⟨h1, h2, h3, b', h4, .inl h5⟩).mono fun s h ↦ hE F' s (hX.up hle s h)
          · exact (hX.down (hag h6) (hX.frame hn hc.quiet) fun n' hlt hI ↦ (H n' σ' st' ⟨h1, h2, h3, b', h4, .inr ⟨h5, hlt, hX.frame hI h7⟩⟩).mono (hX.up hle)).mono (hD (.inl ⟨.inl rfl, h6⟩) F')
    refine after_call he hS hp hW.errno (P := Found m0) (fun _ h _ ↦ h) c33 e36 w40
      ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ (by simp [rds])
      (fun _ _ ↦ rfl) he.img.2.2.2.1 (arm_lib he hS' hp) (fun σ st h1 h2 h3 h4 ↦ .done _ (.inr (.inr (.inl ⟨σ, h1, h2, h3, h4⟩)))) (hpc2.trans hret) hM2 hB2
      (by rw [h122]; exact hg) (hins.low he hM.toBody hrun) ((hsv .r15 rfl).trans h15)
      (by rw [show reg st2.data .r13 = _ from hsv .r13 rfl]; exact h13) (fun hax ↦ ⟨_, _, .inl ⟨hdid, hfl⟩, hax, rfl⟩) hcnt
      fun st3 h ↦ .done _ (.inr (.inr (.inr h)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hins.1 with rfl | rfl
  · refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w20a 33 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
      trivial hins.known fun lf hlf st1 h hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact key st1 (called_of he hS' hM.toBody h.1 hk hs rfl rfl) h.2.2.1 h.2.2.2 (h.1.regs .rbx _ rfl)
      (h.1.regs .r14 _ rfl) (h.1.regs .rsi _ rfl) (h.1.regs .rdi _ rfl) (h.1.regs .r12 _ rfl) (h.1.regs .r15 _ rfl)
      (by rw [show reg st1.data .r13 = _ from h.1.regs .r13 _ rfl, merge8]; decide) (h.1.regs .rdx _ rfl)
  · refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w20b 33 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
      trivial hins.known fun lf hlf st1 h hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact key st1 (called_of he hS' hM.toBody h.1 hk hs rfl rfl) h.2.2.1 h.2.2.2 (h.1.regs .rbx _ rfl)
      (h.1.regs .r14 _ rfl) (h.1.regs .rsi _ rfl) (h.1.regs .rdi _ rfl) (h.1.regs .r12 _ rfl) (h.1.regs .r15 _ rfl)
      (by rw [show reg st1.data .r13 = _ from h.1.regs .r13 _ rfl, merge8]; decide) (h.1.regs .rdx _ rfl)

/-- **The system call**, from its loop's head. -/
theorem at54 (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) {W F : Seen} {A : Label → Int64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 m0 k E D)
    (hA2 : A "syscall" (Host.addrOf (k + 68))) (hW : HrkCallsWith rt Cm U S0 e W)
    (hrest : ∀ q F', Seen.Le F F' → ∀ σ st, st.pc = Host.addrOf (k + 112) → Mid rt S σ0 m0 σ st.data → Buf m0 st.data →
      (WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F' e) → Eventually (step1 Host.exe) (E q F') st)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 54)) (hM : Mid rt S σ0 m0 σ st.data) (hB : Buf m0 st.data)
    (hg : Weak m0 (reg st.data .r12)) {b : Nat} (hins : Ins st.data b) {q : Nat} (hn : I σ st.data.dmem q)
    (H : ∀ n' σ' st', Next rt S σ0 m0 k ((reg st.data .rbx).toNat + b) (fun σ' m' ↦ n' < q ∧ I σ' m'.dmem n') σ' st' →
      Eventually (step1 Host.exe) (E n' F) st') :
    Eventually (step1 Host.exe) (E q F) st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  have key : ∀ st1 : MachineState, Called rt S σ0 m0 σ st.data st1.data →
      st1.pc = Kraken.label! "syscall" → retOf st1.data = Host.addrOf (k + 68) →
      reg st1.data .rbx = reg st.data .rbx → reg st1.data .r14 = reg st.data .r14 →
      reg st1.data .rdx = reg st.data .rbx → reg st1.data .rsi = reg st.data .r14 →
      reg st1.data .rdi = 318#64 → reg st1.data .r12 = reg st.data .r12 → reg st1.data .r15 = BitVec.ofNat 64 b →
      ((reg st1.data .r13).setWidth 8 = 0#8 ↔ b = 1) → reg st1.data .rcx = BitVec.ofNat 64 (3 * b + 1) →
      Eventually (step1 Host.exe) (E q F) st1 := by
    intro st1 hc hpc1 hret hbx h14 hdx hsi hdi h12 h15 h13 hfl
    obtain ⟨hcb, hG⟩ := hc.buffer he hS hM.toBody hB
    refine hX.call hpc1 (by rw [hret]; exact hA2) (by rw [show rspOf st1.data = _ from hc.rsp]; exact own_frame) (fun _ ↦ hdi) (CallSpec.apply (hW.syscall σ) hpc1
      ⟨hc.pre he hS hM.toBody, by rw [hdi]; rfl, by rw [hdx]; exact ⟨hB.1, hB.2.1⟩,
        by rw [hfl]; exact flags_ok hins.1, by rw [hsi, hdx]; exact hcb⟩)
      fun st2 hpc2 ⟨hrsp2, hio, hcnt, hdid⟩ Y hE hD ↦ ?_
    have hdid : (F.sup (W.one "syscall" st1.data st2.data)).syscall st1.data st2.data := .inr ⟨hdid, rfl, rfl, rfl⟩
    have hle : Seen.Le F (F.sup (W.one "syscall" st1.data st2.data)) := .left
    generalize F.sup (W.one "syscall" st1.data st2.data) = F' at hdid hle ⊢
    rw [hsi, hdx] at hio
    rw [hdx] at hcnt
    obtain ⟨σ', hM2, hsv, hrun, hag⟩ := io_back he hS hM hc hG hio hrsp2
    have hbx2 : reg st2.data .rbx = reg st.data .rbx := (hsv .rbx rfl).trans hbx
    have hB2 := hB.congr hbx2 ((hsv .r14 rfl).trans h14)
    have h122 : reg st2.data .r12 = reg st.data .r12 := (hsv .r12 rfl).trans h12
    rw [← hbx2] at hcnt
    refine goal_cut hX hE (C := fun st' ↦ (∃ σ, st'.pc = Host.addrOf (k + 112) ∧ Mid rt S σ0 m0 σ st'.data ∧ Buf m0 st'.data ∧ (WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F' e)) ∨
      Next rt S σ0 m0 k ((reg st2.data .rbx).toNat + b) (fun σ'' m' ↦ σ'' = σ' ∧ (FailedIntr e st2.data ∨ reg st2.data .rax = 0) ∧ Quiet σ' st2.data m') σ' st') ?_ fun st' hC ↦ hC.elim
        (fun ⟨σ, h1, h2, h3, h4⟩ ↦ (hrest q F' hle σ st' h1 h2 h3 h4).mono (hE F')) fun ⟨h1, h2, h3, b', h4, h5⟩ ↦ by
          rw [hbx2] at h5
          rcases h5 with h5 | ⟨h5, -, h6, h7⟩
          · exact (H q σ' st' ⟨h1, h2, h3, b', h4, .inl h5⟩).mono fun s h ↦ hE F' s (hX.up hle s h)
          · exact (hX.down (hag h6) (hX.frame hn hc.quiet) fun n' hlt hI ↦ (H n' σ' st' ⟨h1, h2, h3, b', h4, .inr ⟨h5, hlt, hX.frame hI h7⟩⟩).mono (hX.up hle)).mono (hD (.inl ⟨.inr rfl, h6⟩) F')
    refine after_call he hS hp hW.errno (P := Weak m0) (fun _ h ↦ h) c68 e71 w75
      ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ (by simp [rds])
      (fun _ _ ↦ rfl) he.img.2.2.2.2.1 (arm_sys he hS' hp) (fun σ st h1 h2 h3 h4 ↦ .done _ (.inr (.inr (.inl ⟨σ, h1, h2, h3, h4⟩)))) (hpc2.trans hret) hM2 hB2
      (by rw [h122]; exact hg) (hins.low he hM.toBody hrun) ((hsv .r15 rfl).trans h15)
      (by rw [show reg st2.data .r13 = _ from hsv .r13 rfl]; exact h13) (fun hax ↦ ⟨_, _, .inr ⟨hdid, hfl⟩, hax, rfl⟩) hcnt
      fun st3 h ↦ .done _ (.inr (.inr (.inr h)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hins.1 with rfl | rfl
  · refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w54a 68 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
      trivial hins.known fun lf hlf st1 h hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact key st1 (called_of he hS' hM.toBody h.1 hk hs rfl rfl) h.2.2.1 h.2.2.2 (h.1.regs .rbx _ rfl)
      (h.1.regs .r14 _ rfl) (h.1.regs .rdx _ rfl) (h.1.regs .rsi _ rfl) (h.1.regs .rdi _ rfl) (h.1.regs .r12 _ rfl)
      (h.1.regs .r15 _ rfl)
      (by rw [show reg st1.data .r13 = _ from h.1.regs .r13 _ rfl, merge8]; decide) (h.1.regs .rcx _ rfl)
  · refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w54b 68 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
      trivial hins.known fun lf hlf st1 h hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact key st1 (called_of he hS' hM.toBody h.1 hk hs rfl rfl) h.2.2.1 h.2.2.2 (h.1.regs .rbx _ rfl)
      (h.1.regs .r14 _ rfl) (h.1.regs .rdx _ rfl) (h.1.regs .rsi _ rfl) (h.1.regs .rdi _ rfl) (h.1.regs .r12 _ rfl)
      (h.1.regs .r15 _ rfl)
      (by rw [show reg st1.data .r13 = _ from h.1.regs .r13 _ rfl, merge8]; decide) (h.1.regs .rcx _ rfl)

/-- **One turn**, from a head. -/
theorem at_head (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) {W F : Seen} {A : Label → Int64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 m0 k E D)
    (hA1 : A "getrandom" (Host.addrOf (k + 33))) (hA2 : A "syscall" (Host.addrOf (k + 68))) (hW : HrkCallsWith rt Cm U S0 e W)
    (hrest : ∀ q F', Seen.Le F F' → ∀ σ st, st.pc = Host.addrOf (k + 112) → Mid rt S σ0 m0 σ st.data → Buf m0 st.data →
      (WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F' e) → Eventually (step1 Host.exe) (E q F') st)
    {st : MachineState} (hl : Loop m0 k st) (hM : Mid rt S σ0 m0 σ st.data) (hB : Buf m0 st.data) {b : Nat}
    (hins : Ins st.data b) {q : Nat} (hn : I σ st.data.dmem q)
    (H : ∀ n' σ' st', Next rt S σ0 m0 k ((reg st.data .rbx).toNat + b) (fun σ' m' ↦ n' < q ∧ I σ' m'.dmem n') σ' st' →
      Eventually (step1 Host.exe) (E n' F) st') :
    Eventually (step1 Host.exe) (E q F) st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  rcases hl with ⟨hpc, hg⟩ | ⟨hpc, hg⟩ | ⟨hpc, hg⟩
  · refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w17 0 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
      trivial (fun _ h ↦ nomatch h) fun lf hlf st1 h hk hs ↦ ?_
    have hrun := (run_low he hS' hM.toBody hk hs).1
    have H' : ∀ {m1 : MachineData}, reg m1 .rbx = reg st.data .rbx → ∀ n' σ' st',
        Next rt S σ0 m0 k ((reg m1 .rbx).toNat + b) (fun σ' m' ↦ n' < q ∧ I σ' m'.dmem n') σ' st' →
          Eventually (step1 Host.exe) (E n' F) st' := fun hbx n' σ' st' h ↦ H n' σ' st' (by rwa [hbx] at h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · obtain ⟨hM1, hq1⟩ := leaf_mid he hS' hM h.1 hk hs rfl rfl
      have hbx : reg st1.data .rbx = reg st.data .rbx := h.1.regs .rbx _ rfl
      have h12 : reg st1.data .r12 = reg st.data .rcx := h.1.regs .r12 _ rfl
      exact at54 he hS hp hX hA2 hW hrest h.2.2 hM1 (hB.congr hbx (h.1.regs .r14 _ rfl)) (by rw [h12]; exact hg)
        (hins.low he hM.toBody hrun) (hX.frame hn hq1) (H' hbx)
    · obtain ⟨hM1, hq1⟩ := leaf_mid he hS' hM h.1 hk hs rfl rfl
      have hbx : reg st1.data .rbx = reg st.data .rbx := h.1.regs .rbx _ rfl
      have hcx : reg st1.data .rcx = reg st.data .rcx := h.1.regs .rcx _ rfl
      have h0 : reg st.data .rcx ≠ 0#64 := fun h0 ↦
        of_decide_eq_false (eq64.symm.trans h.2.1.1) (and64.trans h0)
      exact at20 he hS hp hX hA1 hW hrest h.2.2 hM1 (hB.congr hbx (h.1.regs .r14 _ rfl)) (by rw [hcx]; exact hg h0)
        (hins.low he hM.toBody hrun) (hX.frame hn hq1) (H' hbx)
  · exact at20 he hS hp hX hA1 hW hrest hpc hM hB hg hins hn H
  · exact at54 he hS hp hX hA2 hW hrest hpc hM hB hg hins hn H

/-- **The `getrandom` loops**, `a` bounding the bytes left plus the flag and `n` the retried results. -/
theorem rand_loop (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) {W F : Seen} {A : Label → Int64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 m0 k E D)
    (hA1 : A "getrandom" (Host.addrOf (k + 33))) (hA2 : A "syscall" (Host.addrOf (k + 68))) (hW : HrkCallsWith rt Cm U S0 e W)
    (hrest : ∀ q F', Seen.Le F F' → ∀ σ st, st.pc = Host.addrOf (k + 112) → Mid rt S σ0 m0 σ st.data → Buf m0 st.data →
      (WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F' e) → Eventually (step1 Host.exe) (E q F') st) (a : Nat) :
    ∀ (q : Nat) (σ : RtState) (st : MachineState) (b : Nat), (reg st.data .rbx).toNat + b = a →
      I σ st.data.dmem q → Loop m0 k st → Mid rt S σ0 m0 σ st.data → Buf m0 st.data → Ins st.data b →
      Eventually (step1 Host.exe) (E q F) st := by
  induction a using Nat.strongRecOn with
  | ind a iha =>
  intro q
  induction q using Nat.strongRecOn with
  | ind q ihn =>
  intro σ st b ha hn hl hM hB hins
  refine at_head he hS hp hX hA1 hA2 hW hrest hl hM hB hins hn fun n' σ' st' ⟨h1, h2, h3, b', h4, h5⟩ ↦ ?_
  rw [ha] at h5
  rcases h5 with h5 | ⟨h5, h6, h7⟩
  · obtain ⟨n'', h6, h7⟩ := hX.start h2.run.inv n'
    exact (iha _ h5 n'' σ' st' b' rfl h6 h1 h2 h3 h4).mono (h7 F)
  · exact ihn n' h6 σ' st' b' h5 h7 h1 h2 h3 h4

end

end

end ProverAsm.Runtime.Hrk.Main
