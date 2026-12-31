module

public import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# Fewer than 32 bytes

`small`: the code chooses by the length: 16 to 31 bytes are two vectors of 16 bytes, 8 to 15 two 8-byte words, 4 to 7 two 4-byte words, 2 and 3 a byte and a 2-byte word, 1 a byte, and 0
nothing. In each case all loads come before the first store.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

public section

sym_walk w15 := run code jt [23, 30, 32, 38, 45] 15 gprInit
sym_walk w24 := run code jt [25, 28] 24 gprInit
vec_ops o38 := code 38 4
vec_ops o27 := code 27 1
vec_ops o29 := code 29 1

section
variable [Kraken.Labels] {env : Env} {n : Nat}

/-- `jae` after a 32-bit comparison of a small length. -/
theorem jae32 {c : Nat} (h : env.regs .rdx = BitVec.ofNat 64 n) (hn : n < 32) (hc : c < 2 ^ 32) : (SBool.cmp .ult .W32 (.reg .rdx) (.lit c)).not.eval env = decide (c ≤ n) := by
  have h1 : (low .W32 (env.regs .rdx)).toNat = n := by rw [toNat_low, h, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
  have h2 : (low .W32 (BitVec.ofNat 64 c)).toNat = c := by rw [toNat_low, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
  rw [Bool.eq_iff_iff]
  show (!decide ((low .W32 (env.regs .rdx)).toNat < (low .W32 (BitVec.ofNat 64 c)).toNat)) = true ↔ _
  rw [h1, h2]
  simp

/-- `jl` after a comparison with 1. -/
theorem jl32 (h : env.regs .rdx = BitVec.ofNat 64 n) (hn : n < 4) :
    (((SBool.msb .W32 (.bin .sub .W32 (.reg .rdx) (.lit 1))).beq (.cmp .subV .W32 (.reg .rdx) (.lit 1))).not).eval env = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, h]
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  all_goals decide

/-- `je` after a comparison with 1. -/
theorem je32 (h : env.regs .rdx = BitVec.ofNat 64 n) (hn : n < 4) : (SBool.cmp .eq .W32 (.reg .rdx) (.lit 1)).eval env = decide (n = 1) := by
  simp only [SBool.eval, Sym.eval, h]
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  all_goals decide

end

variable [Host] {k : Nat} {m : MachineData}

/-- Nothing copied yet, nothing held. -/
abbrev Start (m : MachineData) (k i : Nat) (st : MachineState) : Prop := At (F m) m k i (ρ0 m) (fun _ ↦ none) (fun _ ↦ False) st

/-- 16 to 31 bytes. -/
theorem small_16 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Start m k 38 st) (h1 : 16 ≤ (F m).n) (h2 : (F m).n < 32) : Eventually (step1 Host.exe) (Post m) st := by
  refine h.ops hp he.ok (.inl rfl) o38.eq rfl ?_ fun st1 _ h' ↦ ?_
  · offs [o38, ρ0]
  · refine h'.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    offs [o38, ρ0]

omit [Host] in
/-- The address of the last bytes. -/
theorem last_adr (m : MachineData) (c : BitVec 64) (o : Int) (ho : (F m).n + c.toInt = o) : Adr.val (ρ0 m) ⟨.rsi, some .rdx, c⟩ = some (.src o) ∧ Adr.val (ρ0 m) ⟨.rdi, some .rdx, c⟩ = some (.dst o) := by
  subst ho
  constructor
  · show some (Val.src (0 + ((F m).n + c.toInt))) = _
    rw [Int.zero_add]
  · show some (Val.dst (0 + ((F m).n + c.toInt))) = _
    rw [Int.zero_add]

omit [Host] in
theorem last_dst (m : MachineData) (c : BitVec 64) (o : Int) (ho : (F m).n + c.toInt = o) :
    Adr.val [(.rdi, .dst 0), (.rdx, .num (F m).n)] ⟨.rdi, some .rdx, c⟩ = some (.dst o) := by
  subst ho
  show some (Val.dst (0 + ((F m).n + c.toInt))) = _
  rw [Int.zero_add]

/-- 8 to 15 bytes. -/
theorem small_8 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Start m k 45 st) (h1 : 8 ≤ (F m).n) (h2 : (F m).n < 16) : Eventually (step1 Host.exe) (Post m) st := by
  refine h.sload hp he.ok rfl (w := .W64) (r := .rcx) (o := (F m).n - 8) (by rfl) (last_adr m _ _ rfl).1 (by omega) (by show _ + ((8 : Nat) : Int) ≤ _; omega) (fun _ h ↦ h) rfl rfl fun st1 h1' g1 _ v1 ↦ ?_
  refine h1'.sload hp he.ok rfl (w := .W64) (r := .rsi) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((8 : Nat) : Int) ≤ _; omega) (fun _ h ↦ h) rfl
    (ρ' := [(.rdi, .dst 0), (.rdx, .num (F m).n)]) rfl fun st2 h2' g2 _ v2 ↦ ?_
  have v1 := HoldsR.congr v1 (g2 .rcx (by decide))
  refine h2'.sstore hp he.ok (w := .W64) (r := .rsi) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((8 : Nat) : Int) ≤ _; omega) v2 fun st3 h3 g3 ↦ ?_
  refine h3.sstore hp he.ok (w := .W64) (r := .rcx) (o := (F m).n - 8) (by rfl) (last_dst m _ _ rfl) (by omega) (by show _ + ((8 : Nat) : Int) ≤ _; omega) (by rw [g3]; exact v1) fun st4 h4 _ ↦ ?_
  refine h4.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
  simp only [Width.bytes]
  omega

/-- 4 to 7 bytes. -/
theorem small_4 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Start m k 32 st) (h1 : 4 ≤ (F m).n) (h2 : (F m).n < 8) : Eventually (step1 Host.exe) (Post m) st := by
  refine h.sload hp he.ok rfl (w := .W32) (r := .rcx) (o := (F m).n - 4) (by rfl) (last_adr m _ _ rfl).1 (by omega) (by show _ + ((4 : Nat) : Int) ≤ _; omega) (fun _ h ↦ h) rfl rfl fun st1 h1' g1 _ v1 ↦ ?_
  refine h1'.sload hp he.ok rfl (w := .W32) (r := .rsi) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((4 : Nat) : Int) ≤ _; omega) (fun _ h ↦ h) rfl
    (ρ' := [(.rdi, .dst 0), (.rdx, .num (F m).n)]) rfl fun st2 h2' g2 _ v2 ↦ ?_
  have v1 := HoldsR.congr v1 (g2 .rcx (by decide))
  refine h2'.sstore hp he.ok (w := .W32) (r := .rcx) (o := (F m).n - 4) (by rfl) (last_dst m _ _ rfl) (by omega) (by show _ + ((4 : Nat) : Int) ≤ _; omega) v1 fun st3 h3 g3 ↦ ?_
  refine h3.sstore hp he.ok (w := .W32) (r := .rsi) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((4 : Nat) : Int) ≤ _; omega) (by rw [g3]; exact v2) fun st4 h4 _ ↦ ?_
  refine h4.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
  simp only [Width.bytes]
  omega

/-- The last store of 1 to 3 bytes. -/
theorem small_last (hp : Placed code k) (he : Entry m) {C : Int → Prop} {st : MachineState} (h : At (F m) m k 28 [(.rdi, .dst 0), (.rdx, .num (F m).n)] (fun _ ↦ none) C st) (h1 : 1 ≤ (F m).n)
    (hv : HoldsR (F m) st.data.regs .rcx .W8 0) (hC : ∀ j : Int, 1 ≤ j → j < (F m).n → C j) : Eventually (step1 Host.exe) (Post m) st := by
  refine h.sstore hp he.ok (w := .W8) (r := .rcx) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((1 : Nat) : Int) ≤ _; omega) hv fun st1 h1 _ ↦ ?_
  refine h1.ops hp he.ok (.inl rfl) o29.eq rfl ⟨trivial, trivial⟩ fun st2 _ h2 ↦ ?_
  refine h2.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
  by_cases hj : j = 0
  · exact .inr (by simp only [Width.bytes]; omega)
  · exact .inl (hC j (by omega) j1)

/-- 1 to 3 bytes; the zero flag says whether it is 1. -/
theorem small_1 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Start m k 23 st) (h1 : 1 ≤ (F m).n) (h2 : (F m).n < 4) (hz : st.data.status.zf = decide ((F m).n = 1)) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine h.sload hp he.ok rfl (w := .W8) (r := .rcx) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((1 : Nat) : Int) ≤ _; omega) (fun _ h ↦ h) rfl rfl fun st1 h1' g1 s1 v1 ↦ ?_
  refine walk0 hp w24 (by decide) ⟨trivial, trivial, trivial⟩ h1'.pc ⟨fun st2 hh hq ↦ ?_, fun st2 hh hq ↦ ?_, trivial⟩
  all_goals
    have c1 := hh.2.1.1
    replace c1 : st1.data.status.zf = _ := c1
    rw [s1, hz] at c1
    have ht := h1'.tr.walk rfl hh.1 (by decide) hq.df
    have hr : ∀ r, w24.S0.reg r = some (.reg r) → st2.data.regs.get64 r = st1.data.regs.get64 r := fun r hr ↦ hh.1.regs r _ hr
    have v1 := HoldsR.congr v1 (hr .rcx rfl)
    have ha : At (F m) m k _ (ρ0 m) (fun _ ↦ none) (fun _ ↦ False) st2 :=
      ⟨hh.2.2, ht, ⟨(hr .rdi rfl).trans h1'.roles.1, (hr .rsi rfl).trans h1'.roles.2.1, (hr .rdx rfl).trans h1'.roles.2.2.1, trivial⟩, h1'.inv.quiet hq⟩
  · have hn : (F m).n = 1 := by simpa using c1
    exact small_last hp he (ha.conv ⟨ha.roles.1, ha.roles.2.2.1, trivial⟩ (fun _ _ h ↦ h) fun _ ↦ Iff.rfl) h1 v1 fun j _ _ ↦ by omega
  · have hn : (F m).n ≠ 1 := by simpa using c1
    refine ha.sload hp he.ok rfl (w := .W16) (r := .rsi) (o := (F m).n - 2) (by rfl) (last_adr m _ _ rfl).1 (by omega) (by show _ + ((2 : Nat) : Int) ≤ _; omega) (fun _ h ↦ h) rfl
      (ρ' := [(.rdi, .dst 0), (.rdx, .num (F m).n)]) rfl fun st3 h3 g3 _ v3 ↦ ?_
    refine h3.sstore hp he.ok (w := .W16) (r := .rsi) (o := (F m).n - 2) (by rfl) (last_dst m _ _ rfl) (by omega) (by show _ + ((2 : Nat) : Int) ≤ _; omega) v3 fun st4 h4 g4 ↦ ?_
    refine h4.ops hp he.ok (.inl rfl) o27.eq rfl ⟨trivial, trivial⟩ fun st5 g5 h5 ↦ ?_
    refine small_last hp he h5 h1 ?_ fun j j0 j1 ↦ .inr (by simp only [Width.bytes]; omega)
    exact HoldsR.congr v1 (by rw [g5, g4]; exact g3 .rcx (by decide))

/-- **Fewer than 32 bytes.** -/
theorem small (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Start m k 15 st) (h32 : (F m).n < 32) : Eventually (step1 Host.exe) (Post m) st := by
  have hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (F m).n := h.roles.2.2.1.trans (BitVec.ofInt_natCast ..)
  have hdx' : (Env.ofMachine st.data []).regs .rdx = BitVec.ofNat 64 (F m).n := hdx
  have mk : ∀ {i : Nat} {S : SState} {st' : MachineState}, Match (Env.ofMachine st.data []) S st'.data → keepsArgs S = true → Quiet st.data st'.data → st'.pc = Host.addrOf (k + i) → Start m k i st' := by
    intro i S st' hm hk hq hpc
    simp only [keepsArgs, Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨hpc, h.tr.walk rfl hm hk.1 hq.df, ⟨(hm.regs _ _ hk.2.1).trans h.roles.1, (hm.regs _ _ hk.2.2.1).trans h.roles.2.1, (hm.regs _ _ hk.2.2.2).trans h.roles.2.2.1, trivial⟩, h.inv.quiet hq⟩
  refine walk0 hp w15 (by decide) ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ h.pc
    ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  · have c1 := h'.2.1.1
    dsimp only at c1
    rw [jae32 hdx' h32 (by decide), decide_eq_true_eq] at c1
    exact small_16 hp he (mk h'.1 (by decide) hq h'.2.2) c1 h32
  · have c1 := h'.2.1.1
    have c2 := h'.2.1.2.1
    dsimp only at c1 c2
    rw [jae32 hdx' h32 (by decide), decide_eq_true_eq] at c1
    rw [jae32 hdx' h32 (by decide), decide_eq_false_iff_not] at c2
    exact small_8 hp he (mk h'.1 (by decide) hq h'.2.2) c1 (by omega)
  · have c1 := h'.2.1.1
    have c2 := h'.2.1.2.1
    dsimp only at c1 c2
    rw [jae32 hdx' h32 (by decide), decide_eq_true_eq] at c1
    rw [jae32 hdx' h32 (by decide), decide_eq_false_iff_not] at c2
    exact small_4 hp he (mk h'.1 (by decide) hq h'.2.2) c1 (by omega)
  all_goals
    have c1 := h'.2.1.1
    have c2 := h'.2.1.2.1
    dsimp only at c1 c2
    rw [jae32 hdx' h32 (by decide), decide_eq_false_iff_not] at c2
    rw [jl32 hdx' (by omega)] at c1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at c1
    have hs := mk h'.1 (by decide) hq h'.2.2
  · exact hs.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ by omega
  · refine small_1 hp he hs (by omega) (by omega) ?_
    rw [← je32 hdx' (by omega)]
    exact h'.1.flags.2.1 _ rfl

end

end ProverGlibc.Memmove
