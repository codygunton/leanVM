module

public import ProverAsm.Whir.Rec.Commit.Walk0
public import ProverAsm.Whir.Rec.Commit.Walks2
public import ProverAsm.Whir.Rec.Commit.SlotsNew
public import ProverAsm.Whir.Rec.Commit.Small
import all ProverAsm.Whir.Rec.Commit.Walks2
import Elf.X64.Sym.Div
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.X64.FoldRows.Div
import ProverAsm.Heavy

/-!
# A level's next commitment: the plan of the encode (directives 2520 to 2604 or 2719, x86-64)

- `div0`: a division, a step of its own. `log_call`: a call of `log2_strict_usize`. `walkT`: a walk that reads `TOPOLOGY` too.
- `npo_val`: `num_threads().next_power_of_two()`.
- `plan_all`: the code computes the first deep layer (`planDeepStart`) of a codeword with rows of 48 words. If it is after the rate's layers, the code goes to `transform` (2604); else every layer is deep, and it goes to
  `with_message` (2719).
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat add_nat sub_nat sub8_nat clz_toNat ones_shr npo_log)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts of the plan, by number. -/
def gP (m0 : MachineData) (f : Nat → Nat) (i : Nat) : BitVec 64 :=
  if i = 17 then rspOf m0 - BitVec.ofNat 64 (recFrame + 8) else if i = 30 then 0 else BitVec.ofNat 64 (f i)

/-- The same with `TOPOLOGY` at region `1`. -/
def gPT [Kraken.Labels] (m0 : MachineData) (f : Nat → Nat) (i : Nat) : BitVec 64 :=
  if i = 17 then rspOf m0 - BitVec.ofNat 64 (recFrame + 8) else if i = 30 then addrOf topologyLabel else BitVec.ofNat 64 (f i)

/-- **A state of the plan**: what each step keeps. `L`: the logarithm of the message's rows. -/
structure PlanSt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (d : DataMem) (L rate : Nat) (s : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 d own recFrame σ' lines' own [(136, 144)] s
  r13 : reg s .r13 = BitVec.ofNat 64 48
  r14 : reg s .r14 = BitVec.ofNat 64 rate
  w16 : FrWord m0 16 rate s
  w88 : FrWord m0 88 (2 ^ (L + 4)) s
  w136 : FrWord m0 136 (fr m0 1168).toNat s

/-- A division's cut: nothing known but RSP. -/
def atV (d : Nat) : Cut2 where
  i := d
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

end

public section

/-- **`next_power_of_two` of the thread count.** -/
theorem npo_val {perf eff : Nat} (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 56) :
    (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)) (BitVec.ofNat 64 2) = true then BitVec.ofNat 64 1
      else BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (UnOp.apply .clz .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 1)) =
      BitVec.ofNat 64 (perf + eff).nextPowerOfTwo ∧ ∃ j < 64, (perf + eff).nextPowerOfTwo = 2 ^ j := by
  rw [add_nat, add_nat, ult_nat (by omega) (by decide), Nat.add_comm eff perf]
  generalize perf + eff = n at *
  by_cases h : n < 2
  · obtain rfl : n = 1 := by omega
    have h1 : Nat.nextPowerOfTwo 1 = 1 := by rw [Nat.nextPowerOfTwo_eq_iff]; exact ⟨Nat.le_refl _, Nat.isPowerOfTwo_one, fun m hm _ ↦ hm⟩
    rw [ite_eq_left (by decide), h1]
    exact ⟨rfl, 0, by decide, rfl⟩
  · rw [ite_eq_right (by simpa using h), sub_nat h1 (by omega), npo_log (by omega)]
    have hj : Nat.log2 (n - 1) < 56 := (Nat.log2_lt (by omega)).mpr (by omega)
    refine ⟨?_, _, by omega, rfl⟩
    have hc : UnOp.apply .clz .W64 (BitVec.ofNat 64 (n - 1)) = BitVec.ofNat 64 (63 - Nat.log2 (n - 1)) := by
      have hn : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := nat64 (by omega)
      have hne : BitVec.ofNat 64 (n - 1) ≠ 0#64 := fun h ↦ by rw [h] at hn; simp at hn; omega
      apply BitVec.eq_of_toNat_eq
      rw [nat64 (by omega)]
      refine Eq.trans ?_ ((clz_toNat hne).trans (by rw [hn]))
      simp only [UnOp.apply, low_W64, ext_W64]
    have hs : shiftCount .W64 (BitVec.ofNat 64 (63 - Nat.log2 (n - 1))) = 63 - Nat.log2 (n - 1) := by
      have h : ∀ j < 64, shiftCount .W64 (BitVec.ofNat 64 j) = j := by decide +kernel
      exact h _ (by omega)
    have hv : BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 (63 - Nat.log2 (n - 1))) = BitVec.ofNat 64 (2 ^ (Nat.log2 (n - 1) + 1) - 1) := by
      simp only [BinOp.apply, low_W64, ext_W64, hs]
      have hp : 2 ^ (Nat.log2 (n - 1) + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [nat64 (by omega), ← ones_shr (by omega)]
      rfl
    have hp : 0 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.two_pow_pos _
    rw [hc, hv, add_nat, Nat.sub_add_cancel hp]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k kl : Nat} {s0 st : MachineState} {A : Cut2} {f : Nat → Nat}

local notation "Mid0" => fun d f ↦ Mid rt S σ T pool wp tb cell sc blocks ps m0 d own f σ' lines' own

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
  (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data)
include H hAr hS hp

include hk in
/-- **A 32-bit division** of `x` by R13. -/
theorem div0 {d x y : Nat} (hc : recCode[d]? = some (divDir .W32 .r13)) (rax : reg st.data .rax = BitVec.ofNat 64 x) (r13 : reg st.data .r13 = BitVec.ofNat 64 y) (rdx : reg st.data .rdx = 0) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h0 : 0 < y) (hpc : st.pc = Host.addrOf (k + d)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid0 st.data.dmem recFrame [] st'.data → reg st'.data .rax = BitVec.ofNat 64 (x / y) → (∀ r, r ≠ .rax → r ≠ .rdx → reg st'.data r = reg st.data r) → st'.pc = Host.addrOf (k + d + 1) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let f : Nat → Nat := fun i ↦ if i = 20 then x / y else x % y
  have hA : Reads (atV d) recFrame 8 S m0 st.data.dmem (gP m0 f) [] := reads0 rfl rfl
  have hm : Match ((atV d).envAt k (gP m0 f) st.data) (atV d).S st.data := Cut2.match_of (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (hk.rsp.trans (by unfold slot; simp)).trans (hA.eval_ptr (k := k) 0).symm) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
  have rax' : st.data.regs.get64 .rax = BitVec.ofNat 64 x := rax
  have r13' : st.data.regs.get64 .r13 = BitVec.ofNat 64 y := r13
  have rdx' : st.data.regs.get64 .rdx = 0 := rdx
  obtain ⟨u1, u2⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat hx hy
  have hs := step_div (w := .W32) (.inl rfl) (r := .r13) (k := k + d) (i := 20) (j := 21) (ProverAsm.Whir.X64.FoldRows.dir_at hp hc) hm (by rw [rdx']; rfl) (by
      rw [r13']
      intro h
      have h := congrArg BitVec.toNat h
      simp [low, Width.bits] at h
      omega) (show BitVec.ofNat 64 (x / y) = _ by rw [rax', r13', u1]) (show BitVec.ofNat 64 (x % y) = _ by rw [rax', r13', u2])
  rw [← hpc] at hs
  refine (eventually_reaches hs).bind fun st' ⟨⟨h1, h2⟩, hr'⟩ ↦ ?_
  have hl : Leaf.Holds ((atV d).envAt k (gP m0 f) st.data) k ⟨[], afterDiv 20 21 (atV d).S, .at (d + 1)⟩ st' := ⟨h2, trivial, by show st'.pc = Host.addrOf (k + (d + 1)); rw [h1, Nat.add_assoc]⟩
  obtain ⟨hM, -, rg, -⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame) (o := 8) rfl rfl (lim := []) (by rfl) (by decide)
  refine cont st' hM (rg .rax rfl) (fun r h1 h2 ↦ ?_) h1 (hr.trans hr')
  by_cases h3 : r = .rsp
  · subst h3
    exact hM.kept.rsp.trans hk.rsp.symm
  · cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact rg .rcx rfl | exact rg .rbx rfl | exact rg .rsi rfl | exact rg .rdi rfl | exact rg .r8 rfl | exact rg .r9 rfl | exact rg .r10 rfl | exact rg .r11 rfl | exact rg .rbp rfl | exact rg .r12 rfl | exact rg .r13 rfl | exact rg .r14 rfl | exact rg .r15 rfl

omit hp in
/-- **A call of `log2_strict_usize`** at `2 ^ j`, entered with its return address pushed. -/
theorem log_call (hpl : Placed log2Code kl) {d : DataMem} {c : MachineState} {own1 : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d own1 (recFrame + 8) σ' lines' own L c.data)
    (hS2 : 24 + (recFrame + 8) ≤ S) {j : Nat} (hj : j < 64) (rdi : reg c.data .rdi = BitVec.ofNat 64 (2 ^ j)) (hpc : c.pc = Kraken.label! log2L) (hr : Reaches s0 c) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d own1 recFrame σ' lines' own L st'.data → reg st'.data .rax = BitVec.ofNat 64 j → (∀ r, calleeSaved r = true → reg st'.data r = reg c.data r) → st'.pc = retOf c.data →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R c := by
  have hlt : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have hsp := log2_spec hpl (hM.kept.rtPre H (Sr := 24) (by decide) hS2).1 hj (by rw [rdi, nat64 hlt])
  rw [show (⟨c.data, Kraken.label! log2L⟩ : MachineState) = c from by rw [← hpc]] at hsp
  refine (eventually_reaches hsp).bind fun st' ⟨⟨hq, h1⟩, hr'⟩ ↦ ?_
  exact cont st' (hM.quiet H hAr hS2 hq) (reg_nat h1) hq.saved.1 hq.pc (hr.trans hr')

omit H hAr hS hp in
/-- The larger of two numbers, as the code selects it. -/
theorem max_sel {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) && !CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (max a b) := by
  rw [ult_nat ha hb, eq_nat ha hb]
  by_cases h : b < a
  · rw [ite_eq_left (by simp; omega), Nat.max_eq_left (by omega)]
  · rw [ite_eq_right (by simp; omega), Nat.max_eq_right (by omega)]

omit H hAr hS hp in
/-- The parallel logarithm from `2 ^ 12` rows on. -/
theorem par_sel {N T j : Nat} (h12 : 12 ≤ N) (hN : N < 64) (hj : j < 64) (hT : T.nextPowerOfTwo = 2 ^ j) :
    (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 18446744073709551608)) (BitVec.ofNat 64 j) = true then BinOp.apply .add .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 18446744073709551608) else BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (planParLog T N) := by
  rw [sub8_nat (by omega), ult_nat (by omega) (by omega)]
  unfold planParLog
  rw [ite_eq_left h12, hT, Nat.log2_two_pow]
  by_cases h : N - 8 < j
  · rw [ite_eq_left (by simpa using h), Nat.min_eq_right (by omega)]
  · rw [ite_eq_right (by simpa using h), Nat.min_eq_left (by omega)]

include hk in
/-- **A walk that reads `TOPOLOGY` beside the frame.** -/
theorem walkT {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv) (hrs : A.rs = [(17, 7840), (30, 20)]) {W0 : List Write} (hW : A.words = W0 ++ topoW) (hla : A.labels = [(topoL, 1)]) (hal : A.aliases = [])
    (hvr : A.vregs = []) (hbd : A.bounds = []) (hf : ∃ perf eff, WordAt st.data.dmem (addrOf topologyLabel) 8 perf ∧ WordAt st.data.dmem (addrOf topologyLabel + 8#64) 8 eff ∧ f 23 = perf ∧ f 24 = eff)
    (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ reg st.data p.1 = p.2.eval (A.envAt k (gPT m0 f) st.data))
    (hwords : ∀ w ∈ W0, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k (gPT m0 f) st.data)).toNat st.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gPT m0 f) st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : Reads A recFrame 8 S m0 st.data.dmem (gPT m0 f) [(addrOf topologyLabel, 20)] → AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (gPT m0 f) st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨_, _, -, -, t3, -, -⟩, hro, -⟩ := topo_readOk H hAr hk
  obtain ⟨perf, eff, t1, t2, rfl, rfl⟩ := hf
  have hrg : A.regions (gPT m0 f) = (rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16 + 8) :: [(addrOf topologyLabel, 20)] := by
    rw [show A.regions (gPT m0 f) = A.rs.map fun r ↦ (gPT m0 f r.1, r.2) from rfl, hrs]
    rfl
  have hA : Reads A recFrame 8 S m0 st.data.dmem (gPT m0 f) [(addrOf topologyLabel, 20)] := ⟨hrg, fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hro, List.pairwise_singleton _ _, by decide⟩
  have hb : (A.envAt k (gPT m0 f) st.data).base 1 = addrOf topologyLabel := by
    show (((A.regions (gPT m0 f))[1]?).map (·.1)).getD 0 = _
    rw [hrg]
    rfl
  refine ro_walk H hAr hA hk hS hp hw hpc (fun p hp' ↦ ?_) (fun w hw h0 ↦ ?_) (fun w hw h0 ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ by rw [hal] at hp'; exact absurd hp' List.not_mem_nil) hvr hbd hret hr (cont hA)
  · rcases hregs p hp' with rfl | h
    · exact (hk.rsp.trans (by unfold slot; simp)).trans (hA.eval_ptr (k := k) 0).symm
    · exact h
  · rw [hW] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact (hwords w hw).2
    · simp only [topoW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact absurd h0 (by decide)
  · rw [hW] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact absurd (hwords w hw).1 h0
    · simp only [topoW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      all_goals intro i hi; rw [hb]
      · have := known_word (d := st.data) (word_nat t1) hi
        show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (0 + i)) = _
        rw [Nat.zero_add]
        exact this
      · have := known_word (d := st.data) (word_nat t2) hi
        show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (8 + i)) = _
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact this
      · have hi : i < 4 := hi
        have := t3.byte hi
        show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = _
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        refine this.trans ?_
        have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · rw [hla] at hp'
    obtain rfl := List.mem_singleton.mp hp'
    exact hb

omit H hAr hS hp in
/-- The first deep layer of rows of 48 words. -/
theorem deep_start {L rate N : Nat} (hN : N = L + rate) : planDeepStart T N 48 rate = max rate (max (planParLog T N) (N - if L ≤ 12 then 12 else 11)) := by
  have h18 : planFit (2 ^ 18) 48 = 12 := by decide +kernel
  have h17 : planFit (2 ^ 17) 48 = 11 := by decide +kernel
  unfold planDeepStart
  rw [h18, h17, show N - rate = L by omega]
  simp only
  omega

omit H hAr hS hp in
/-- A step that writes no word of the plan's. -/
theorem PlanSt.step {d : DataMem} {L rate : Nat} {s s' : MachineData} (h : PlanSt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own d L rate s) {L' : List (Nat × Nat)}
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 s.dmem own recFrame σ' lines' own L' s') (hL : L'.all (fun r ↦ Nat.ble r.2 0) = true) (r13 : reg s' .r13 = reg s .r13) (r14 : reg s' .r14 = reg s .r14) :
    PlanSt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own d L rate s' := by
  have hc : ∀ o, clear L' o = true := fun o ↦ List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp hL r hr
    simp only [Nat.ble_eq, Bool.or_eq_true] at this ⊢
    omega
  have hf := h.mid.trans hM
  refine ⟨⟨⟨hf.kept, hf.frame.mono ?_, hf.same, hf.sub⟩, hf.state⟩, r13.trans h.r13, r14.trans h.r14, hM.word h.w16 (hc _) (by decide), hM.word h.w88 (hc _) (by decide), hM.word h.w136 (hc _) (by decide)⟩
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨by decide, List.all_eq_true.mpr fun r hr ↦ ?_⟩
  have := List.all_eq_true.mp hL r hr
  simp only [Nat.ble_eq, Bool.or_eq_true] at this ⊢
  exact .inl (by omega)

omit H hAr hS hp in
theorem div2594 : recCode[2594]? = some (divDir .W32 .r13) := by decide +kernel

omit H hAr hS hp in
theorem div2543 : recCode[2543]? = some (divDir .W32 .r13) := by decide +kernel

omit H hAr hS hp in
theorem div2528 : recCode[2528]? = some (divDir .W32 .r13) := by decide +kernel

omit H hAr hS hp in
/-- `a & a` is zero. -/
theorem and_zero {a : Nat} (ha : a < 2 ^ 64) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 a)) (BitVec.ofNat 64 0) = decide (a = 0) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact eq_nat ha (by decide)

omit H hAr hS hp in
theorem triple (a : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (3 * a) := by
  rw [show BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (a * 2) by simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul], add_nat]
  congr 1
  omega

/-- **The plan from the parallel logarithm** (directives 2578 to 2604 or 2719). -/
theorem plan_tail (hpl : Placed log2Code kl) (hS2 : 24 + (recFrame + 8) ≤ S) {d : DataMem} {L rate deep : Nat} (h : PlanSt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own d L rate st.data) (hT : T < 2 ^ 56) (hL : 1 ≤ L) (hL' : L ≤ 30)
    (h1r : 1 ≤ rate) (hr' : rate ≤ 24) (hdeep : deep = if L ≤ 12 then 12 else 11) (rax : reg st.data .rax = BitVec.ofNat 64 (planParLog T (L + rate))) (rbx : reg st.data .rbx = BitVec.ofNat 64 (L + rate))
    (r15 : reg st.data .r15 = BitVec.ofNat 64 deep) (hpc : st.pc = Host.addrOf (k + 2578)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid0 d recFrame [(136, 144)] st'.data → FrWord m0 136 (fr m0 1168).toNat st'.data → reg st'.data .rbx = BitVec.ofNat 64 (L + rate) → reg st'.data .rbp = BitVec.ofNat 64 2730 →
      reg st'.data .r13 = BitVec.ofNat 64 48 → reg st'.data .r15 = BitVec.ofNat 64 (planDeepStart T (L + rate) 48 rate) → reg st'.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) → planDeepStart T (L + rate) 48 rate < L + rate →
      (st'.pc = Host.addrOf (k + 2604) ∧ rate < planDeepStart T (L + rate) 48 rate ∧ reg st'.data .r14 = BitVec.ofNat 64 rate ∨
        st'.pc = Host.addrOf (k + 2719) ∧ planDeepStart T (L + rate) 48 rate = rate ∧ reg st'.data .rax = BitVec.ofNat 64 (planParLog T (L + rate)) ∧ reg st'.data .r12 = BitVec.ofNat 64 (L + rate - rate)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hpw : 2 ^ (L + 4) < 2 ^ 35 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hN : L + rate < 64 := by omega
  have hd : deep = 12 ∨ deep = 11 := by rw [hdeep]; split <;> simp
  have hP : planParLog T (L + rate) ≤ L + rate - 8 := by unfold planParLog; split <;> omega
  let f : Nat → Nat := fun i ↦ if i = 35 then planParLog T (L + rate) else if i = 37 then L + rate else if i = 36 then deep else rate
  have v : ∀ i, i ≠ 17 → i ≠ 30 → (Sym.var i).eval (atP.envAt k (gP m0 f) st.data) = BitVec.ofNat 64 (f i) := fun i h1 h2 ↦ by
    show gP m0 f i = _
    unfold gP
    rw [ite_eq_right h1, ite_eq_right h2]
  have dS : (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (L + rate)) (BitVec.ofNat 64 deep) = true then BitVec.ofNat 64 0 else BinOp.apply .sub .W64 (BitVec.ofNat 64 (L + rate)) (BitVec.ofNat 64 deep)) = BitVec.ofNat 64 (L + rate - deep) := by
    rw [ult_nat (by omega) (by omega)]
    by_cases h : L + rate < deep
    · rw [ite_eq_left (by simpa using h), show L + rate - deep = 0 by omega]
    · rw [ite_eq_right (by simpa using h), sub_nat (by omega) (by omega)]
  refine walk0 (g := gP m0 f) H hAr hS hp h.mid.kept wP rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial⟩ hr ⟨fun c1 l1 q1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr rbx)
    · exact .inr (.inr h.r13)
    · exact .inr (.inr r15)
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨rfl, rfl, by decide, ?_⟩
    rw [show (Sym.var 21).eval (atP.envAt k (gP m0 f) st.data) = BitVec.ofNat 64 rate from rfl, nat64 (by omega)]
    exact h.w16
  obtain ⟨M1, -, g1, -⟩ := leaf0 H hAr hS h.mid.kept rfl rfl l1 (f' := recFrame) (o := 8) rfl rfl (lim := []) (by decide +kernel) (by decide)
  have P1 := h.step M1 (by decide) ((g1 .r13 rfl).trans h.r13.symm) (g1 .r14 rfl)
  let X := max (planParLog T (L + rate)) (L + rate - deep)
  have hX : X < 64 := by omega
  have rcx1 : reg c1.data .rcx = BitVec.ofNat 64 X := by
    refine (g1 .rcx rfl).trans ?_
    refine Eq.trans ?_ (max_sel (by omega) (by omega))
    rw [← dS]
    rfl
  have r151 : reg c1.data .r15 = BitVec.ofNat 64 (max rate X) := by
    refine (g1 .r15 rfl).trans ?_
    refine Eq.trans ?_ (max_sel (by omega) (by omega))
    rw [show BitVec.ofNat 64 X = _ from (rcx1.symm.trans (g1 .rcx rfl))]
    rfl
  have hD : planDeepStart T (L + rate) 48 rate = max rate X := by rw [deep_start rfl, ← hdeep]
  have hDN : planDeepStart T (L + rate) 48 rate < L + rate := by rw [hD]; omega
  refine div0 H hAr hS hp P1.mid.kept (d := 2594) (x := 131072) (y := 48) div2594 (g1 .rax rfl) P1.r13 (g1 .rdx rfl) (by decide) (by decide) (by decide) l1.2.2 q1 fun c2 M2 rax2 rr2 pc2 q2 ↦ ?_
  have P2 := P1.step M2 (by decide) (rr2 _ (by decide) (by decide)) (rr2 _ (by decide) (by decide))
  have rcx2 : reg c2.data .rcx = BitVec.ofNat 64 X := (rr2 _ (by decide) (by decide)).trans rcx1
  have r152 : reg c2.data .r15 = BitVec.ofNat 64 (max rate X) := (rr2 _ (by decide) (by decide)).trans r151
  have rbx2 : reg c2.data .rbx = BitVec.ofNat 64 (L + rate) := (rr2 _ (by decide) (by decide)).trans (g1 .rbx rfl)
  -- the choice of the way
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, -, -⟩ := topo_readOk H hAr P2.mid.kept
  let e : Nat → Nat := fun i ↦ if i = 23 then perf else if i = 24 then eff else if i = 38 then X else if i = 39 then max rate X else if i = 37 then L + rate else if i = 20 then 2 ^ (L + 4) else rate
  have ev : ∀ i, i ≠ 17 → i ≠ 30 → (Sym.var i).eval (atD3.envAt k (gPT m0 e) c2.data) = BitVec.ofNat 64 (e i) := fun i h1 h2 ↦ by
    show gPT m0 e i = _
    unfold gPT
    rw [ite_eq_right h1, ite_eq_right h2]
  refine walkT H hAr hS hp (A := atD3) (f := e) P2.mid.kept wD3 rfl (W0 := [fw 16 (.var 21), fw 88 (.var 20)]) rfl rfl rfl rfl rfl ⟨perf, eff, t1, t2, rfl, rfl⟩ pc2 ?_ ?_ ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩ q2 fun hA ↦ ?_
  · intro p hp'
    simp only [atD3, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rax2
    · exact .inr rcx2
    · exact .inr r152
    · exact .inr rbx2
    · exact .inr P2.r13
    · exact .inr P2.r14
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine ⟨rfl, rfl, by decide, ?_⟩
      rw [ev 21 (by decide) (by decide), nat64 (show e 21 < 2 ^ 64 from (by omega : rate < 2 ^ 64))]
      exact P2.w16
    · refine ⟨rfl, rfl, by decide, ?_⟩
      rw [ev 20 (by decide) (by decide), nat64 (show e 20 < 2 ^ 64 from (by omega : 2 ^ (L + 4) < 2 ^ 64))]
      exact P2.w88
  have lf : ∀ {l : Leaf} {c : MachineState}, l.Holds (atD3.envAt k (gPT m0 e) c2.data) k c → l.S.reg .rsp = some (.ptr 0 8) → writesWithin l.S [] = true → l.S.reg .rbx = some (.var 37) → l.S.reg .rbp = some (.lit 2730) →
      l.S.reg .r13 = some (.lit 48) → l.S.reg .r14 = some (.var 22) → l.S.reg .r15 = some (.var 39) → l.S.reg .r8 = some (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) →
      PlanSt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own d L rate c.data ∧ reg c.data .rbx = BitVec.ofNat 64 (L + rate) ∧ reg c.data .rbp = BitVec.ofNat 64 2730 ∧ reg c.data .r15 = BitVec.ofNat 64 (planDeepStart T (L + rate) 48 rate) ∧
        reg c.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) := by
    intro l c hl h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨M3, g3, -⟩ := leafR H hAr hS P2.mid.kept hA hl (f' := recFrame) (o := 8) h1 rfl (lim := []) h2 (by decide)
    exact ⟨P2.step M3 (by decide) ((g3 _ h5).trans P2.r13.symm) ((g3 _ h6).trans P2.r14.symm), g3 _ h3, g3 _ h4, (g3 _ h7).trans (by rw [hD]; rfl), (g3 _ h8).trans (triple _)⟩
  refine ⟨fun c3 l3 _ ↦ ?_, fun c3 l3 _ ↦ ?_, fun c3 l3 q3 ↦ ?_, fun c3 l3 q3 ↦ ?_, fun c3 l3 q3 ↦ ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (max rate X)) (BitVec.ofNat 64 (max rate X))) (BitVec.ofNat 64 0) = true := l3.2.1.1
    rw [and_zero (by omega)] at h
    have := of_decide_eq_true h
    omega
  · exfalso
    have h : (CmpOp.apply .ult .W64 (BitVec.ofNat 64 (L + rate)) (BitVec.ofNat 64 (max rate X)) || CmpOp.apply .eq .W64 (BitVec.ofNat 64 (L + rate)) (BitVec.ofNat 64 (max rate X))) = true := l3.2.1.1
    rw [ult_nat (by omega) (by omega), eq_nat (by omega) (by omega)] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  · have h1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (L + rate)) (BitVec.ofNat 64 12) = true := l3.2.1.1
    have h2 : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 X)) = true := l3.2.1.2.2.2.1
    rw [ult_nat (by omega) (by omega)] at h1 h2
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    obtain ⟨P3, u1, u2, u3, u4⟩ := lf l3 rfl (by decide +kernel) rfl rfl rfl rfl rfl rfl
    have h12 := (l3.1.regs .r12 _ rfl)
    refine cont c3 P3.mid P3.w136 u1 u2 P3.r13 u3 u4 hDN (.inr ⟨l3.2.2, by rw [hD]; omega, (l3.1.regs .rax _ rfl).trans ?_, h12.trans ?_⟩) q3
    · rw [show planParLog T (L + rate) = 0 by unfold planParLog; rw [ite_eq_right (by omega)]]
      rfl
    · refine (sub_nat (a := L + rate) (b := max rate X) (by omega) (by omega)).trans ?_
      rw [show max rate X = rate by omega]
  · have h1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (L + rate)) (BitVec.ofNat 64 12) = false := l3.2.1.1
    have h2 : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 X)) = true := l3.2.1.2.2.2.1
    rw [ult_nat (by omega) (by omega)] at h1 h2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
    obtain ⟨M3, g3, -⟩ := leafR H hAr hS P2.mid.kept hA l3 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
    obtain ⟨n1, j, hj, n2⟩ := npo_val (perf := perf) (eff := eff) (by omega) (by omega)
    have c3pc : c3.pc = Kraken.label! log2L ∧ retOf c3.data = Host.addrOf (k + 2654) := l3.2.2
    refine log_call H hAr hS hpl (Mid.start M3.kept) hS2 hj (((g3 .rdi rfl).trans n1).trans (by rw [n2])) c3pc.1 q3 fun c4 M4 rax4 rr4 pc4 q4 ↦ ?_
    refine walk0 (g := gP m0 fun i ↦ if i = 34 then j else if i = 37 then L + rate else 3 * 2 ^ (L + 4)) H hAr hS hp M4.kept wT2 rfl rfl rfl rfl rfl rfl (pc4.trans c3pc.2) ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ q4 ⟨fun c5 l5 q5 ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atT2, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rax4)
      · exact .inr (.inr ((rr4 _ rfl).trans (g3 .rbx rfl)))
      · exact .inr (.inr ((rr4 _ rfl).trans ((g3 .r14 rfl).trans (triple _))))
    obtain ⟨M5, -, g5, -⟩ := leaf0 H hAr hS M4.kept rfl rfl l5 (f' := recFrame) (o := 8) rfl rfl (lim := []) (by decide +kernel) (by decide)
    have M := (P2.mid.trans M3).trans (M4.trans M5)
    have w3 : FrWord m0 136 (fr m0 1168).toNat c5.data := (M4.trans M5).word (M3.word P2.w136 (by decide) (by decide)) (by decide) (by decide)
    refine cont c5 ⟨⟨M.kept, M.frame.mono (by decide), M.same, M.sub⟩, M.state⟩ w3 (g5 .rbx rfl) ((g5 .rbp rfl).trans ((rr4 _ rfl).trans (g3 .rbp rfl))) ((g5 .r13 rfl).trans ((rr4 _ rfl).trans (g3 .r13 rfl)))
      ((g5 .r15 rfl).trans ((rr4 _ rfl).trans ((g3 .r15 rfl).trans (by rw [hD]; rfl)))) (g5 .r8 rfl) hDN (.inr ⟨l5.2.2, by rw [hD]; omega, (g5 .rax rfl).trans ?_, (g5 .r12 rfl).trans ((rr4 _ rfl).trans ((g3 .r12 rfl).trans ?_))⟩) q5
    · exact par_sel (N := L + rate) (T := T) (by omega) hN hj (by rw [t4]; exact n2)
    · refine (sub_nat (a := L + rate) (b := max rate X) (by omega) (by omega)).trans ?_
      rw [show max rate X = rate by omega]
  · have h2 : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 X)) = false := l3.2.1.1
    rw [ult_nat (by omega) (by omega)] at h2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
    obtain ⟨P3, u1, u2, u3, u4⟩ := lf l3 rfl (by decide +kernel) rfl rfl rfl rfl rfl rfl
    exact cont c3 P3.mid P3.w136 u1 u2 P3.r13 u3 u4 hDN (.inl ⟨l3.2.2, by rw [hD]; omega, P3.r14⟩) q3

/-- **The plan from the deep pass's layers** (directives 2551 to 2604 or 2719). -/
theorem plan_par (hpl : Placed log2Code kl) (hS2 : 24 + (recFrame + 8) ≤ S) {d : DataMem} {L rate deep : Nat} (h : PlanSt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own d L rate st.data) (hT : T < 2 ^ 56) (hL : 1 ≤ L) (hL' : L ≤ 30)
    (h1r : 1 ≤ rate) (hr' : rate ≤ 24) (hdeep : deep = if L ≤ 12 then 12 else 11) (rbx : reg st.data .rbx = BitVec.ofNat 64 L)
    (r15 : reg st.data .r15 = BitVec.ofNat 64 deep) (hpc : st.pc = Host.addrOf (k + 2551)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid0 d recFrame [(136, 144)] st'.data → FrWord m0 136 (fr m0 1168).toNat st'.data → reg st'.data .rbx = BitVec.ofNat 64 (L + rate) → reg st'.data .rbp = BitVec.ofNat 64 2730 →
      reg st'.data .r13 = BitVec.ofNat 64 48 → reg st'.data .r15 = BitVec.ofNat 64 (planDeepStart T (L + rate) 48 rate) → reg st'.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) → planDeepStart T (L + rate) 48 rate < L + rate →
      (st'.pc = Host.addrOf (k + 2604) ∧ rate < planDeepStart T (L + rate) 48 rate ∧ reg st'.data .r14 = BitVec.ofNat 64 rate ∨
        st'.pc = Host.addrOf (k + 2719) ∧ planDeepStart T (L + rate) 48 rate = rate ∧ reg st'.data .rax = BitVec.ofNat 64 (planParLog T (L + rate)) ∧ reg st'.data .r12 = BitVec.ofNat 64 (L + rate - rate)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hpw : 2 ^ (L + 4) < 2 ^ 35 := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, -, -⟩ := topo_readOk H hAr h.mid.kept
  let e : Nat → Nat := fun i ↦ if i = 23 then perf else if i = 24 then eff else if i = 19 then L else rate
  have hsum : BinOp.apply .add .W64 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 L) = BitVec.ofNat 64 (L + rate) := by rw [add_nat, Nat.add_comm]
  refine walkT H hAr hS hp (A := atF) (f := e) h.mid.kept wF rfl (W0 := [fw 16 (.var 21)]) rfl rfl rfl rfl rfl ⟨perf, eff, t1, t2, rfl, rfl⟩ hpc ?_ ?_ ⟨trivial, rfl, trivial⟩ hr fun hA ↦ ?_
  · intro p hp'
    simp only [atF, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr rbx
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨rfl, rfl, by decide, ?_⟩
    rw [show (Sym.var 21).eval (atF.envAt k (gPT m0 e) st.data) = BitVec.ofNat 64 rate from rfl, nat64 (by omega)]
    exact h.w16
  refine ⟨fun c1 l1 q1 ↦ ?_, fun c1 l1 q1 ↦ ?_, trivial⟩
  · have h1 : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 L)) (BitVec.ofNat 64 12) = true := l1.2.1.1
    rw [hsum, ult_nat (by omega) (by decide)] at h1
    have h1 := of_decide_eq_true h1
    obtain ⟨M1, g1, -⟩ := leafR H hAr hS h.mid.kept hA l1 (f' := recFrame) (o := 8) rfl rfl (lim := []) (by decide +kernel) (by decide)
    refine plan_tail H hAr hS hp hpl hS2 (h.step M1 (by decide) (g1 .r13 rfl) (g1 .r14 rfl)) hT hL hL' h1r hr' hdeep ((g1 .rax rfl).trans ?_) ((g1 .rbx rfl).trans hsum) ((g1 .r15 rfl).trans r15) l1.2.2 q1 cont
    rw [show planParLog T (L + rate) = 0 by unfold planParLog; rw [ite_eq_right (by omega)]]
    rfl
  · have h1 : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 L)) (BitVec.ofNat 64 12) = false := l1.2.1.1
    rw [hsum, ult_nat (by omega) (by decide)] at h1
    have h1 := of_decide_eq_false h1
    obtain ⟨M1, g1, -⟩ := leafR H hAr hS h.mid.kept hA l1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
    obtain ⟨n1, j, hj, n2⟩ := npo_val (perf := perf) (eff := eff) (by omega) (by omega)
    have c1pc : c1.pc = Kraken.label! log2L ∧ retOf c1.data = Host.addrOf (k + 2572) := l1.2.2
    refine log_call H hAr hS hpl (Mid.start M1.kept) hS2 hj (((g1 .rdi rfl).trans n1).trans (by rw [n2])) c1pc.1 q1 fun c2 M2 rax2 rr2 pc2 q2 ↦ ?_
    have P2 := h.step (M1.trans M2) (by decide) ((rr2 _ rfl).trans (g1 .r13 rfl)) ((rr2 _ rfl).trans (g1 .r14 rfl))
    refine walk0 (g := gP m0 fun i ↦ if i = 34 then j else L + rate) H hAr hS hp M2.kept wT1 rfl rfl rfl rfl rfl rfl (pc2.trans c1pc.2) ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ q2 ⟨fun c3 l3 q3 ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atT1, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rax2)
      · exact .inr (.inr ((rr2 _ rfl).trans ((g1 .rbx rfl).trans hsum)))
    obtain ⟨M3, -, g3, -⟩ := leaf0 H hAr hS M2.kept rfl rfl l3 (f' := recFrame) (o := 8) rfl rfl (lim := []) (by decide +kernel) (by decide)
    exact plan_tail H hAr hS hp hpl hS2 (P2.step M3 (by decide) (g3 .r13 rfl) (g3 .r14 rfl)) hT hL hL' h1r hr' hdeep ((g3 .rax rfl).trans (par_sel (N := L + rate) (T := T) (by omega) (by omega) hj (by rw [t4]; exact n2))) (g3 .rbx rfl)
      ((g3 .r15 rfl).trans ((rr2 _ rfl).trans ((g1 .r15 rfl).trans r15))) l3.2.2 q3 cont

omit H hAr hS hp in
theorem le12 : ∀ L < 64, (CmpOp.apply .ult .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 12) || CmpOp.apply .eq .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 12)) = decide (L ≤ 12) := by decide +kernel

/-- **The plan** (directives 2520 to 2604 or 2719), of `2 ^ L` rows of 48 words at the rate `rate`. -/
theorem plan_all (hpl : Placed log2Code kl) (hS2 : 24 + (recFrame + 8) ≤ S) {L rate : Nat} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hT : T < 2 ^ 56) (hL : 1 ≤ L) (hL' : L ≤ 30) (h1r : 1 ≤ rate)
    (hr' : rate ≤ 24) (rbx : reg st.data .rbx = BitVec.ofNat 64 4) (r13 : reg st.data .r13 = BitVec.ofNat 64 48) (r14 : reg st.data .r14 = BitVec.ofNat 64 rate) (r15 : reg st.data .r15 = fr m0 1168) (w88 : FrWord m0 88 (2 ^ (L + 4)) st.data)
    (w16 : FrWord m0 16 rate st.data) (hpc : st.pc = Host.addrOf (k + 2520)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid0 st.data.dmem recFrame [(136, 144)] st'.data → FrWord m0 136 (fr m0 1168).toNat st'.data → reg st'.data .rbx = BitVec.ofNat 64 (L + rate) → reg st'.data .rbp = BitVec.ofNat 64 2730 →
      reg st'.data .r13 = BitVec.ofNat 64 48 → reg st'.data .r15 = BitVec.ofNat 64 (planDeepStart T (L + rate) 48 rate) → reg st'.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) → planDeepStart T (L + rate) 48 rate < L + rate →
      (st'.pc = Host.addrOf (k + 2604) ∧ rate < planDeepStart T (L + rate) 48 rate ∧ reg st'.data .r14 = BitVec.ofNat 64 rate ∨
        st'.pc = Host.addrOf (k + 2719) ∧ planDeepStart T (L + rate) 48 rate = rate ∧ reg st'.data .rax = BitVec.ofNat 64 (planParLog T (L + rate)) ∧ reg st'.data .r12 = BitVec.ofNat 64 (L + rate - rate)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hpw : 2 ^ (L + 4) < 2 ^ 35 := Nat.pow_lt_pow_right (by decide) (by omega)
  -- the message's rows
  refine walk0 (g := gP m0 fun i ↦ if i = 18 then 4 else 2 ^ (L + 4)) H hAr hS hp hk wB rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun c1 l1 q1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atB, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rbx)
    · exact .inr (.inr r13)
    · exact .inr (.inl ⟨1168, rfl, r15⟩)
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨rfl, rfl, by decide, ?_⟩
    rw [show (Sym.var 20).eval (atB.envAt k (gP m0 fun i ↦ if i = 18 then 4 else 2 ^ (L + 4)) st.data) = BitVec.ofNat 64 (2 ^ (L + 4)) from rfl, nat64 (by omega)]
    exact w88
  obtain ⟨M1, f1, g1, p1⟩ := leaf0 H hAr hS hk rfl rfl l1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 144, 152)]) (by decide +kernel) (by decide)
  have c1pc : c1.pc = Kraken.label! log2L ∧ retOf c1.data = Host.addrOf (k + 2523) := l1.2.2
  have rdi1 : reg c1.data .rdi = BitVec.ofNat 64 (2 ^ L) := by
    refine (g1 .rdi rfl).trans ?_
    show BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ (L + 4))) (BitVec.ofNat 64 4) = _
    have h4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
    simp only [BinOp.apply, low_W64, ext_W64, h4]
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [nat64 hlt]
    show (BitVec.ofNat 64 (2 ^ (L + 4)) >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight, nat64 (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_cancel _ (by decide)]
  have w136 : FrWord m0 136 (fr m0 1168).toNat c1.data := by
    have := f1 (o := 136) (v := .ptr 0 1176) (by decide +kernel)
    rwa [show (Sym.ptr 0 1176) = Sym.ptr 0 ((1168 + 8 : Nat) : Int) from rfl, Reads.eval_ptr (k := k) (reads0 (A := atB) rfl rfl : Reads atB recFrame 8 S m0 st.data.dmem _ []) 1168] at this
  refine log_call H hAr hS hpl (Mid.start M1.kept) hS2 (by omega) rdi1 c1pc.1 q1 fun s1 N1 a1 v1 pc1 q1 ↦ ?_
  have M1' := M1.trans N1
  have P1 : PlanSt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own st.data.dmem L rate s1.data :=
    ⟨⟨⟨M1'.kept, M1'.frame.mono (by decide), M1'.same, M1'.sub⟩, M1'.state⟩, (v1 _ rfl).trans (g1 .r13 rfl), (v1 _ rfl).trans ((g1 .r14 rfl).trans r14), M1'.word w16 (by decide) (by decide), M1'.word w88 (by decide) (by decide),
      N1.word w136 (by decide) (by decide)⟩
  -- the cache's rows
  refine walk0 (g := gP m0 fun _ ↦ L) H hAr hS hp P1.mid.kept wL rfl rfl rfl rfl rfl rfl (pc1.trans c1pc.2) ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ q1 ⟨fun s2 l2 q2 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr a1)
    · exact .inr (.inr P1.r13)
  obtain ⟨M2, -, g2, -⟩ := leaf0 H hAr hS P1.mid.kept rfl rfl l2 (f' := recFrame) (o := 8) rfl rfl (lim := []) (by decide +kernel) (by decide)
  have P2 := P1.step M2 (by decide) ((g2 .r13 rfl).trans P1.r13.symm) (g2 .r14 rfl)
  refine div0 H hAr hS hp P2.mid.kept (d := 2528) (x := 262144) (y := 48) div2528 (g2 .rax rfl) P2.r13 (g2 .rdx rfl) (by decide) (by decide) (by decide) l2.2.2 q2 fun s3 M3 a3 v3 pc3 q3 ↦ ?_
  have P3 := P2.step M3 (by decide) (v3 _ (by decide) (by decide)) (v3 _ (by decide) (by decide))
  refine walk0 (g := gP m0 fun _ ↦ L) H hAr hS hp P3.mid.kept wD1 rfl rfl rfl rfl rfl rfl pc3 ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial, trivial⟩ q3 ⟨fun s4 l4 q4 ↦ ?_, fun s4 l4 q4 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atD1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr a3)
    · exact .inr (.inr ((v3 _ (by decide) (by decide)).trans (g2 .rbx rfl)))
    · exact .inr (.inr P3.r13)
  all_goals
    obtain ⟨M4, -, g4, -⟩ := leaf0 H hAr hS P3.mid.kept rfl rfl l4 (f' := recFrame) (o := 8) rfl rfl (lim := []) (by decide +kernel) (by decide)
    have P4 := P3.step M4 (by decide) ((g4 .r13 rfl).trans P3.r13.symm) (g4 .r14 rfl)
  · have h1 : (CmpOp.apply .ult .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 12) || CmpOp.apply .eq .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 12)) = decide (L ≤ 12) := le12 L (by omega)
    have h2 := h1.symm.trans l4.2.1.1
    exact plan_par H hAr hS hp hpl hS2 P4 hT hL hL' h1r hr' (ite_eq_left (of_decide_eq_true h2)).symm (g4 .rbx rfl) (g4 .r15 rfl) l4.2.2 q4 cont
  · have h1 : (CmpOp.apply .ult .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 12) || CmpOp.apply .eq .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 12)) = decide (L ≤ 12) := le12 L (by omega)
    have h2 := h1.symm.trans l4.2.1.1
    refine div0 H hAr hS hp P4.mid.kept (d := 2543) (x := 131072) (y := 48) div2543 (g4 .rax rfl) P4.r13 (g4 .rdx rfl) (by decide) (by decide) (by decide) l4.2.2 q4 fun s5 M5 a5 v5 pc5 q5 ↦ ?_
    have P5 := P4.step M5 (by decide) (v5 _ (by decide) (by decide)) (v5 _ (by decide) (by decide))
    refine walk0 (g := gP m0 fun _ ↦ 0) H hAr hS hp P5.mid.kept wD2 rfl rfl rfl rfl rfl rfl pc5 ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ q5 ⟨fun s6 l6 q6 ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atD2, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr a5)
      · exact .inr (.inr ((v5 _ (by decide) (by decide)).trans (g4 .rcx rfl)))
      · exact .inr (.inr P5.r13)
    obtain ⟨M6, -, g6, -⟩ := leaf0 H hAr hS P5.mid.kept rfl rfl l6 (f' := recFrame) (o := 8) rfl rfl (lim := []) (by decide +kernel) (by decide)
    have P6 := P5.step M6 (by decide) ((g6 .r13 rfl).trans P5.r13.symm) (g6 .r14 rfl)
    exact plan_par H hAr hS hp hpl hS2 P6 hT hL hL' h1r hr' (ite_eq_right (of_decide_eq_false h2)).symm ((g6 .rbx rfl).trans ((v5 _ (by decide) (by decide)).trans (g4 .rbx rfl))) (g6 .r15 rfl) l6.2.2 q6 cont

end

#guard_axioms plan_all

end

end ProverAsm.Whir.Rec.Commit
