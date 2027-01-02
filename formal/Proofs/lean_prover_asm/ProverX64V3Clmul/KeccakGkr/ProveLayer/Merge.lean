module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Heap
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
public import ProverX64V3Clmul.KeccakGkr.Skip.EffectOut
import ProverAsm.Heavy

/-!
# `prove_layer`'s merge of the slots of `skip_sums` (x86-64)

After the dispatch (`2689`), `map_reduce_with_state` allocates the identity (`65` sums of seven words, zero),
and for each full slot frees the job's state (the three weight vectors and the box), xors the slot's sums
into the total, and frees the slot's sums; an empty slot is skipped.

The walks: a slot's head (`2713`), its blocks' reads and frees (`2717`, `2727`, `2733`, `2740`), the xor
loop (`2744`, `2750`), the sums' free (`2765`, `2771`), the next slot (`2709`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.Trace (writesIn eval_load)

set_option Elab.async false

@[expose] public section

/-- The merge's cuts. -/
abbrev mgCuts : List Nat := [2709, 2713, 2717, 2727, 2733, 2740, 2750, 2765, 2772] ++ coldCuts

def mA : SState := initRo [1] [74480, 32] [fr16, (.r14, .ptr 1 0)]
def mB : SState := gS "free" [74480, 32, 96] [1, 2] [fr16, (.r14, .ptr 1 0)] [] [(.load 1 0 8, 2, -30016)]
def mC : SState := gS "free" [74480, 96] [1] [fr16, (.r12, .ptr 1 (-30016))] [] []
/-- One sum of seven words of the slot's, and the total's. -/
def mG : SState := initRo [0] [56, 56] [(.rcx, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rdx) (.reg .r13), 1, 0), (.bin .add .W64 (.reg .r13) (.reg .rdx), 1, 0)]

end

public section

sym_walk kmA := run code jumpTargets (mgCuts.erase 2713) 2713 mA
sym_walk kmB := run code jumpTargets (mgCuts.erase 2717) 2717 mB
sym_walk kmC := run code jumpTargets (mgCuts.erase 2727) 2727 mC
sym_walk kmD := run code jumpTargets (mgCuts.erase 2733) 2733 mC
sym_walk kmE := run code jumpTargets (mgCuts.erase 2740) 2740 suD
sym_walk kmF := run code jumpTargets mgCuts 2744 suD
sym_walk kmG := run code jumpTargets mgCuts 2750 mG
sym_walk kmH := run code jumpTargets (mgCuts.erase 2765) 2765 suD
sym_walk kmI := run code jumpTargets mgCuts 2771 (init [])
sym_walk kmJ := run code jumpTargets (mgCuts.erase 2709) 2709 (init [])

/-- The slot is empty. -/
abbrev emC : SBool := .cmp .eq .W64 (.load 1 8 8) (.lit 18446744073709551615)
/-- A `Vec`'s capacity is zero. -/
abbrev capC (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)
/-- The next sum's offset. -/
abbrev nxS : Sym := .bin .add .W64 (.lit 56) (.reg .rdx)

@[expose] def okMA (lf : Leaf) : Bool :=
  decide (lf.S.mem = []) && decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR [.rbp, .rbx, .r12, .r13] lf.S &&
    decide (lf.S.reg .r14 = some (.ptr 1 0)) &&
    ((decide (lf.stop = .at 2709) && decide ((emC, true) ∈ lf.conds)) ||
      (decide (lf.stop = .at 2717) && decide ((emC, false) ∈ lf.conds) &&
        decide (lf.S.reg .r15 = some (.load 1 8 8))))

@[expose] def okMB (lf : Leaf) : Bool :=
  decide ((capC 2 0, true) ∈ lf.conds) && decide (lf.stop = .at 2727) ||
    (decide (lf.stop = .call "free" 2727) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      keepR [.rbp, .rbx, .r13, .r15] lf.S && decide (lf.S.reg .r14 = some (.ptr 1 0)) &&
      decide (lf.S.reg .rdi = some (.load 2 8 8)) && decide (lf.S.reg .r12 = some (.load 1 0 8)) &&
      wroteAt 0 48 8 (.load 1 16 8) lf.S.mem && wroteAt 0 80 8 (.load 1 24 8) lf.S.mem &&
      keepsBy 0 74480 [(0, 16), (48, 56), (80, 88)] lf.S.mem)

/-- A walk to the free of a weight vector, whose header is at offset `o` of the box's headers. -/
@[expose] def okHdr (o r : Nat) (rs : List Reg64) (ex : SState → Bool) (lf : Leaf) : Bool :=
  decide ((capC 1 o, true) ∈ lf.conds) && decide (lf.stop = .at r) ||
    (decide (lf.stop = .call "free" r) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      keepR (.rbp :: rs) lf.S && decide (lf.S.reg .r12 = some (.ptr 1 (-30016))) &&
      decide (lf.S.reg .rdi = some (.load 1 (o + 8) 8)) && keepsBy 0 74480 [(0, 16)] lf.S.mem && ex lf.S)

@[expose] def okMC : Leaf → Bool := okHdr 24 2733 [.rbx, .r13, .r14, .r15] fun _ ↦ true
@[expose] def okMD : Leaf → Bool := okHdr 48 2740 [.r13, .r14, .r15] fun S ↦ decide (S.reg .rbx = some (.label "free"))

@[expose] def okME (lf : Leaf) : Bool :=
  decide (lf.stop = .callAt (.reg .rbx) 2744) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    keepR [.rbp, .rbx, .r13, .r14, .r15] lf.S && decide (lf.S.reg .rdi = some (.reg .r12)) &&
    keepsBy 0 74480 [(0, 16)] lf.S.mem

@[expose] def okMF (lf : Leaf) : Bool :=
  decide (lf.stop = .at 2750) && decide (lf.S.mem = []) && decide (lf.S.reg .rsp = some (.ptr 0 16)) &&
    keepR [.rbp, .r13, .r14, .r15] lf.S && decide (lf.S.reg .r8 = some (.reg .rbx)) &&
    decide (lf.S.reg .rax = some (.bin .mul .W64 (.load 0 80 8) (.lit 56))) &&
    decide (lf.S.reg .rcx = some (.load 0 48 8)) && decide (lf.S.reg .rdi = some (.load 0 48 8)) &&
    decide (lf.S.reg .rdx = some (.lit 0))

@[expose] def okMG (lf : Leaf) : Bool :=
  decide ((.cmp .eq .W64 (.reg .rax) (.reg .rdx), true) ∈ lf.conds) && decide (lf.stop = .at 2765) ||
    (writesIn [1] lf.S && keepR [.rbp, .rax, .r8, .r13, .r14, .r15, .rdi, .rsp] lf.S &&
      decide (lf.S.reg .rcx = some (.ptr 0 56)) && decide (lf.S.reg .rdx = some nxS) &&
      (List.range 7).all (fun t ↦ wroteAt 1 (8 * t) 8 (.bin .xor .W64 (.load 1 (8 * t) 8) (.load 0 (8 * t) 8)) lf.S.mem) &&
      ((decide (lf.stop = .at 2750) && decide ((.not (.cmp .eq .W64 nxS (.lit 3640)), true) ∈ lf.conds)) ||
        (decide (lf.stop = .at 2765) && decide ((.not (.cmp .eq .W64 nxS (.lit 3640)), false) ∈ lf.conds))))

@[expose] def okMH (lf : Leaf) : Bool :=
  decide ((zC .r15, true) ∈ lf.conds) && decide (lf.stop = .at 2709) ||
    (decide (lf.stop = .callAt (.reg .r8) 2771) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      keepR [.rbp, .r13, .r14, .rdi] lf.S && decide (lf.S.reg .rbx = some (.load 0 176 8)) &&
      keepsBy 0 74480 [(0, 16)] lf.S.mem)

@[expose] def okMI (lf : Leaf) : Bool :=
  decide (lf.stop = .at 2709) && decide (lf.S.mem = []) && keepR [.rbp, .rsp, .rbx, .r13, .r14] lf.S

@[expose] def okMJ (lf : Leaf) : Bool :=
  decide (lf.S.mem = []) && keepR [.rbp, .rsp, .rbx, .r13] lf.S &&
    decide (lf.S.reg .r14 = some (.bin .sub .W64 (.reg .r14) (.lit 18446744073709551488))) &&
    ((decide (lf.stop = .at 2772) &&
        decide ((.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 18446744073709551488)) (.reg .rbx), true) ∈ lf.conds)) ||
      (decide (lf.stop = .at 2713) &&
        decide ((.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 18446744073709551488)) (.reg .rbx), false) ∈ lf.conds)))

theorem okMA_run : ∃ lv, run code jumpTargets (mgCuts.erase 2713) 2713 mA = some lv ∧ lv.all okMA = true :=
  ⟨_, kmA, by heavy_decide⟩
theorem okMB_run : ∃ lv, run code jumpTargets (mgCuts.erase 2717) 2717 mB = some lv ∧ lv.all okMB = true :=
  ⟨_, kmB, by heavy_decide⟩
theorem okMC_run : ∃ lv, run code jumpTargets (mgCuts.erase 2727) 2727 mC = some lv ∧ lv.all okMC = true :=
  ⟨_, kmC, by heavy_decide⟩
theorem okMD_run : ∃ lv, run code jumpTargets (mgCuts.erase 2733) 2733 mC = some lv ∧ lv.all okMD = true :=
  ⟨_, kmD, by heavy_decide⟩
theorem okME_run : ∃ lv, run code jumpTargets (mgCuts.erase 2740) 2740 suD = some lv ∧ lv.all okME = true :=
  ⟨_, kmE, by heavy_decide⟩
theorem okMF_run : ∃ lv, run code jumpTargets mgCuts 2744 suD = some lv ∧ lv.all okMF = true :=
  ⟨_, kmF, by heavy_decide⟩
theorem okMG_run : ∃ lv, run code jumpTargets mgCuts 2750 mG = some lv ∧ lv.all okMG = true :=
  ⟨_, kmG, by heavy_decide⟩
theorem okMH_run : ∃ lv, run code jumpTargets (mgCuts.erase 2765) 2765 suD = some lv ∧ lv.all okMH = true :=
  ⟨_, kmH, by heavy_decide⟩
theorem okMI_run : ∃ lv, run code jumpTargets mgCuts 2771 (init []) = some lv ∧ lv.all okMI = true :=
  ⟨_, kmI, by heavy_decide⟩
theorem okMJ_run : ∃ lv, run code jumpTargets (mgCuts.erase 2709) 2709 (init []) = some lv ∧ lv.all okMJ = true :=
  ⟨_, kmJ, by heavy_decide⟩

/-! ## The xor of a slot's sums into the total -/

/-- `65` sums of seven words, xored. -/
@[expose] def xorT (v tv : ℕ → ℕ → BitVec 64) (n t : ℕ) : BitVec 64 := v n t ^^^ tv n t

/-- The sums' words at `Q`. -/
@[expose] def QAt (d : DataMem) (Q : BitVec 64) (v : ℕ → ℕ → BitVec 64) : Prop := ∀ n < 65, TotAt d Q n (v n)

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 : MachineData}
  {σ : RtState}

/-- **The xor loop** from its turn `j`: the slot's sums at `B`, the caller's; the total at `Q`, a live block. -/
theorem xor_loop (hp : Placed code k) {B Q : BitVec 64} {v tv : ℕ → ℕ → BitVec 64}
    (hBX : ∀ q, InRange B 3640 q → X q) (hBN : NoWrap B 3640) (hB : QAt m0.dmem B tv)
    (hQl : (Q, 3640) ∈ σ.live) (hQo : ∀ q, InRange Q 3640 q → ¬ X q ∧ ¬ skipK.Stk c q) (f : Nat) :
    ∀ {j : Nat} {st : MachineState}, 65 = j + f + 1 → st.pc = Host.addrOf (k + 2750) →
      LSt c 16 X dr m0 σ st.data →
      (∀ n < 65, TotAt st.data.dmem Q n (if n < j then xorT v tv n else v n)) →
      reg st.data .rax = BitVec.ofNat 64 3640 → reg st.data .rcx = B + BitVec.ofNat 64 (56 * j) →
      reg st.data .rdx = BitVec.ofNat 64 (56 * j) → reg st.data .r13 = Q →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2765) ∧ LSt c 16 X dr m0 σ st'.data ∧
        QAt st'.data.dmem Q (xorT v tv) ∧
        ∀ r ∈ [Reg64.r8, .r13, .r14, .r15, .rdi], reg st'.data r = reg st.data r) st := by
  induction f with
  | zero | succ f ih =>
    intro j st hjf hpc L hT hax hcx hdx h13
    obtain ⟨hQM, hQN, -, -⟩ := L.live hQl
    have hQN : Q.toNat + 3640 ≤ 2 ^ 64 := hQN
    unfold NoWrap at hBN
    have hQj : (Q + BitVec.ofNat 64 (56 * j)).toNat = Q.toNat + 56 * j := toNat_add_ofNat _ _ (by omega)
    have hBj : (B + BitVec.ofNat 64 (56 * j)).toNat = B.toNat + 56 * j := toNat_add_ofNat _ _ (by omega)
    have hQin : ∀ q, InRange (Q + BitVec.ofNat 64 (56 * j)) 56 q → InRange Q 3640 q := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
      rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
    have hBin : ∀ q, InRange (B + BitVec.ofNat 64 (56 * j)) 56 q → InRange B 3640 q := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
      rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
    let env : Env := { Env.ofMachine st.data [(B + BitVec.ofNat 64 (56 * j), 56), (Q + BitVec.ofNat 64 (56 * j), 56)]
      with roRegions := [0] }
    have hb1 : env.regions[1]? = some (Q + BitVec.ofNat 64 (56 * j), 56) := rfl
    have hNB : NoWrap (B + BitVec.ofNat 64 (56 * j)) 56 := by unfold NoWrap; omega
    have hNQ : NoWrap (Q + BitVec.ofNat 64 (56 * j)) 56 := by unfold NoWrap; omega
    have hwf : env.WFRo := (Env.wf_of (env := env)
      ⟨⟨fun i hi ↦ (L.keep _ (hBX _ (hBin _ (inRange_of_lt _ hi)))).2.1, hNB⟩,
        ⟨fun i hi ↦ (L.live_byte hQl (hQin _ (inRange_of_lt _ hi))).1, hNQ⟩, trivial⟩
      (List.pairwise_cons.mpr ⟨fun e he ↦ by
        rw [List.mem_singleton] at he; subst he
        exact apart_of_off hNQ hNB (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hq' ↦
          (hQo q (hQin q hq)).1 (hBX q (hBin q hq')), List.pairwise_singleton _ _⟩)).toWFRo
    have hadd : ∀ a b : BitVec 64, BinOp.apply .add .W64 a b = a + b := fun a b ↦ by
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
    have hm0 : Match env mG st.data := match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨hcx.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨by
        show BinOp.apply .add .W64 (reg st.data .rdx) (reg st.data .r13) = _
        rw [hadd, hdx, h13, BitVec.add_comm]; exact (BitVec.add_zero _).symm, by
        show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .rdx) = _
        rw [hadd, hdx, h13]; exact (BitVec.add_zero _).symm, trivial⟩
    obtain ⟨lv, hw, hall⟩ := okMG_run
    refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st1 h' ↦ ?_
    · have := List.all_eq_true.mp hall lf hlf
      simp only [okMG, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | ⟨-, h | h⟩
      · rw [h.2]; trivial
      · rw [h.1]; trivial
      · rw [h.1]; trivial
    obtain ⟨hm1, hcs, hpc1⟩ := h'
    have hl := List.all_eq_true.mp hall lf hlf
    simp only [okMG, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    rcases hl with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨hwi, hkr⟩, hcx1⟩, hdx1⟩, hws⟩, hst⟩
    · have h0 := mem_of_allOf hcs hc
      have : CmpOp.apply .eq .W64 (reg st.data .rax) (reg st.data .rdx) = true := h0
      rw [hax, hdx, ProverX64V3Clmul.Trace.eq_apply (by decide) (by omega), decide_eq_true_eq] at this
      omega
    have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
    have hout : ∀ q, ¬ InRange (Q + BitVec.ofNat 64 (56 * j)) 56 q →
        st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      ProverX64V3Clmul.Trace.get?_of_unwritten hm1 hwf hwi fun r hr b sz hb' hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb'; cases hb'; exact hq hin
    have L1 : LSt c 16 X dr m0 σ st1.data :=
      L.writesD (D := InRange Q 3640) (fun _ h ↦ h) ((kr .rsp (by simp)).trans L.rsp) (hm1.df.trans L.df) (kr .rbp (by simp)) (hm1.kept_ro hwf) (fun q hq ↦ hout q fun h ↦ hq (.inr (hQin q h)))
        (fun q hq ↦ ⟨(hQo q hq).1, (hQo q hq).2, (L.live_byte hQl hq).2.1, (L.live_byte hQl hq).2.2,
          (L.live_byte hQl hq).1⟩)
        fun i hi _ ↦ hout _ fun h ↦ (hQo _ (hQin _ h)).2 (L.fr.frame_stack hi)
    have hT1 : ∀ n < 65, TotAt st1.data.dmem Q n (if n < j + 1 then xorT v tv n else v n) := fun n hn t ht ↦ by
      by_cases hnj : n = j
      · subst hnj
        rw [ite_eq_left (Nat.lt_succ_self n)]
        have h1 := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write hb1 (o := 8 * t) (n := 8) (by omega)
          (wroteAt_get (List.all_eq_true.mp hws t (List.mem_range.mpr ht))))
        rw [add_add_ofNat] at h1
        have e1 : env.load 1 (8 * t) 8 = v n t := by
          refine (eval_load (r := 1) (v := (v n t).toNat) ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
          have := hT n hn t ht
          rw [ite_eq_right (Nat.lt_irrefl n)] at this
          show WordAt st.data.dmem (Q + BitVec.ofNat 64 (56 * n) + BitVec.ofNat 64 (8 * t)) 8 _
          rw [add_add_ofNat]; exact this
        have e2 : env.load 0 (8 * t) 8 = tv n t := by
          refine (eval_load (r := 0) (v := (tv n t).toNat) ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
          show WordAt st.data.dmem (B + BitVec.ofNat 64 (56 * n) + BitVec.ofNat 64 (8 * t)) 8 _
          rw [add_add_ofNat]
          exact L.wordX (fun i hi ↦ hBX _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega))) (hB n hn t ht)
        have e3 : (Sym.bin .xor .W64 (.load 1 (8 * t) 8) (.load 0 (8 * t) 8)).eval env = xorT v tv n t := by
          show BinOp.apply .xor .W64 (env.load 1 (8 * t) 8) (env.load 0 (8 * t) 8) = _
          rw [e1, e2]
          simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, xorT]
        rwa [e3] at h1
      · have h0 := hT n hn t ht
        rw [show (if n < j + 1 then xorT v tv n else v n) = if n < j then xorT v tv n else v n by
          by_cases h : n < j
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]]
        refine h0.of_agree fun i hi ↦ hout _ fun h ↦ ?_
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hQj, add_add_ofNat, toNat_add_ofNat _ _ (by omega)] at h
        omega
    have hdx2 : reg st1.data .rdx = BitVec.ofNat 64 (56 * (j + 1)) := (hm1.regs .rdx _ hdx1).trans (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (reg st.data .rdx) = _
      rw [hdx, ProverX64V3Clmul.Trace.add_ofNat_apply, show 56 + 56 * j = 56 * (j + 1) by omega])
    have hcx2 : reg st1.data .rcx = B + BitVec.ofNat 64 (56 * (j + 1)) := (hm1.regs .rcx _ hcx1).trans (by
      show B + BitVec.ofNat 64 (56 * j) + BitVec.ofInt 64 56 = _
      rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, add_add_ofNat, show 56 * j + 56 = 56 * (j + 1) by omega])
    have hne : (SBool.not (.cmp .eq .W64 nxS (.lit 3640))).eval env = !decide (j + 1 = 65) := by
      show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (reg st.data .rdx)) (BitVec.ofNat 64 3640)) = _
      rw [hdx, ProverX64V3Clmul.Trace.add_ofNat_apply, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
      congr 1
      exact decide_eq_decide.mpr (by omega)
    have hkeep : ∀ r ∈ [Reg64.r8, .r13, .r14, .r15, .rdi], reg st1.data r = reg st.data r := fun r hr ↦
      kr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
    rcases hst with ⟨hs1, hc⟩ | ⟨hs1, hc⟩
    · rw [hs1] at hpc1
      have := hne.symm.trans (mem_of_allOf hcs hc)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      first
        | exact absurd (by omega) this
        | exact (ih (j := j + 1) (by omega) hpc1 L1 hT1 ((kr .rax (by simp)).trans hax) hcx2 hdx2
            ((kr .r13 (by simp)).trans h13)).mono fun st' ⟨h1, h2, h3, h4⟩ ↦
              ⟨h1, h2, h3, fun r hr ↦ (h4 r hr).trans (hkeep r hr)⟩
    · rw [hs1] at hpc1
      have := hne.symm.trans (mem_of_allOf hcs hc)
      simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      refine .done _ ⟨hpc1, L1, fun n hn ↦ ?_, hkeep⟩
      have := hT1 n hn
      rwa [ite_eq_left (by omega)] at this

/-! ## A full slot -/

/-- The frame's ranges the merge writes. -/
abbrev mgDr : List (Nat × Nat) := [(0, 16), (48, 56), (80, 88)]

omit [Host] in
theorem nodup_mid {α : Type} {a c : List α} {b : α} (h : (a ++ b :: c).Nodup) :
    (a ++ c).Nodup ∧ ∀ x ∈ a ++ c, x ∈ a ++ b :: c ∧ x ≠ b := by
  have h' := List.nodup_middle.mp h
  rw [List.nodup_cons] at h'
  refine ⟨h'.2, fun x hx ↦ ⟨?_, fun he ↦ h'.1 (he ▸ hx)⟩⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)

omit [Host] in
theorem free_pc [Kraken.Labels] {v : BitVec 64} (h : v = (Kraken.label! "free").toBitVec) : Int64.ofBitVec v = Kraken.label! "free" := by
  rw [h]; rfl

omit [Host] in
theorem box_neg (a : BitVec 64) : a + BitVec.ofNat 64 30016 + BitVec.ofInt 64 (-30016) = a := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 30016 + BitVec.ofInt 64 (-30016) = 0#64 by decide, BitVec.add_zero]

omit [Host] in
theorem eval_load64 [Kraken.Labels] {env : Env} {r off : Nat} {x : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 x.toNat) : env.load r off 8 = x :=
  (eval_load h).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

omit [Host] in
theorem cap_absurd [Kraken.Labels] {env : Env} {r o : Nat} (h : env.load r o 8 = 1600#64)
    (h' : (capC r o).eval env = true) : False := by
  have h1 : CmpOp.apply .eq .W64 (env.load r o 8) (BitVec.ofNat 64 0) = true := h'
  rw [h] at h1
  exact absurd h1 (by decide)

/-- The box's three vector headers. -/
@[expose] def hdrW (pl : Place) (j : ℕ) : BitVec 64 :=
  [1600#64, pl.wb 0, 1600#64, 1600#64, pl.wb 1, 1600#64, 1600#64, pl.wb 2, 1600#64].getD j 0

/-- **A weight vector freed**: vector `m` of the box, its header at `24 m`. -/
theorem hdr_free (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si) {cuts : List Nat}
    {i r m : Nat} {rs : List Reg64} {ex : SState → Bool} (hm3 : m < 3)
    (hrun : ∃ lv, run code jumpTargets cuts i mC = some lv ∧ lv.all (okHdr (24 * m) r rs ex) = true)
    {pl : Place} {a b : List (BitVec 64 × Nat)} {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (H : Hp c 16 X (a ++ (pl.wb m, wBytes) :: b) dr m0 σ st.data) (hnd : (a ++ (pl.wb m, wBytes) :: b).Nodup)
    (hbx : (pl.box, boxBytes) ∈ a ++ (pl.wb m, wBytes) :: b)
    (hhdr : ∀ j < 9, WordAt st.data.dmem (pl.box + BitVec.ofNat 64 30016 + BitVec.ofNat 64 (8 * j)) 8 (hdrW pl j).toNat)
    (h12 : reg st.data .r12 = pl.box) (hrs : ∀ r ∈ rs, calleeSaved r = true) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + r) ∧ ∃ σ',
      Adv c X (a ++ (pl.wb m, wBytes) :: b) (a ++ b) [(0, 16)] σ st.data σ' st'.data ∧
      (∀ r ∈ rs, reg st'.data r = reg st.data r) ∧ reg st'.data .r12 = pl.box ∧
      ∃ (S : SState) (env : Env), ex S = true ∧ ∀ r v, calleeSaved r = true → S.reg r = some v →
        reg st'.data r = v.eval env) st := by
  have hfG : "free" ∈ runtimeSyms := by decide
  have hreg : ∀ x ∈ [(pl.box + BitVec.ofNat 64 30016, 96)], Reg1 c st.data x := fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst hx
    exact H.region hbx (Nat.succ_pos _) (Nat.le_refl _)
  have hwf := H.ls.wfG hfG (ro := [1]) (ret := (Host.addrOf (k + r)).toBitVec) hreg (by
    intro j hj; simp only [List.length_singleton] at hj; obtain rfl : j = 0 := by omega
    decide)
  have hm : Match (LEnv st.data c ([(pl.box + BitVec.ofNat 64 30016, 96)] ++ [(gotAddr "free", 8)]) [2, 1]
      (Host.addrOf (k + r)).toBitVec) mC st.data :=
    gS_match (rs := [(pl.box + BitVec.ofNat 64 30016, 96)]) (ss := [96]) (ro := [1]) ⟨rfl, trivial⟩ rfl
      ⟨H.ls.rsp, h12.trans (box_neg _).symm, trivial⟩ trivial trivial (H.ls.regGot hfG).2
  obtain ⟨lv, hw, hall⟩ := hrun
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okHdr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.2]; trivial
    · rw [h.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okHdr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hr12⟩, hdi⟩, hko⟩, hex⟩
  · refine (cap_absurd ?_ (mem_of_allOf hcs hc)).elim
    refine eval_load64 (r := 1) ?_
    have := hhdr (3 * m) (by omega)
    rw [show 8 * (3 * m) = 24 * m by omega, show hdrW pl (3 * m) = 1600#64 by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> rfl] at this
    exact this
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  obtain ⟨-, hsub⟩ := nodup_mid hnd
  refine H.walkFree hSi hfree (H.step hm1 hwf rfl rfl rfl hwi hko (dr' := [(0, 16)]) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr))
    hpc1.1 hpc1.2 (b := (pl.wb m, wBytes)) ((hm1.regs .rdi _ hdi).trans (eval_load64 (r := 1) ?_)) (by simp) hsub
    fun st2 σ2 hpc2 hr2 hA _ ↦ .done _ ⟨hpc2, σ2, hA, fun r hr ↦ (hr2 r (hrs r hr)).trans (kr r (List.mem_cons_of_mem _ hr)),
      (hr2 .r12 (by decide)).trans ((hm1.regs .r12 _ hr12).trans (box_neg _)),
      lf.S, _, hex, fun r v hc hv ↦ (hr2 r hc).trans (hm1.regs r v hv)⟩
  have := hhdr (3 * m + 1) (by omega)
  rw [show 8 * (3 * m + 1) = 24 * m + 8 by omega, show hdrW pl (3 * m + 1) = pl.wb m by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> rfl] at this
  exact this

/-- **A full slot's first free** (`2717` to `2727`): the slot's words read, the sums' pointer and count spilled. -/
theorem slot_first (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si)
    {pl : Place} {b : List (BitVec 64 × Nat)} {p : BitVec 64} {sz o : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 2717))
    (H : Hp c 16 X ([(pl.box, boxBytes)] ++ (pl.wb 0, wBytes) :: b) dr m0 σ st.data)
    (hnd : ([(pl.box, boxBytes)] ++ (pl.wb 0, wBytes) :: b).Nodup)
    (hpL : (p, sz) ∈ [(pl.box, boxBytes)] ++ (pl.wb 0, wBytes) :: b) (ho : o + 32 ≤ sz)
    (hslot : WordsAt st.data.dmem (p + BitVec.ofNat 64 o) 4 fun t ↦ [pl.box, 65#64, pl.buf, 65#64].getD t 0)
    (hhdr : ∀ j < 9, WordAt st.data.dmem (pl.box + BitVec.ofNat 64 30016 + BitVec.ofNat 64 (8 * j)) 8 (hdrW pl j).toNat)
    (h14 : reg st.data .r14 = p + BitVec.ofNat 64 o) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2727) ∧ ∃ σ',
      Adv c X ([(pl.box, boxBytes)] ++ (pl.wb 0, wBytes) :: b) ([(pl.box, boxBytes)] ++ b) mgDr σ st.data σ' st'.data ∧
      (∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st'.data r = reg st.data r) ∧ reg st'.data .r12 = pl.box ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 48) 8 pl.buf.toNat ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 80) 8 65) st := by
  have hfG : "free" ∈ runtimeSyms := by decide
  have hbx : (pl.box, boxBytes) ∈ [(pl.box, boxBytes)] ++ (pl.wb 0, wBytes) :: b := by simp
  have hreg : ∀ x ∈ [(p + BitVec.ofNat 64 o, 32), (pl.box + BitVec.ofNat 64 30016, 96)], Reg1 c st.data x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact H.region hpL (Nat.succ_pos _) ho
    · exact H.region hbx (Nat.succ_pos _) (Nat.le_refl _)
  have hwf := H.ls.wfG hfG (ro := [1, 2]) (ret := (Host.addrOf (k + 2727)).toBitVec) hreg (by
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide)
  set env := LEnv st.data c ([(p + BitVec.ofNat 64 o, 32), (pl.box + BitVec.ofNat 64 30016, 96)] ++
    [(gotAddr "free", 8)]) [3, 1, 2] (Host.addrOf (k + 2727)).toBitVec with henv
  have hbx0 : env.load 1 0 8 = pl.box := eval_load64 (r := 1) (hslot 0 (by decide))
  have hm : Match env mB st.data :=
    gS_match (rs := [(p + BitVec.ofNat 64 o, 32), (pl.box + BitVec.ofNat 64 30016, 96)]) (ss := [32, 96]) (ro := [1, 2])
      ⟨rfl, rfl, trivial⟩ rfl ⟨H.ls.rsp, h14.trans (BitVec.add_zero _).symm, trivial⟩ trivial
      ⟨hbx0.trans (box_neg _).symm, trivial⟩ (H.ls.regGot hfG).2
  obtain ⟨lv, hw, hall⟩ := okMB_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okMB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.2]; trivial
    · rw [h.1.1.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okMB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hr14⟩, hdi⟩, hr12⟩, w48⟩, w80⟩, hko⟩
  · exact (cap_absurd (eval_load64 (r := 2) (hhdr 0 (by decide))) (mem_of_allOf hcs hc)).elim
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  have hW48 : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 48) 8 pl.buf.toNat := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write (r := 0) (o := 48) (n := 8) rfl
      (by decide) (wroteAt_get w48))
    exact (congrArg (fun x : BitVec 64 ↦ WordAt st1.data.dmem (c.base + BitVec.ofNat 64 48) 8 x.toNat)
      (eval_load64 (r := 1) (hslot 2 (by decide)))).mp this
  have hW80 : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 80) 8 65 := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write (r := 0) (o := 80) (n := 8) rfl
      (by decide) (wroteAt_get w80))
    exact (congrArg (fun x : BitVec 64 ↦ WordAt st1.data.dmem (c.base + BitVec.ofNat 64 80) 8 x.toNat)
      (eval_load64 (r := 1) (hslot 3 (by decide)))).mp this
  obtain ⟨-, hsub⟩ := nodup_mid hnd
  refine H.walkFree hSi hfree (H.step hm1 hwf rfl rfl rfl hwi hko (dr' := mgDr) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr))
    hpc1.1 hpc1.2 (b := (pl.wb 0, wBytes)) ((hm1.regs .rdi _ hdi).trans (eval_load64 (r := 2) (hhdr 1 (by decide))))
    (by simp) hsub fun st2 σ2 hpc2 hr2 hA hfw ↦ .done _ ⟨hpc2, σ2, hA, fun r hr ↦ ?_,
      (hr2 .r12 (by decide)).trans ((hm1.regs .r12 _ hr12).trans hbx0), hfw (by decide) (by decide) hW48,
      hfw (by decide) (by decide) hW80⟩
  refine (hr2 r ((by decide : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], calleeSaved r = true) r hr)).trans ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact kr _ (by simp)
  · exact kr _ (by simp)
  · exact ((hm1.regs .r14 _ hr14).trans (BitVec.add_zero _)).trans h14.symm
  · exact kr _ (by simp)

/-- The box's headers, while it is a block. -/
theorem hdr_keep {r : Nat} {Ls : List (BitVec 64 × Nat)} {m : MachineData} {pl : Place} (H : Hp c r X Ls dr m0 σ m)
    (hb : (pl.box, boxBytes) ∈ Ls)
    (h : ∀ j < 9, WordAt m0.dmem (pl.box + BitVec.ofNat 64 30016 + BitVec.ofNat 64 (8 * j)) 8 (hdrW pl j).toNat) :
    ∀ j < 9, WordAt m.dmem (pl.box + BitVec.ofNat 64 30016 + BitVec.ofNat 64 (8 * j)) 8 (hdrW pl j).toNat := fun j hj ↦ by
  have := h j hj
  rw [add_add_ofNat] at this ⊢
  exact H.word hb (show 30016 + 8 * j + 8 ≤ 30112 by omega) this

/-- The walk's environment with the frame only. -/
theorem suD_match {m : MachineData} (L : LSt c 16 X dr m0 σ m) (ret : BitVec 64) :
    Match (LEnv m c [] [] ret) suD m ∧ (LEnv m c [] [] ret).WFRo :=
  ⟨match_ofMachine ⟨rfl, trivial⟩ ⟨L.rsp, trivial⟩ trivial trivial trivial, L.wf (rs := []) (ro := []) (by simp) (by simp)⟩

/-- **The box freed** (`2740` to `2744`), through `rbx`. -/
theorem box_free (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si)
    {pl : Place} {b : List (BitVec 64 × Nat)} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2740))
    (H : Hp c 16 X ([] ++ (pl.box, boxBytes) :: b) dr m0 σ st.data) (hnd : ([] ++ (pl.box, boxBytes) :: b).Nodup)
    (hbx : reg st.data .rbx = (Kraken.label! "free").toBitVec) (h12 : reg st.data .r12 = pl.box) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2744) ∧ ∃ σ',
      Adv c X ([] ++ (pl.box, boxBytes) :: b) ([] ++ b) [(0, 16)] σ st.data σ' st'.data ∧
      ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st'.data r = reg st.data r) st := by
  obtain ⟨hm, hwf⟩ := suD_match H.ls (Host.addrOf (k + 2744)).toBitVec
  obtain ⟨lv, hw, hall⟩ := okME_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okME, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1]; rfl
  obtain ⟨hm1, -, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okME, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hdi⟩, hko⟩ := hl
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  obtain ⟨-, hsub⟩ := nodup_mid hnd
  refine H.walkFree hSi hfree (H.step hm1 hwf rfl rfl rfl hwi hko (dr' := [(0, 16)]) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr))
    (hpc1.1.trans (free_pc hbx)) hpc1.2 (b := (pl.box, boxBytes)) ((hm1.regs .rdi _ hdi).trans h12) (by simp) hsub
    fun st2 σ2 hpc2 hr2 hA _ ↦ .done _ ⟨hpc2, σ2, hA, fun r hr ↦
      (hr2 r ((by decide : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], calleeSaved r = true) r hr)).trans (kr r (List.mem_cons_of_mem _ hr))⟩

/-- **The sums freed** (`2765` to `2709`), through `r8`; `rbx` is the end of the slots again. -/
theorem buf_free (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si)
    {pl : Place} {b : List (BitVec 64 × Nat)} {e : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2765))
    (H : Hp c 16 X ([] ++ (pl.buf, totBytes) :: b) dr m0 σ st.data) (hnd : ([] ++ (pl.buf, totBytes) :: b).Nodup)
    (h8 : reg st.data .r8 = (Kraken.label! "free").toBitVec) (h15 : reg st.data .r15 = 65#64)
    (hdi0 : reg st.data .rdi = pl.buf) (hend : WordAt st.data.dmem (c.base + BitVec.ofNat 64 176) 8 e.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2709) ∧ ∃ σ',
      Adv c X ([] ++ (pl.buf, totBytes) :: b) ([] ++ b) [(0, 16)] σ st.data σ' st'.data ∧
      reg st'.data .rbx = e ∧ ∀ r ∈ [Reg64.r13, .r14], reg st'.data r = reg st.data r) st := by
  obtain ⟨hm, hwf⟩ := suD_match H.ls (Host.addrOf (k + 2771)).toBitVec
  obtain ⟨lv, hw, hall⟩ := okMH_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okMH, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.2]; trivial
    · rw [h.1.1.1.1.1]; rfl
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okMH, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hbx⟩, hko⟩
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15)) (BitVec.ofNat 64 0) = true :=
      mem_of_allOf hcs hc
    rw [h15] at h1
    exact absurd h1 (by decide)
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  obtain ⟨-, hsub⟩ := nodup_mid hnd
  refine H.walkFree hSi hfree (H.step hm1 hwf rfl rfl rfl hwi hko (dr' := [(0, 16)]) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr))
    (hpc1.1.trans (free_pc h8)) hpc1.2 (b := (pl.buf, totBytes)) ((kr .rdi (by simp)).trans hdi0) (by simp) hsub
    fun st2 σ2 hpc2 hr2 hA _ ↦ ?_
  have kr2 : ∀ r ∈ [Reg64.r13, .r14], reg st2.data r = reg st.data r := fun r hr ↦
    (hr2 r ((by decide : ∀ r ∈ [Reg64.r13, .r14], calleeSaved r = true) r hr)).trans
      (kr r (List.mem_cons_of_mem _ (List.mem_append_left [Reg64.rdi] hr)))
  have hb2 : reg st2.data .rbx = e := (hr2 .rbx (by decide)).trans ((hm1.regs .rbx _ hbx).trans (eval_load64 (r := 0) hend))
  obtain ⟨lv', hw', hall'⟩ := okMI_run
  refine walk_cases hp (env := Env.ofMachine st2.data []) hw' (Env.wf_of (env := Env.ofMachine st2.data []) trivial .nil).toWFRo (fun lf hlf ↦ ?_) hpc2 (match_ofMachine trivial trivial trivial trivial trivial)
    fun lf hlf st3 h' ↦ ?_
  · have := List.all_eq_true.mp hall' lf hlf
    simp only [okMI, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1]; trivial
  obtain ⟨hm3, -, hpc3⟩ := h'
  have hl := List.all_eq_true.mp hall' lf hlf
  simp only [okMI, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨hs3, hme⟩, hkr3⟩ := hl
  rw [hs3] at hpc3
  have kr3 := keepR_get hkr3 hm3 (m := st2.data) fun _ ↦ rfl
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro (Env.wf_of (env := Env.ofMachine st2.data []) trivial .nil).toWFRo hme
  exact .done _ ⟨hpc3, σ2, ⟨hA.hp.to (hA.hp.ls.same ((kr3 .rsp (by simp)).trans hA.hp.ls.rsp) (hm3.df.trans hA.hp.ls.df) (kr3 .rbp (by simp)) hd),
    hA.sub, hA.th, hA.live, hA.back, fun x hx hn hs q hq ↦ by rw [hd]; exact hA.cont x hx hn hs q hq⟩,
    (kr3 .rbx (by simp)).trans hb2, fun r hr ↦ (kr3 r (List.mem_cons_of_mem _ (List.mem_append_right [Reg64.rsp, .rbx] hr))).trans (kr2 r hr)⟩

/-- **A slot's memory**: empty, or full with the placement `pl` and the sums `tv`. -/
@[expose] def MSlot (d : DataMem) (a : BitVec 64) : Option Place → (ℕ → ℕ → BitVec 64) → Prop
  | none, _ => WordAt d (a + BitVec.ofNat 64 8) 8 18446744073709551615
  | some pl, tv => WordsAt d a 4 (fun t ↦ [pl.box, 65#64, pl.buf, 65#64].getD t 0) ∧
      (∀ j < 9, WordAt d (pl.box + BitVec.ofNat 64 30016 + BitVec.ofNat 64 (8 * j)) 8 (hdrW pl j).toNat) ∧ QAt d pl.buf tv

theorem Adv.mono {dr' : List (Nat × Nat)} {Ls Ls' : List (BitVec 64 × Nat)} {m m' : MachineData} {σ' : RtState}
    (h : Adv c X Ls Ls' dr σ m σ' m') (hs : ∀ ab ∈ dr, ab ∈ dr') : Adv c X Ls Ls' dr' σ m σ' m' :=
  ⟨⟨h.hp.ls.mono_dr hs, h.hp.live, h.hp.offX⟩, h.sub, h.th, h.live, h.back, h.cont⟩

/-- **A full slot merged** (`2717` to `2709`): its state's four blocks freed, its sums `tv` xored into the total
at `Q`, its sums freed. -/
theorem merge_full (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si)
    {pl : Place} {Ls : List (BitVec 64 × Nat)} {v tv : ℕ → ℕ → BitVec 64} {p Q e : BitVec 64} {sz o : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2717))
    (H : Hp c 16 X (pl.blocks ++ Ls) dr m0 σ st.data) (hnd : (pl.blocks ++ Ls).Nodup)
    (hpL : (p, sz) ∈ Ls) (ho : o + 32 ≤ sz) (hslot : MSlot st.data.dmem (p + BitVec.ofNat 64 o) (some pl) tv)
    (hend : WordAt st.data.dmem (c.base + BitVec.ofNat 64 176) 8 e.toNat)
    (hQl : (Q, 3640) ∈ σ.live) (hQo : ∀ q, InRange Q 3640 q → ¬ XL X (pl.blocks ++ Ls) q ∧ ¬ skipK.Stk c q)
    (hT : QAt st.data.dmem Q v)
    (h13 : reg st.data .r13 = Q) (h14 : reg st.data .r14 = p + BitVec.ofNat 64 o) (h15 : reg st.data .r15 = 65#64) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2709) ∧ ∃ σ',
      Hp c 16 X Ls mgDr st.data σ' st'.data ∧ QAt st'.data.dmem Q (xorT v tv) ∧ SameThreads σ σ' ∧
      (∀ x ∈ σ.live, x ∉ pl.blocks ++ Ls → x ∈ σ'.live) ∧ (∀ x ∈ σ'.live, x ∈ σ.live) ∧
      reg st'.data .rbx = e ∧ reg st'.data .r13 = Q ∧ reg st'.data .r14 = p + BitVec.ofNat 64 o) st := by
  obtain ⟨hs4, hhdr, htv⟩ := hslot
  have hQn : (Q, 3640) ∉ pl.blocks ++ Ls := fun h ↦
    (hQo Q (by unfold InRange; simp)).1 (.inr ⟨_, h, by unfold InRange; simp⟩)
  have hQS : ∀ q, InRange (Q, 3640).1 (Q, 3640).2 q → ¬ skipK.Stk c q := fun q hq ↦ (hQo q hq).2
  have n0 : ([(pl.box, boxBytes)] ++ (pl.wb 0, wBytes) ::
      ([(pl.wb 1, wBytes), (pl.wb 2, wBytes), (pl.buf, totBytes)] ++ Ls)).Nodup := hnd
  have n1 : ([(pl.box, boxBytes)] ++ (pl.wb 1, wBytes) :: ([(pl.wb 2, wBytes), (pl.buf, totBytes)] ++ Ls)).Nodup :=
    (nodup_mid n0).1
  have n2 : ([(pl.box, boxBytes)] ++ (pl.wb 2, wBytes) :: ([(pl.buf, totBytes)] ++ Ls)).Nodup := (nodup_mid n1).1
  have n3 : ([] ++ (pl.box, boxBytes) :: ([(pl.buf, totBytes)] ++ Ls)).Nodup := (nodup_mid n2).1
  have n4 : ([] ++ (pl.buf, totBytes) :: Ls).Nodup := (nodup_mid n3).1
  have hmono : ∀ ab ∈ [((0 : Nat), 16)], ab ∈ mgDr := by simp
  refine (slot_first hp hSi hfree (b := [(pl.wb 1, wBytes), (pl.wb 2, wBytes), (pl.buf, totBytes)] ++ Ls) hpc H n0
    (by simp [hpL]) ho hs4 hhdr h14).bind fun st1 ⟨pc1, σ1, A1, r1, hbox1, f48, f80⟩ ↦ ?_
  have hh1 := hdr_keep A1.hp (by simp) hhdr
  refine (hdr_free hp hSi hfree (m := 1) (a := [(pl.box, boxBytes)]) (by decide) okMC_run pc1 A1.hp n1 (by simp) hh1 hbox1
    (by decide)).bind fun st2 ⟨pc2, σ2, A2, r2, hbox2, _⟩ ↦ ?_
  have hh2 := hdr_keep A2.hp (by simp) hh1
  refine (hdr_free hp hSi hfree (m := 2) (a := [(pl.box, boxBytes)]) (by decide) okMD_run pc2 A2.hp n2 (by simp) hh2 hbox2
    (by decide)).bind fun st3 ⟨pc3, σ3, A3, r3, hbox3, S3, env3, hex, hS3⟩ ↦ ?_
  have hbx3 : reg st3.data .rbx = (Kraken.label! "free").toBitVec := hS3 .rbx _ rfl (of_decide_eq_true hex)
  refine (box_free hp hSi hfree (b := [(pl.buf, totBytes)] ++ Ls) pc3 A3.hp n3 hbx3 hbox3).bind
    fun st4 ⟨pc4, σ4, A4, r4⟩ ↦ ?_
  have A : Adv c X (pl.blocks ++ Ls) ([] ++ ([(pl.buf, totBytes)] ++ Ls)) mgDr σ st.data σ4 st4.data :=
    ((A1.trans (A2.mono hmono)).trans (A3.mono hmono)).trans (A4.mono hmono)
  have hkw : ∀ {o v : Nat}, 16 ≤ o → o + 8 ≤ 74480 → WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 v →
      WordAt st4.data.dmem (c.base + BitVec.ofNat 64 o) 8 v := fun {o v} h16 ho hw ↦ by
    refine ((A2.trans A3).trans A4).hp.ls.word ho (fun i hi ab hab ↦ ?_) hw
    rw [List.mem_singleton] at hab; subst hab
    simp only; omega
  have hT4 : QAt st4.data.dmem Q v := fun n hn t ht ↦ (hT n hn t ht).of_agree fun i hi ↦
    A.cont (Q, 3640) hQl hQn hQS _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega))
  have hQ4 : (Q, 3640) ∈ σ4.live := A.live _ hQl hQn
  -- `2744`: the loop's registers
  obtain ⟨hm, hwf⟩ := suD_match A.hp.ls (Host.addrOf (k + 2744)).toBitVec
  obtain ⟨lv, hw, hall⟩ := okMF_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) pc4 hm fun lf hlf st5 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okMF, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1.1]; trivial
  obtain ⟨hm5, -, hpc5⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okMF, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs5, hme⟩, hsp⟩, hkr⟩, hr8⟩, hax⟩, hcx⟩, hdi⟩, hdx⟩ := hl
  rw [hs5] at hpc5
  have kr := keepR_get hkr hm5 (m := st4.data) fun _ ↦ rfl
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq_ro hwf hme
  have L5 := (A.hp.ls.same (r' := 16) (hm5.regs .rsp _ hsp) (hm5.df.trans A.hp.ls.df) (kr .rbp (by simp)) hd5).rebase
  have w48 : (Sym.load 0 48 8).eval (LEnv st4.data c [] [] (Host.addrOf (k + 2744)).toBitVec) = pl.buf :=
    eval_load64 (r := 0) (hkw (by decide) (by decide) f48)
  have w80 : (Sym.load 0 80 8).eval (LEnv st4.data c [] [] (Host.addrOf (k + 2744)).toBitVec) = 65#64 :=
    eval_load64 (r := 0) (hkw (by decide) (by decide) f80)
  have hbM : (pl.buf, totBytes) ∈ [] ++ ([(pl.buf, totBytes)] ++ Ls) := by simp
  have htv5 : QAt st5.data.dmem pl.buf tv := fun n hn t ht ↦ by
    have := htv n hn t ht
    rw [hd5]
    exact A.hp.word hbM (show 56 * n + 8 * t + 8 ≤ 3640 by omega) this
  refine (xor_loop (v := v) (tv := tv) hp (B := pl.buf) (Q := Q) (fun q hq ↦ .inr ⟨_, hbM, hq⟩)
    (A.hp.ls.live (A.hp.live _ hbM)).2.1 htv5 hQ4 (fun q hq ↦ ⟨fun h ↦ (hQo q hq).1 (h.imp_right fun ⟨x, hx, h⟩ ↦
      ⟨x, A.sub x hx, h⟩), (hQo q hq).2⟩) 64 (j := 0) rfl hpc5 L5 (fun n hn ↦ ?_) ?_ ?_ ((hm5.regs .rdx _ hdx).trans rfl)
      (((kr .r13 (by simp)).trans (r4 .r13 (by simp))).trans ((r3 .r13 (by simp)).trans ((r2 .r13 (by simp)).trans
        ((r1 .r13 (by simp)).trans h13))))).bind fun st6 ⟨pc6, L6, T6, r6⟩ ↦ ?_
  · rw [ite_eq_right (Nat.not_lt_zero n), hd5]; exact hT4 n hn
  · refine (hm5.regs .rax _ hax).trans ?_
    show BinOp.apply .mul .W64 ((Sym.load 0 80 8).eval _) (BitVec.ofNat 64 56) = _
    rw [w80]; decide
  · refine ((hm5.regs .rcx _ hcx).trans w48).trans ?_
    simp
  have H5 : Hp c 16 X ([] ++ (pl.buf, totBytes) :: Ls) mgDr st.data σ4 st5.data :=
    A.hp.to (A.hp.ls.same (r' := 16) (hm5.regs .rsp _ hsp) (hm5.df.trans A.hp.ls.df) (kr .rbp (by simp)) hd5)
  have H6 : Hp c 16 X ([] ++ (pl.buf, totBytes) :: Ls) mgDr st.data σ4 st6.data :=
    H5.trans ⟨L6, H5.live, H5.offX⟩ (fun _ h ↦ h) (fun _ h ↦ h) hmono
  have rr : ∀ r ∈ [Reg64.r13, .r14, .r15], reg st6.data r = reg st.data r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact (((r6 _ (by simp)).trans (kr _ (by simp))).trans (r4 _ (by simp))).trans
        ((r3 _ (by simp)).trans ((r2 _ (by simp)).trans (r1 _ (by simp))))
  have hend1 : WordAt st6.data.dmem (c.base + BitVec.ofNat 64 176) 8 e.toNat :=
    H6.ls.word (by decide) (by unfold OffR; simp; omega) hend
  refine (buf_free hp hSi hfree (b := Ls) (e := e) pc6 H6 n4 ((r6 .r8 (by simp)).trans ((hm5.regs .r8 _ hr8).trans
    ((r4 .rbx (by simp)).trans hbx3))) ((rr .r15 (by simp)).trans h15)
    ((r6 .rdi (by simp)).trans ((hm5.regs .rdi _ hdi).trans w48)) hend1).mono fun st7 ⟨pc7, σ7, A7, hb7, r7⟩ ↦
    ⟨pc7, σ7, H6.trans A7.hp A7.sub (fun _ h ↦ h) hmono, fun n hn t ht ↦ (T6 n hn t ht).of_agree fun i hi ↦
      A7.cont (Q, 3640) hQ4 (fun h ↦ hQn (A.sub _ h)) hQS _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)),
      ⟨A7.th.1.trans A.th.1, A7.th.2.trans A.th.2⟩, fun x hx hn ↦ A7.live x (A.live x hx hn) fun h ↦ hn (A.sub x h),
      fun x hx ↦ A.back x (A7.back x hx), hb7,
      (r7 .r13 (by simp)).trans ((rr .r13 (by simp)).trans h13), (r7 .r14 (by simp)).trans ((rr .r14 (by simp)).trans h14)⟩

/-! ## The slots in turn -/

/-- The blocks of `f` slots from slot `i`. -/
@[expose] def mBlocks (pl : ℕ → Option Place) : ℕ → ℕ → List (BitVec 64 × Nat)
  | _, 0 => []
  | i, f + 1 => ((pl i).map Place.blocks).getD [] ++ mBlocks pl (i + 1) f

/-- The total after `f` slots from slot `i`. -/
@[expose] def mTotal (pl : ℕ → Option Place) (tv : ℕ → ℕ → ℕ → BitVec 64) : ℕ → ℕ → (ℕ → ℕ → BitVec 64) → ℕ → ℕ → BitVec 64
  | _, 0, v => v
  | i, f + 1, v => mTotal pl tv (i + 1) f (if (pl i).isSome then xorT v (tv i) else v)

omit [Host] in
theorem cmp_eq64 [Kraken.Labels] (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a = b) := by
  have := ProverX64V3Clmul.Trace.eq_apply a.isLt b.isLt
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq] at this
  exact this.trans (decide_eq_decide.mpr BitVec.toNat_inj)

/-- **To the next slot** (`2709`), or past the last. -/
theorem slot_next (hp : Placed code k) {Ls : List (BitVec 64 × Nat)} {p : BitVec 64} {T i : Nat}
    (hN : NoWrap p (128 * T)) (hi : i < T) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2709))
    (H : Hp c 16 X Ls dr m0 σ st.data) (hbx : reg st.data .rbx = p + BitVec.ofNat 64 (128 * T))
    (h14 : reg st.data .r14 = p + BitVec.ofNat 64 (128 * i)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = if i + 1 = T then Host.addrOf (k + 2772) else Host.addrOf (k + 2713)) ∧
      Hp c 16 X Ls dr m0 σ st'.data ∧ st'.data.dmem = st.data.dmem ∧ reg st'.data .rbx = reg st.data .rbx ∧
      reg st'.data .r13 = reg st.data .r13 ∧ reg st'.data .r14 = p + BitVec.ofNat 64 (128 * (i + 1))) st := by
  have hwf : (Env.ofMachine st.data []).WFRo := (Env.wf_of (env := Env.ofMachine st.data []) trivial .nil).toWFRo
  obtain ⟨lv, hw, hall⟩ := okMJ_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc (match_ofMachine trivial trivial trivial trivial trivial)
    fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okMJ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h | h <;> · rw [h.1]; trivial
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okMJ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨hme, hkr⟩, hr14⟩, hst⟩ := hl
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hme
  have hn : BinOp.apply .sub .W64 (reg st.data .r14) (BitVec.ofNat 64 18446744073709551488) =
      p + BitVec.ofNat 64 (128 * (i + 1)) := by
    rw [h14]
    have : ∀ a b : BitVec 64, BinOp.apply .sub .W64 a b = a - b := fun a b ↦ by
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
    rw [this, BitVec.sub_eq_add_neg, show -BitVec.ofNat 64 18446744073709551488 = BitVec.ofNat 64 128 by decide, add_add_ofNat,
      show 128 * i + 128 = 128 * (i + 1) by omega]
  have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 18446744073709551488)) (.reg .rbx)).eval
      (Env.ofMachine st.data []) = decide (i + 1 = T) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .r14) (BitVec.ofNat 64 18446744073709551488))
      (reg st.data .rbx) = _
    rw [hn, hbx, cmp_eq64]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h2 := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp h)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
    unfold NoWrap at hN
    omega
  refine .done _ ⟨?_, H.to (H.ls.same ((kr .rsp (by simp)).trans H.ls.rsp) (hm1.df.trans H.ls.df) (kr .rbp (by simp)) hd), hd, kr .rbx (by simp),
    kr .r13 (by simp), (hm1.regs .r14 _ hr14).trans hn⟩
  rcases hst with ⟨hs, h⟩ | ⟨hs, h⟩
  · have := hc.symm.trans (mem_of_allOf hcs h)
    rw [decide_eq_true_eq] at this
    rw [hs] at hpc1
    rw [ite_eq_left this]; exact hpc1
  · have := hc.symm.trans (mem_of_allOf hcs h)
    rw [decide_eq_false_iff_not] at this
    rw [hs] at hpc1
    rw [ite_eq_right this]; exact hpc1

/-- **A slot's head** (`2713`): an empty slot is skipped. -/
theorem slot_head (hp : Placed code k) {Ls : List (BitVec 64 × Nat)} {p : BitVec 64} {sz o : Nat}
    {pl : Option Place} {tv : ℕ → ℕ → BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2713))
    (H : Hp c 16 X Ls dr m0 σ st.data) (hpL : (p, sz) ∈ Ls) (ho : o + 32 ≤ sz)
    (hs : MSlot st.data.dmem (p + BitVec.ofNat 64 o) pl tv)
    (h14 : reg st.data .r14 = p + BitVec.ofNat 64 o) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = if pl.isSome then Host.addrOf (k + 2717) else Host.addrOf (k + 2709)) ∧
      Hp c 16 X Ls dr m0 σ st'.data ∧ st'.data.dmem = st.data.dmem ∧ reg st'.data .rbx = reg st.data .rbx ∧
      reg st'.data .r13 = reg st.data .r13 ∧ reg st'.data .r14 = reg st.data .r14 ∧
      (pl.isSome → reg st'.data .r15 = 65#64)) st := by
  have hR := H.region hpL (o := o) (n := 32) (Nat.succ_pos _) ho
  have hwf := H.ls.wf (rs := [(p + BitVec.ofNat 64 o, 32)]) (ro := [1]) (ret := 0) (fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst hx; exact hR) (by
    intro j hj; simp only [List.length_singleton] at hj; obtain rfl : j = 0 := by omega
    decide)
  have hm : Match (LEnv st.data c [(p + BitVec.ofNat 64 o, 32)] [1] 0) mA st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨H.ls.rsp, h14.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  obtain ⟨lv, hw, hall⟩ := okMA_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okMA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h | h
    · rw [h.1]; trivial
    · rw [h.1.1]; trivial
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okMA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨hme, hsp⟩, hkr⟩, hr14⟩, hst⟩ := hl
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hme
  have hH := H.to (H.ls.same (r' := 16) (hm1.regs .rsp _ hsp) (hm1.df.trans H.ls.df) (kr .rbp (by simp)) hd)
  have h14' : reg st1.data .r14 = reg st.data .r14 := ((hm1.regs .r14 _ hr14).trans (BitVec.add_zero _)).trans h14.symm
  have hload : (LEnv st.data c [(p + BitVec.ofNat 64 o, 32)] [1] 0).load 1 8 8 =
      if pl.isSome then 65#64 else 18446744073709551615#64 := by
    cases pl with
    | none => exact eval_load64 (r := 1) hs
    | some pl => exact eval_load64 (r := 1) (hs.1 1 (by decide))
  have hc : emC.eval (LEnv st.data c [(p + BitVec.ofNat 64 o, 32)] [1] 0) = !pl.isSome := by
    show CmpOp.apply .eq .W64 (Env.load _ 1 8 8) (BitVec.ofNat 64 18446744073709551615) = _
    rw [hload]
    cases pl.isSome <;> decide
  refine .done _ ⟨?_, hH, hd, kr .rbx (by simp), kr .r13 (by simp), h14', fun hpl ↦ ?_⟩
  · rcases hst with ⟨hs1, h⟩ | ⟨⟨hs1, h⟩, -⟩
    · have := hc.symm.trans (mem_of_allOf hcs h)
      rw [Bool.not_eq_true'] at this
      rw [hs1] at hpc1; rw [this]; exact hpc1
    · have := hc.symm.trans (mem_of_allOf hcs h)
      rw [Bool.not_eq_false'] at this
      rw [hs1] at hpc1; rw [this]; exact hpc1
  · rcases hst with ⟨hs1, h⟩ | ⟨⟨hs1, h⟩, h15⟩
    · have := hc.symm.trans (mem_of_allOf hcs h)
      rw [hpl] at this; cases this
    · refine (hm1.regs .r15 _ h15).trans (hload.trans ?_)
      rw [hpl]; rfl

/-- **One turn of the merge** (`2713` to `2713` or `2772`): slot `i`'s blocks freed, a full slot's sums xored
into the total at `Q`. -/
theorem merge_turn (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si)
    {pl : ℕ → Option Place} {tv : ℕ → ℕ → ℕ → BitVec 64} {p Q : BitVec 64} {T : Nat} (hN : NoWrap p (128 * T)) {f : Nat}
    {i : Nat} {v : ℕ → ℕ → BitVec 64} {st : MachineState} (hT : T = i + (f + 1))
    (hpc : st.pc = Host.addrOf (k + 2713)) (H : Hp c 16 X (mBlocks pl i (f + 1) ++ [(p, 128 * T)]) mgDr m0 σ st.data)
    (hnd : (mBlocks pl i (f + 1) ++ [(p, 128 * T)]).Nodup)
    (hsi : MSlot st.data.dmem (p + BitVec.ofNat 64 (128 * i)) (pl i) (tv i))
    (hend : WordAt st.data.dmem (c.base + BitVec.ofNat 64 176) 8 (p + BitVec.ofNat 64 (128 * T)).toNat)
    (hQl : (Q, 3640) ∈ σ.live)
    (hQo : ∀ q, InRange Q 3640 q → ¬ XL X (mBlocks pl i (f + 1) ++ [(p, 128 * T)]) q ∧ ¬ skipK.Stk c q)
    (hQ : QAt st.data.dmem Q v) (hbx : reg st.data .rbx = p + BitVec.ofNat 64 (128 * T)) (h13 : reg st.data .r13 = Q)
    (h14 : reg st.data .r14 = p + BitVec.ofNat 64 (128 * i)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = if i + 1 = T then Host.addrOf (k + 2772) else Host.addrOf (k + 2713)) ∧
      ∃ σ', Hp c 16 X (mBlocks pl (i + 1) f ++ [(p, 128 * T)]) mgDr st.data σ' st'.data ∧
        QAt st'.data.dmem Q (if (pl i).isSome then xorT v (tv i) else v) ∧ SameThreads σ σ' ∧
        (∀ x ∈ σ.live, x ∉ mBlocks pl i (f + 1) ++ [(p, 128 * T)] → x ∈ σ'.live) ∧ (∀ x ∈ σ'.live, x ∈ σ.live) ∧
        reg st'.data .rbx = p + BitVec.ofNat 64 (128 * T) ∧ reg st'.data .r13 = Q ∧
        reg st'.data .r14 = p + BitVec.ofNat 64 (128 * (i + 1))) st := by
  have hpL : (p, 128 * T) ∈ mBlocks pl i (f + 1) ++ [(p, 128 * T)] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
  refine (slot_head hp hpc H hpL (o := 128 * i) (by omega) hsi h14).bind
    fun st1 ⟨pc1, H1, d1, b1, r13, r14, r15⟩ ↦ ?_
  -- to `2709` with the slot's blocks gone
  have key : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2709) ∧ ∃ σ',
      Hp c 16 X (mBlocks pl (i + 1) f ++ [(p, 128 * T)]) mgDr st.data σ' st'.data ∧
      QAt st'.data.dmem Q (if (pl i).isSome then xorT v (tv i) else v) ∧ SameThreads σ σ' ∧
      (∀ x ∈ σ.live, x ∉ mBlocks pl i (f + 1) ++ [(p, 128 * T)] → x ∈ σ'.live) ∧ (∀ x ∈ σ'.live, x ∈ σ.live) ∧
      reg st'.data .rbx = p + BitVec.ofNat 64 (128 * T) ∧ reg st'.data .r13 = Q ∧
      reg st'.data .r14 = p + BitVec.ofNat 64 (128 * i)) st1 := by
    cases hpl : pl i with
    | none =>
      rw [hpl] at pc1
      have e : mBlocks pl i (f + 1) = mBlocks pl (i + 1) f := by
        show ((pl i).map Place.blocks).getD [] ++ _ = _
        rw [hpl]; rfl
      rw [e] at H H1 ⊢
      exact .done _ ⟨pc1, σ, ⟨((H.ls.rebase).same H1.ls.rsp H1.ls.df (H1.ls.rbp.trans H.ls.rbp.symm) d1).mono_dr (by simp), H.live, H.offX⟩, by rw [d1]; exact hQ,
        ⟨rfl, rfl⟩, fun _ h _ ↦ h, fun _ h ↦ h, b1.trans hbx, r13.trans h13, r14.trans h14⟩
    | some q =>
      rw [hpl] at pc1 hsi r15
      have e : mBlocks pl i (f + 1) ++ [(p, 128 * T)] = q.blocks ++ (mBlocks pl (i + 1) f ++ [(p, 128 * T)]) := by
        show ((pl i).map Place.blocks).getD [] ++ _ ++ _ = _
        rw [hpl, List.append_assoc]; rfl
      rw [e] at H H1 hnd hQo ⊢
      refine (merge_full hp hSi hfree (v := v) (tv := tv i) (p := p) (sz := 128 * T) (o := 128 * i) pc1 H1 hnd (by simp)
        (by omega) (by rw [d1]; exact hsi) (by rw [d1]; exact hend) hQl hQo (by rw [d1]; exact hQ) (r13.trans h13) (r14.trans h14)
        (r15 rfl)).mono fun st2 ⟨pc2, σ2, H2, h3, h4, h5, hbk, h6, h7, h8⟩ ↦ ⟨pc2, σ2, ?_, h3, h4, h5, hbk, h6, h7, h8⟩
      exact Hp.trans (dr := [(0, 16)]) ⟨H.ls.rebase.same H1.ls.rsp H1.ls.df (H1.ls.rbp.trans H.ls.rbp.symm) d1, H.live, H.offX⟩ H2
        (fun x hx ↦ List.mem_append_right _ hx) (by simp) fun _ h ↦ h
  exact key.bind fun st2 ⟨pc2, σ2, H2, h3, h4, h5, hbk, h6, h7, h8⟩ ↦
    (slot_next hp hN (by omega) pc2 H2 h6 h8).mono fun st3 ⟨pc3, H3, d3, b3, r3, r4⟩ ↦
      ⟨pc3, σ2, H3, by rw [d3]; exact h3, h4, h5, hbk, b3.trans h6, r3.trans h7, r4⟩

omit [Host] in
/-- The blocks of the slots after `i` are among those from `i`. -/
theorem mBlocks_sub {pl : ℕ → Option Place} {i f : Nat} {L : List (BitVec 64 × Nat)} :
    ∀ x ∈ mBlocks pl (i + 1) f ++ L, x ∈ mBlocks pl i (f + 1) ++ L := fun x hx ↦ by
  show x ∈ ((pl i).map Place.blocks).getD [] ++ _ ++ _
  rw [List.append_assoc]; exact List.mem_append_right _ hx

/-- A slot's memory across a stretch that keeps its blocks and the slots' array. -/
theorem MSlot.keep {r : Nat} {Ls : List (BitVec 64 × Nat)} {m : MachineData} (H : Hp c r X Ls dr m0 σ m) {p : BitVec 64}
    {sz o : Nat} (hpL : (p, sz) ∈ Ls) (ho : o + 32 ≤ sz) {pl : Option Place} {tv : ℕ → ℕ → BitVec 64}
    (hb : ∀ x ∈ (pl.map Place.blocks).getD [], x ∈ Ls) (h : MSlot m0.dmem (p + BitVec.ofNat 64 o) pl tv) :
    MSlot m.dmem (p + BitVec.ofNat 64 o) pl tv := by
  cases pl with
  | none =>
    unfold MSlot at h ⊢
    rw [add_add_ofNat] at h ⊢
    exact H.word hpL (show o + 8 + 8 ≤ sz by omega) h
  | some q =>
    refine ⟨fun j hj ↦ ?_, hdr_keep H (hb _ (by simp [Place.blocks])) h.2.1, fun n hn t ht ↦ ?_⟩
    · have := h.1 j hj
      rw [add_add_ofNat] at this ⊢
      exact H.word hpL (show o + 8 * j + 8 ≤ sz by omega) this
    · exact H.word (b := (q.buf, totBytes)) (hb _ (by simp [Place.blocks])) (show 56 * n + 8 * t + 8 ≤ 3640 by omega)
        (h.2.2 n hn t ht)

omit [Host] in
/-- The blocks of slot `j` are among those from `i`. -/
theorem mBlocks_mem {pl : ℕ → Option Place} {x : BitVec 64 × Nat} : ∀ {f i j : Nat}, i ≤ j → j < i + f →
    x ∈ ((pl j).map Place.blocks).getD [] → x ∈ mBlocks pl i f := by
  intro f
  induction f with
  | zero => intro i j h1 h2; omega
  | succ f ih =>
    intro i j h1 h2 hx
    show x ∈ ((pl i).map Place.blocks).getD [] ++ _
    by_cases h : j = i
    · subst h; exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih (by omega) (by omega) hx)

/-- **The merge loop** (`2713` to `2772`), from slot `i`: every slot's blocks freed, the full slots' sums xored
into the total at `Q`. -/
theorem merge_loop (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si)
    {pl : ℕ → Option Place} {tv : ℕ → ℕ → ℕ → BitVec 64} {p Q : BitVec 64} {T : Nat} (hN : NoWrap p (128 * T)) (f : Nat) :
    ∀ {i : Nat} {v : ℕ → ℕ → BitVec 64} {σ : RtState} {m0 : MachineData} {st : MachineState}, T = i + (f + 1) →
      st.pc = Host.addrOf (k + 2713) → Hp c 16 X (mBlocks pl i (f + 1) ++ [(p, 128 * T)]) mgDr m0 σ st.data →
      (mBlocks pl i (f + 1) ++ [(p, 128 * T)]).Nodup →
      (∀ j, i ≤ j → j < T → MSlot st.data.dmem (p + BitVec.ofNat 64 (128 * j)) (pl j) (tv j)) →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 176) 8 (p + BitVec.ofNat 64 (128 * T)).toNat →
      (Q, 3640) ∈ σ.live →
      (∀ q, InRange Q 3640 q → ¬ XL X (mBlocks pl i (f + 1) ++ [(p, 128 * T)]) q ∧ ¬ skipK.Stk c q) →
      QAt st.data.dmem Q v → reg st.data .rbx = p + BitVec.ofNat 64 (128 * T) → reg st.data .r13 = Q →
      reg st.data .r14 = p + BitVec.ofNat 64 (128 * i) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2772) ∧ ∃ σ',
        Hp c 16 X [(p, 128 * T)] mgDr m0 σ' st'.data ∧ QAt st'.data.dmem Q (mTotal pl tv i (f + 1) v) ∧ SameThreads σ σ' ∧
        (∀ x ∈ σ.live, x ∉ mBlocks pl i (f + 1) ++ [(p, 128 * T)] → x ∈ σ'.live) ∧ (∀ x ∈ σ'.live, x ∈ σ.live) ∧
        reg st'.data .r13 = Q) st := by
  induction f with
  | zero =>
    intro i v σ m0 st hT hpc H hnd hs hend hQl hQo hQ hbx h13 h14
    refine (merge_turn hp hSi hfree hN hT hpc H hnd (hs i (Nat.le_refl _) (by omega)) hend hQl hQo hQ hbx h13 h14).mono
      fun st1 ⟨pc1, σ1, H1, q1, t1, l1, k1, b1, r13, r14⟩ ↦ ?_
    rw [ite_eq_left (by omega)] at pc1
    exact ⟨pc1, σ1, H.trans H1 (fun x hx ↦ List.mem_append_right _ hx) (fun _ h ↦ h) fun _ h ↦ h, q1, t1, l1, k1, r13⟩
  | succ f ih =>
    intro i v σ m0 st hT hpc H hnd hs hend hQl hQo hQ hbx h13 h14
    refine (merge_turn hp hSi hfree hN hT hpc H hnd (hs i (Nat.le_refl _) (by omega)) hend hQl hQo hQ hbx h13 h14).bind
      fun st1 ⟨pc1, σ1, H1, q1, t1, l1, k1, b1, r13, r14⟩ ↦ ?_
    rw [ite_eq_right (by omega)] at pc1
    have hQn : (Q, 3640) ∉ mBlocks pl i (f + 1 + 1) ++ [(p, 128 * T)] := fun h ↦
      (hQo Q (by unfold InRange; simp)).1 (.inr ⟨_, h, by unfold InRange; simp⟩)
    have hnd1 : (mBlocks pl (i + 1) (f + 1) ++ [(p, 128 * T)]).Nodup := by
      have : (((pl i).map Place.blocks).getD [] ++ mBlocks pl (i + 1) (f + 1) ++ [(p, 128 * T)]).Nodup := hnd
      rw [List.append_assoc] at this
      exact (List.nodup_append.mp this).2.1
    refine (ih (i := i + 1) (by omega) pc1 (H.trans H1 mBlocks_sub (fun _ h ↦ h) fun _ h ↦ h) hnd1
      (fun j h1 h2 ↦ (hs j (by omega) h2).keep H1 (sz := 128 * T) (by simp) (by omega) fun x hx ↦
        List.mem_append_left _ (mBlocks_mem h1 (by omega) hx))
      (H1.ls.word (by decide) (by unfold OffR; simp; omega) hend) (l1 _ hQl hQn)
      (fun q hq ↦ ⟨fun h ↦ (hQo q hq).1 (h.imp_right fun ⟨x, hx, h⟩ ↦ ⟨x, mBlocks_sub x hx, h⟩), (hQo q hq).2⟩)
      q1 b1 r13 r14).mono fun st2 ⟨pc2, σ2, H2, q2, t2, l2, k2, r2⟩ ↦
        ⟨pc2, σ2, H2, q2, ⟨t2.1.trans t1.1, t2.2.trans t1.2⟩, fun x hx hn ↦ l2 x (l1 x hx hn) fun h ↦ hn (mBlocks_sub x h),
          fun x hx ↦ k1 x (k2 x hx), r2⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
