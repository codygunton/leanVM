module

public import ProverAsm.Whir.Rec.Commit.Sum58
public import ProverAsm.Whir.Rec.Commit.SlotsZero
public import ProverAsm.Whir.Rec.Commit.SlotsNew
public import ProverAsm.Whir.Rec.Commit.SumBase
import all ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Commit.Walks5
public meta import Elf.X64.Sym.Cfg.Got

/-!
# The out-of-domain value's sum: the code around the job (directives 2935 to 2960 and 3065 to 3074, x86-64)

- `lead_leaf`: a walk that writes the frame and `IN_TASK` keeps all other bytes.
- `store_start` (2935): the closures are stored, `IN_TASK` is set; then the pool's way (2960) or the body's own (3065).
- `sum_call` (3065): the call of the trampoline. `sum_tail` (3072): `IN_TASK` is clear again.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Open (FrLow itAt Lead one_eq)
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)
open ProverAsm.Whir.X64.RecDrain (recDrainLabel)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The sum is done (directive 3072): RBP at `IN_TASK`. -/
def atT : Cut2 where
  i := 3072
  rs := [(31, 1)]
  regs := [(.rbp, .ptr 0 0)]
  words := []

def cutsT : List Nat := [3074]

/-- The ghosts of the code around the job. -/
def g58 [Kraken.Labels] (m0 : MachineData) (tb buf : BitVec 64) (perf eff T size : Nat) (v : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 30 => addrOf topologyLabel
  | 31 => itAt tb
  | 23 => BitVec.ofNat 64 perf
  | 24 => BitVec.ofNat 64 eff
  | 25 => BitVec.ofNat 64 T
  | 27 => buf
  | 28 => BitVec.ofNat 64 size
  | 29 => v
  | _ => 0

/-- **The closures are stored** (directives 2960 and 3065): RBX the number of chunks, RBP at `IN_TASK`. -/
structure StoreRegs [Kraken.Labels] (m0 : MachineData) (T size : Nat) (tb buf : BitVec 64) (d m : MachineData) : Prop where
  rbx : reg m .rbx = BitVec.ofNat 64 ((size + 2048 - 1) / 2048)
  rbp : reg m .rbp = itAt tb
  r14 : reg m .r14 = reg d .r14
  r15 : reg m .r15 = reg d .r15
  w960 : FrWord m0 960 (fr m0 3136).toNat m
  w968 : FrWord m0 968 (fr m0 1504).toNat m
  w3136 : FrWord m0 3136 buf.toNat m
  w3144 : FrWord m0 3144 1 m
  w3152 : FrWord m0 3152 T m

/-- The words that the code stores before the job. -/
abbrev lim58 : List (Nat × Nat × Nat) := [(0, 968, 984), (0, 3144, 3168), (2, 0, 1)]

/-- What the leaves of `wO3` store. -/
def startOk (S : SState) : Bool :=
  writesWithin S lim58 && hasWord atO3 S 0 968 (.ptr 0 3144) && hasWord atO3 S 0 976 (.ptr 0 1512) && hasWord atO3 S 0 3144 (.var 27) && hasWord atO3 S 0 3152 (.lit 1) && hasWord atO3 S 0 3160 (.var 25)

end

public section

set_option maxRecDepth 20000 in
sym_walk wT := run code jtO cutsT atT.i atT.S

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState} {ro : List (BitVec 64 × Nat)} {buf : BitVec 64} {size : Nat}

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
include H hAr hS

/-- **What a walk leaves that writes the frame and `IN_TASK`.** -/
theorem lead_leaf (hA : Reads A recFrame 8 S m0 st.data.dmem g ro) (hwf : (A.envAt k g st.data).WFRo) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {F' b : Nat}
    (hb : F' + b = recFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ b ≤ p.2.1 ∧ p.2.2 + 40 ≤ recFrame) ∨ (∃ i, p.1 = i + 1 ∧ ro[i]? = some (itAt tb, 1) ∧ p.2.2 ≤ 1)) :
    SameOutside st.data.dmem st'.data.dmem (fun q ↦ FrLow m0 F' q ∨ q = itAt tb) ∧ FrSame m0 recFrame frN (frOf lim) st.data.dmem st'.data.dmem ∧ Kept st.data.dmem st'.data.dmem := by
  have hs := hl.1.sameOutside_within hwf hw
  have h1 := H.rsp
  have hrf : recFrame = 7816 := rfl
  have h3 := H.sub hS
  have h4 := hAr.wrap
  have hb0 := hA.base (k := k)
  refine ⟨fun q hq ↦ hs q fun ⟨p, hp, b', sz, e, l1, l2⟩ ↦ hq ?_, fun i hi hr ↦ hs _ fun ⟨p, hp, b', sz, e, l1, l2⟩ ↦ ?_, hl.1.kept_ro hwf⟩
  · rcases hlim p hp with ⟨p0, p1, p2⟩ | ⟨i, p0, p1, p2⟩
    · rw [p0, hb0] at e
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
      refine .inl ?_
      unfold FrLow
      rw [h3] at l1 l2
      omega
    · rw [p0, show (A.envAt k g st.data).regions = _ from hA.rs, List.getElem?_cons_succ, p1] at e
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
      exact .inr (BitVec.eq_of_toNat_eq (by omega))
  · have hi : i < recFrame + 16 := hi
    have e2 : (slot m0 recFrame i).toNat = (rspOf m0).toNat - recFrame + i := by
      unfold slot
      rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
    rcases hlim p hp with ⟨p0, p1, p2⟩ | ⟨j, p0, p1, p2⟩
    · rw [p0, hb0] at e
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
      have := hr (p.2.1 - 8, p.2.2 - 8) (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [p0]⟩, rfl⟩)
      simp only at this
      rw [h3, e2] at l1 l2
      omega
    · rw [p0, show (A.envAt k g st.data).regions = _ from hA.rs, List.getElem?_cons_succ, p1] at e
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
      have he : slot m0 recFrame i = itAt tb := BitVec.eq_of_toNat_eq (by omega)
      obtain ⟨a1, a2⟩ := (hA.ok _ (List.mem_of_getElem? p1)).off (itAt tb) (inRange_self (Nat.succ_pos 0))
      rw [← he] at a1 a2
      by_cases hc : i < recFrame + 8
      · exact a1 (H.stkR.mpr (by omega))
      · have e1 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
        exact a2 ((inRange_iff (by rw [e1]; omega)).mpr (by rw [e1]; omega))

/-- **`IN_TASK` as a region of a walk.** -/
theorem task_readOk (ht : ∀ i < 8, off (off (rspOf m0) 8) i ≠ itAt tb) (h : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) :
    ReadOk S 8 m0 st.data.dmem (itAt tb, 1) := by
  refine ⟨Nat.succ_pos 0, by unfold NoWrap; have := (itAt tb).isLt; show (itAt tb).toNat + 1 ≤ _; omega, h.inTask.1, fun q hq ↦ ?_⟩
  rw [one_eq hq]
  refine ⟨H.taskOff.1, fun hx ↦ ?_⟩
  have hx' : ((itAt tb) - off (rspOf m0) 8).toNat < 8 := hx
  refine ht _ hx' ?_
  unfold off
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact add_sub_cancel _ _

omit H hAr hS in
theorem chunks_eq {size : Nat} (h : size < 2 ^ 56) : BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 size) (BitVec.ofNat 64 2047)) (BitVec.ofNat 64 11) = BitVec.ofNat 64 ((size + 2048 - 1) / 2048) := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 11) = 11 := by decide
  rw [ProverAsm.Commit.X64.Keep.add_nat]
  simp only [BinOp.apply, low_W64, ext_W64, h7]
  have h1 : size + 2047 < 2 ^ 64 := by omega
  have h2 : (size + 2048 - 1) / 2048 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (size + 2047) >>> 11).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rfl

/-- **The closures are stored and `IN_TASK` is set** (directives 2935 to 2960 or 3065). -/
theorem store_start (ht : ∀ i < 8, off (off (rspOf m0) 8) i ≠ itAt tb) (hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb)) (hp : Placed code k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data)
    (hg : SlotRegs m0 T size buf st.data) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (hT : T < 2 ^ 56) (hsz : size < 2 ^ 56) (hpc : st.pc = Host.addrOf (k + 2935)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Lead m0 recFrame tb st.data st'.data → FrSame m0 recFrame frN (frOf lim58) st.data.dmem st'.data.dmem → StoreRegs m0 T size tb buf st.data st'.data → (st'.pc = Host.addrOf (k + 2960) ∧ 2 ≤ T ∨ st'.pc = Host.addrOf (k + 3065)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, -⟩ := topo_readOk H hAr hk
  have hro2 := task_readOk H hAr hS ht hk
  have hap : Apart (addrOf topologyLabel) 20 (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hro1.wrap hro2.wrap fun q h1 h2 ↦ hto (one_eq h2 ▸ h1)
  have hA : Reads atO3 recFrame 8 S m0 st.data.dmem (g58 m0 tb buf perf eff T size 0) [(addrOf topologyLabel, 20), (itAt tb, 1)] := by
    refine ⟨rfl, fun r hr ↦ ?_, List.pairwise_pair.mpr hap, by decide⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hro1
    · obtain rfl := List.mem_singleton.mp hr
      exact hro2
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf) = BitVec.ofNat 64 T := by rw [ProverAsm.Commit.X64.Keep.add_nat, t4, Nat.add_comm]
  have b2 : (atO3.envAt k (g58 m0 tb buf perf eff T size 0) st.data).base 2 = itAt tb := rfl
  refine ro_walk H hAr hA hk hS hp wO3 hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro q hq
    simp only [atO3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact hg.r12
    · exact hg.r15
  · intro w hw hw0
    simp only [atO3, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | rfl | rfl | rfl
    · refine ⟨rfl, by decide, ?_⟩
      have e : (Sym.ptr 2 0).eval (atO3.envAt k (g58 m0 tb buf perf eff T size 0) st.data) = itAt tb := by
        show itAt tb + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [e]
      exact w8
    · exact ⟨rfl, by decide, hg.w16⟩
    all_goals exact absurd hw0 (by decide)
  · intro w hw hw0
    simp only [atO3, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | rfl | rfl | rfl
    · exact absurd rfl hw0
    · exact absurd rfl hw0
    · intro i hi
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      exact (hk.inTask.byte (i := 0) (by decide)).trans rfl
    · intro i hi
      have := known_word (d := st.data) (word_nat t1) hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := st.data) (word_nat t2) hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (8 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    · intro i hi
      have hi : i < 4 := hi
      have := t3.byte hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      refine this.trans ?_
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · intro q hq
    simp only [atO3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    rfl
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · exact ⟨trivial, trivial, trivial, trivial⟩
  have hwf := hA.wf (k := k) H hAr hk hS
  have key : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atO3.envAt k (g58 m0 tb buf perf eff T size 0) st.data) k st' → lf.S.reg .rsp = some (.ptr 0 8) → lf.S.reg .rbp = some (.ptr 2 0) → lf.S.reg .r14 = some (.reg .r14) →
      lf.S.reg .r15 = some (.var 25) → lf.S.reg .rbx = some (.bin .shr .W64 (.bin .add .W64 (.var 28) (.lit 2047)) (.lit 11)) → startOk lf.S = true →
      Lead m0 recFrame tb st.data st'.data ∧ FrSame m0 recFrame frN (frOf lim58) st.data.dmem st'.data.dmem ∧ StoreRegs m0 T size tb buf st.data st'.data := by
    intro lf st' hl r1 r2 r3 r4 r5 hok
    simp only [startOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨hw, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩ := hok
    obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame) (b := 8) rfl hw (fun p hp ↦ by
      simp only [lim58, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact .inl (by decide)
      · exact .inl (by decide)
      · exact .inr ⟨1, rfl, rfl, Nat.le_refl _⟩)
    have rs : rspOf st'.data = rspOf st.data := by
      refine ((hl.1.regs .rsp _ r1).trans ((hA.eval_ptr (k := k) 0).trans ?_)).trans hk.rsp.symm
      unfold slot; simp
    refine ⟨⟨rs, (hl.1.df.trans rfl).trans hk.df, l3, l1⟩, l2, ⟨(hl.1.regs .rbx _ r5).trans (chunks_eq hsz), (hl.1.regs .rbp _ r2).trans ?_, hl.1.regs .r14 _ r3, (hl.1.regs .r15 _ r4).trans hg.r15.symm, ?_, ?_, ro_fr hA hl (o := 3136) w3, ro_fr hA hl (o := 3144) w4, ?_⟩⟩
    · show itAt tb + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · have := ro_fr hA hl (o := 960) w1
      rwa [show (Sym.ptr 0 3144) = Sym.ptr 0 ((3136 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 3136] at this
    · have := ro_fr hA hl (o := 968) w2
      rwa [show (Sym.ptr 0 1512) = Sym.ptr 0 ((1504 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 1504] at this
    · have := ro_fr hA hl (o := 3152) w5
      rwa [show (Sym.var 25).eval (atO3.envAt k (g58 m0 tb buf perf eff T size 0) st.data) = BitVec.ofNat 64 T from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  refine ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · obtain ⟨a1, a2, a3⟩ := key hl rfl rfl rfl rfl rfl (show startOk wO3.S0 = true by decide +kernel)
    exact cont st' a1 a2 a3 (.inr hl.2.2) hr'
  · obtain ⟨a1, a2, a3⟩ := key hl rfl rfl rfl rfl rfl (show startOk wO3.S1 = true by decide +kernel)
    exact cont st' a1 a2 a3 (.inr hl.2.2) hr'
  · obtain ⟨a1, a2, a3⟩ := key hl rfl rfl rfl rfl rfl (show startOk wO3.S1 = true by decide +kernel)
    refine cont st' a1 a2 a3 (.inl ⟨hl.2.2, ?_⟩) hr'
    have h := hl.2.1.1
    by_contra hc
    obtain rfl : T = 1 := by omega
    have h : (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) = false := h
    rw [e1] at h
    revert h
    decide

/-- **The body calls the trampoline itself** (directives 3065 to 3071), from a state `st` that the code reaches from the cut's state `m1` with writes to its frame and `IN_TASK` only. -/
theorem sum_call {m1 : MachineData} {n : Nat} (hp : Placed code k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m1) (L : Lead m0 recFrame tb m1 st.data) (hn0 : 0 < n) (hn : n < 2 ^ 62)
    (rbx : reg st.data .rbx = BitVec.ofNat 64 n) (hpc : st.pc = Host.addrOf (k + 3065)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ c, Lead m0 (recFrame + 8) tb m1 { c.data with regs := m1.regs } → FrSame m0 recFrame frN [] st.data.dmem c.data.dmem → SameOutside st.data.dmem c.data.dmem (fun q ↦ FrLow m0 (recFrame + 8) q ∨ q = itAt tb) →
      rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) → reg c.data .rdi = fr m0 960 → (reg c.data .rsi).toNat = 0 → (reg c.data .rdx).toNat = n → (∀ r, calleeSaved r = true → r ≠ .rsp → reg c.data r = reg st.data r) →
      c.pc = Kraken.label! recDrainLabel → retOf c.data = Host.addrOf (k + 3072) → Reaches s0 c → Eventually (step1 Host.exe) R c) : Eventually (step1 Host.exe) R st := by
  have hn64 : n < 2 ^ 64 := by omega
  let g := g58 m0 tb 0 0 0 T 0 (BitVec.ofNat 64 n)
  have hA1 : Reads atI recFrame 8 S m0 m1.dmem g [] := ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hA : Reads atI recFrame 8 S m0 st.data.dmem g [] := ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hwf1 := Reads.wf (k := k) (st := { st with data := m1 }) H hAr hA1 hk hS
  have hwf : (atI.envAt k g st.data).WFRo := wf_of (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨fun i hi ↦ L.kept _ (hwf1.mapped 0 _ _ rfl i hi), hwf1.noWrap 0 _ _ rfl⟩) (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = slot m0 recFrame 0 := (L.rsp.trans hk.rsp).trans (by unfold slot; simp)
  refine walk_step hp wI hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil)) ?_ hr ?_
  · simp only [atI, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hrsp.trans (hA.eval_ptr (k := k) 0).symm
    · exact rbx
  · exact ⟨trivial, rfl, trivial⟩
  refine ⟨fun st' hl _ ↦ ?_, fun c hl hr' ↦ ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
    have := of_decide_eq_true h
    omega
  · obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame + 8) (b := 0) rfl (lim := [(0, 0, 8)]) (by decide +kernel) (fun p hp ↦ by
      obtain rfl := List.mem_singleton.mp hp
      exact .inl (by decide))
    have hpc' : c.pc = Kraken.label! recDrainLabel ∧ retOf c.data = Host.addrOf (k + 3072) := hl.2.2
    have rs : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by
      refine (hl.1.regs .rsp _ rfl).trans ?_
      show (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine cont c ⟨rfl, (hl.1.df.trans rfl).trans L.df, fun q hq ↦ l3 q (L.kept q hq), fun q hq ↦ (l1 q hq).trans (L.same q fun hx ↦ hq (hx.imp_left fun hx ↦ ?_))⟩ (l2.mono (by decide)) l1 rs ((hl.1.regs .rdi _ rfl).trans (hA.eval_ptr (k := k) 960))
      (by rw [show reg c.data .rsi = _ from hl.1.regs .rsi _ rfl]; rfl) ((congrArg BitVec.toNat (hl.1.regs .rdx _ rfl)).trans (by rw [show (Sym.var 29).eval (atI.envAt k g st.data) = BitVec.ofNat 64 n from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64])) (fun r hr0 hr1 ↦ ?_) hpc'.1 hpc'.2 hr'
    · exact ⟨Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hx.1, hx.2⟩
    · cases r <;> first | exact absurd rfl hr1 | exact absurd hr0 (by decide) | exact (hl.1.regs .rbx _ rfl).trans rbx.symm | exact hl.1.regs .rbp _ rfl | exact hl.1.regs .r12 _ rfl | exact hl.1.regs .r13 _ rfl | exact hl.1.regs .r14 _ rfl | exact hl.1.regs .r15 _ rfl

omit H hAr hS in
/-- **`IN_TASK` is clear** (directive 3073). -/
theorem sum_tail (hp : Placed code k) (rbp : reg st.data .rbp = itAt tb) (hm : (st.data.dmem.get? (itAt tb)).isSome) (hpc : st.pc = Host.addrOf (k + 3072)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', rspOf st'.data = rspOf st.data → st'.data.df = st.data.df → Kept st.data.dmem st'.data.dmem → (∀ q, q ≠ itAt tb → st'.data.dmem.get? q = st.data.dmem.get? q) → st'.data.dmem.get? (itAt tb) = some 0 →
      reg st'.data .r14 = reg st.data .r14 → reg st'.data .r15 = reg st.data .r15 → st'.pc = Host.addrOf (k + 3074) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let g := g58 st.data tb 0 0 0 0 0 0
  have hwf : (atT.envAt k g st.data).WFRo := wf_of (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨fun i hi ↦ ?_, by unfold NoWrap; have := (itAt tb).isLt; show (itAt tb).toNat + 1 ≤ _; omega⟩
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    show (st.data.dmem.get? (itAt tb + 0#64)).isSome
    rwa [BitVec.add_zero]) (List.pairwise_singleton _ _)
  have e0 : (Sym.ptr 0 0).eval (atT.envAt k g st.data) = itAt tb := by
    show itAt tb + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine walk_step hp wT hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil)) ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact rbp.trans e0.symm
  have hs := hl.1.sameOutside_within hwf (lim := [(0, 0, 1)]) (by decide +kernel)
  have hb : (atT.envAt k g st.data).regions[0]? = some (itAt tb, 1) := rfl
  refine cont st' (hl.1.regs .rsp _ rfl) (hl.1.df.trans rfl) (hl.1.kept_ro hwf) (fun q hq ↦ hs q fun ⟨p, hp, b, sz, e, l1, l2⟩ ↦ hq ?_) ?_ (hl.1.regs .r14 _ rfl) (hl.1.regs .r15 _ rfl) hl.2.2 hr'
  · obtain rfl := List.mem_singleton.mp hp
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans hb))
    simp only at l1 l2
    exact BitVec.eq_of_toNat_eq (by omega)
  · have h := hl.1.mem 0 _ 1 hb 0 (by decide)
    rw [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at h
    rw [h]
    unfold memByte
    rw [show findWrite 0 0 wT.S0.mem = some (.lit 0, 0) by decide +kernel]
    show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide

end

#guard_axioms store_start
#guard_axioms sum_call
#guard_axioms sum_tail

end

end ProverAsm.Whir.Rec.Commit
