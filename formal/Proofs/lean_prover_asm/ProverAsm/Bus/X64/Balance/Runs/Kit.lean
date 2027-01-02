module

public import ProverAsm.Bus.X64.Balance.AtPoint
public import ProverAsm.Bus.X64.Balance.Cuts
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Heavy

/-!
# A stretch of `leaf::prove_balance`, from a state to a state

- `refused_lib`: a refused allocation of the body's own is a named end (`refused_sub` says it of a function that the body calls).
- `Here k c g A st`: the machine is at the template `A`, with the values that the ghosts `g` give. The templates of one stretch have the same ghosts, so an edge between two of them is a check of symbols
  (`edgeTo`, `Here.edge`), and so is the way through a call (`callTo`, `Here.ret`).
- `Body.leaf`: what a cut keeps at a leaf of a walk that touches only the frame.
- `rust_alloc_step`: a call of `__rust_alloc`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Runtime (AllocAbort)

set_option linter.unusedSectionVars false

@[expose] public section

mutual
/-- The symbol has only literals, the variables below `n`, the frame's pointers and operations on them. -/
def pureS (n : Nat) : Sym → Bool
  | .lit _ => true
  | .var i => Nat.blt i n
  | .ptr r _ => Nat.beq r 0
  | .bin _ _ a b => pureS n a && pureS n b
  | .un _ _ a => pureS n a
  | .tern _ _ a b c => pureS n a && pureS n b && pureS n c
  | .ite c a b => pureB n c && pureS n a && pureS n b
  | _ => false

/-- The same of a condition. -/
def pureB (n : Nat) : SBool → Bool
  | .lit _ => true
  | .not b => pureB n b
  | .and a b => pureB n a && pureB n b
  | .or a b => pureB n a && pureB n b
  | .beq a b => pureB n a && pureB n b
  | .ite c a b => pureB n c && pureB n a && pureB n b
  | .cmp _ _ a b => pureS n a && pureS n b
  | .msb _ a => pureS n a
  | _ => false
end

/-- **The machine is at the template `A`** with the values that `g` gives. -/
structure Here [Host] (k : Nat) (c : Call) (g : Nat → BitVec 64) (A : Cut2) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + A.i)
  regs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data)
  words : ∀ w ∈ A.words, WordAt st.data.dmem (slot c.m0 2456 (w.off - 8)) 8 (w.v.eval (A.envAt k g st.data)).toNat

/-- The leaf `lf` of a walk from `A` is at the template `B`: each register and each word of `B` has there the symbol that `B` says, with no variable but those below `n`. -/
def edgeTo (A B : Cut2) (n : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at B.i && (B.regs.all fun p ↦ lf.S.reg p.1 == some p.2 && pureS n p.2) && B.words.all fun w ↦ hasWord A lf.S 0 w.off w.v && pureS n w.v

/-- The same where RAX has the value `v`, and the template `B` says of it only that it is the variable `n`. -/
def edgeWith (A B : Cut2) (n : Nat) (v : Sym) (lf : Leaf) : Bool :=
  lf.stop == .at B.i && lf.S.reg .rax == some v && (B.regs.all fun p ↦ (decide (p.1 = .rax) && p.2 == .var n) || (lf.S.reg p.1 == some p.2 && pureS n p.2)) && B.words.all fun w ↦ hasWord A lf.S 0 w.off w.v && pureS n w.v

/-- The leaf `lf` of a walk from `A` calls `l` and will return to the template `B`, with RAX the variable `n`, if the call writes only the ranges `L` of the frame: each other register of `B` is one that the call keeps or
RSP, and has the symbol that `B` says, and so has each word. -/
def callTo (A B : Cut2) (n : Nat) (l : Label) (L : List (Nat × Nat)) (lf : Leaf) : Bool :=
  lf.stop == .call l B.i && lf.S.reg .rsp == some (.ptr 0 0) &&
    (B.regs.all fun p ↦ (decide (p.1 = .rax) && p.2 == .var n) || (decide (p.1 = .rsp) && p.2 == .ptr 0 8) || (calleeSaved p.1 && lf.S.reg p.1 == some p.2 && pureS n p.2)) &&
    B.words.all fun w ↦ hasWord A lf.S 0 w.off w.v && pureS n w.v && clear L (w.off - 8) && Nat.ble w.off 2528

/-- The ghosts `g` with `v` at `n`. -/
def put (g : Nat → BitVec 64) (n : Nat) (v : BitVec 64) (j : Nat) : BitVec 64 := if j = n then v else g j

end

public section

theorem put_same {g : Nat → BitVec 64} {n : Nat} {v : BitVec 64} : put g n v n = v := ite_eq_left rfl

theorem put_lt {g : Nat → BitVec 64} {n : Nat} {v : BitVec 64} {j : Nat} (h : j < n) : put g n v j = g j := ite_eq_right (by omega)

/-! ## The ends -/

section
variable [Host] {k : Nat} {s0 st : MachineState}

theorem stageOf_refusedLib {F : List Directive} {lo hi i : Nat} {d : List ClaimSite} {l f : Label} {fails : BitVec 64 → Prop} {c r : MachineState} (hi' : (i, some l) ∈ callsIn F lo hi) (hl : allocOf.lookup l = some (f, fails))
    (hr : Reaches s0 c) (hc : c.pc = Kraken.label! f) (hret : retOf c.data = Host.addrOf (k + (i + 1))) (hcr : Reaches c r) (hpc : r.pc = retOf c.data) (hsp : rspOf r.data = rspOf c.data + 8#64)
    (hf : fails (reg r.data .rax)) (hrs : Reaches r st) (hx : RefusedExit st) : StageStop { stageOf F k lo hi with disps := d } s0 st :=
  .lib (stageOf_lib hi' hl) hx ⟨c, r, ⟨hr, hc, hret⟩, hcr, hpc.trans hret, hsp, hf, trivial, hrs⟩

/-- **A refused allocation of the body's own**: the call at directive `i` of `l` answered a failure at `r`, and the run is at the exit that it leads to. -/
theorem refused_lib {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} {c r : MachineState} (hj : ∃ calls, leafJobAllocs calls) (hi : (i, some l) ∈ callsIn balanceCode 0 balanceCode.length) (hl : allocOf.lookup l = some (f, fails)) (hr : Reaches s0 c)
    (hc : c.pc = Kraken.label! f) (hret : retOf c.data = Host.addrOf (k + (i + 1))) (hcr : Reaches c r) (hpc : r.pc = retOf c.data) (hsp : rspOf r.data = rspOf c.data + 8#64) (hf : fails (reg r.data .rax))
    (hrs : Reaches r st) (hx : RefusedExit st) : BalanceRefused k s0 st := by
  obtain ⟨calls, hc'⟩ := hj
  exact ⟨calls, hc', stageOf_refusedLib hi hl hr hc hret hcr hpc hsp hf hrs hx⟩

end

/-! ## The templates of one stretch have the same ghosts -/

section
variable {e e' : Env} {n : Nat}

set_option maxRecDepth 100000 in
mutual
theorem pureS_eval [Kraken.Labels] (hv : ∀ i < n, e'.vars i = e.vars i) (hb : e'.base 0 = e.base 0) : ∀ s : Sym, pureS n s = true → s.eval e' = s.eval e
  | .lit _, _ => by simp only [Sym.eval]
  | .var i, h => by
    simp only [Sym.eval]
    exact hv i (Nat.blt_eq.mp h)
  | .ptr r o, h => by
    obtain rfl : r = 0 := Nat.eq_of_beq_eq_true h
    simp only [Sym.eval, hb]
  | .bin _ _ a b, h => by
    simp only [pureS, Bool.and_eq_true] at h
    simp only [Sym.eval, pureS_eval hv hb a h.1, pureS_eval hv hb b h.2]
  | .un _ _ a, h => by
    simp only [pureS] at h
    simp only [Sym.eval, pureS_eval hv hb a h]
  | .tern _ _ a b c, h => by
    simp only [pureS, Bool.and_eq_true] at h
    simp only [Sym.eval, pureS_eval hv hb a h.1.1, pureS_eval hv hb b h.1.2, pureS_eval hv hb c h.2]
  | .ite c a b, h => by
    simp only [pureS, Bool.and_eq_true] at h
    simp only [Sym.eval, pureB_eval hv hb c h.1.1, pureS_eval hv hb a h.1.2, pureS_eval hv hb b h.2]
  | .reg _, h | .label _, h | .load .., h | .loadx .., h | .retAddr, h | .vreg .., h => by simp [pureS] at h

theorem pureB_eval [Kraken.Labels] (hv : ∀ i < n, e'.vars i = e.vars i) (hb : e'.base 0 = e.base 0) : ∀ s : SBool, pureB n s = true → s.eval e' = s.eval e
  | .lit _, _ => by simp only [SBool.eval]
  | .not b, h => by
    simp only [pureB] at h
    simp only [SBool.eval, pureB_eval hv hb b h]
  | .and a b, h => by
    simp only [pureB, Bool.and_eq_true] at h
    simp only [SBool.eval, pureB_eval hv hb a h.1, pureB_eval hv hb b h.2]
  | .or a b, h => by
    simp only [pureB, Bool.and_eq_true] at h
    simp only [SBool.eval, pureB_eval hv hb a h.1, pureB_eval hv hb b h.2]
  | .beq a b, h => by
    simp only [pureB, Bool.and_eq_true] at h
    simp only [SBool.eval, pureB_eval hv hb a h.1, pureB_eval hv hb b h.2]
  | .ite c a b, h => by
    simp only [pureB, Bool.and_eq_true] at h
    simp only [SBool.eval, pureB_eval hv hb c h.1.1, pureB_eval hv hb a h.1.2, pureB_eval hv hb b h.2]
  | .cmp _ _ a b, h => by
    simp only [pureB, Bool.and_eq_true] at h
    simp only [SBool.eval, pureS_eval hv hb a h.1, pureS_eval hv hb b h.2]
  | .msb _ a, h => by
    simp only [pureB] at h
    simp only [SBool.eval, pureS_eval hv hb a h]
  | .flagCF, h | .flagZF, h | .flagSF, h | .flagOF, h => by simp [pureB] at h
end

end

section
variable [Host] {k na nb n : Nat} {c : Call} {A B : Cut2} {g g' : Nat → BitVec 64} {st st' st2 : MachineState} {lf : Leaf}

theorem one_base (hA : OneRegion A 2456 na) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) {d : MachineData} : (A.envAt k g d).base 0 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := by
  show (((A.regions g)[0]?).map (·.1)).getD 0 = _
  rw [frame_base hA hg]
  rfl

/-- A symbol of two templates of one stretch has one value. -/
theorem pure_same (hA : OneRegion A 2456 na) (hB : OneRegion B 2456 nb) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hn : 17 < n) (hg' : ∀ i < n, g' i = g i) {d d' : MachineData} {s : Sym} (h : pureS n s = true) :
    s.eval (B.envAt k g' d') = s.eval (A.envAt k g d) :=
  pureS_eval (fun i hi ↦ hg' i hi) ((one_base hB ((hg' 17 hn).trans hg)).trans (one_base hA hg).symm) s h

/-- **An edge between two templates of one stretch.** -/
theorem Here.edge (hA : OneRegion A 2456 na) (hB : OneRegion B 2456 nb) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hn : 17 < n) (hg' : ∀ i < n, g' i = g i)
    (hl : lf.Holds (A.envAt k g st.data) k st') (h : edgeTo A B n lf = true) : Here k c g' B st' := by
  simp only [edgeTo, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · have := hl.2.2
    rw [h1] at this
    exact this
  · obtain ⟨h4, h5⟩ := h2 p hp
    exact (leaf_reg hl h4).trans (pure_same hA hB hg hn hg' h5).symm
  · obtain ⟨h4, h5⟩ := h3 w hw
    rw [pure_same hA hB hg hn hg' h5]
    obtain ⟨-, -, h6⟩ := hB.words w hw
    refine leaf_fr hA hg hl ?_
    rwa [Nat.sub_add_cancel h6]

/-- **The same with a value that is new in `B`**, in RAX. -/
theorem Here.edgeWith {v : Sym} (hA : OneRegion A 2456 na) (hB : OneRegion B 2456 nb) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hn : 17 < n)
    (hl : lf.Holds (A.envAt k g st.data) k st') (h : edgeWith A B n v lf = true) : Here k c (put g n (v.eval (A.envAt k g st.data))) B st' := by
  simp only [CutState.edgeWith, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := h
  have hg' : ∀ i < n, put g n (v.eval (A.envAt k g st.data)) i = g i := fun i hi ↦ put_lt hi
  refine ⟨?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · have := hl.2.2
    rw [h1] at this
    exact this
  · rcases h2 p hp with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h4, h5]
      exact (leaf_reg hl h0).trans put_same.symm
    · exact (leaf_reg hl h4).trans (pure_same hA hB hg hn hg' h5).symm
  · obtain ⟨h4, h5⟩ := h3 w hw
    rw [pure_same hA hB hg hn hg' h5]
    obtain ⟨-, -, h6⟩ := hB.words w hw
    refine leaf_fr hA hg hl ?_
    rwa [Nat.sub_add_cancel h6]

/-- **The template after a call** that keeps the registers that it must and the frame but the ranges `L`. -/
theorem Here.ret {l : Label} {L : List (Nat × Nat)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} (hA : OneRegion A 2456 na) (hB : OneRegion B 2456 nb)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hn : 17 < n)
    (hl : lf.Holds (A.envAt k g st.data) k st') (h : callTo A B n l L lf = true) (hpc : st2.pc = retOf st'.data) (hs : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r)
    (hf : FrSame c.m0 2456 (2456 + 8 + 64) L st'.data.dmem st2.data.dmem) (hk : Body c σ' lines own 0 st2.data) : Here k c (put g n (reg st2.data .rax)) B st2 := by
  simp only [callTo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := h
  have hg' : ∀ i < n, put g n (reg st2.data .rax) i = g i := fun i hi ↦ put_lt hi
  refine ⟨?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · have := hl.2.2
    rw [h1] at this
    exact hpc.trans this.2
  · rcases h2 p hp with (⟨h4, h5⟩ | ⟨h4, h5⟩) | ⟨⟨h4, h5⟩, h6⟩
    · rw [h4, h5]
      exact put_same.symm
    · rw [h4, h5]
      refine hk.call.rsp.trans ((ptr_slot hB ((hg' 17 hn).trans hg) 0).trans ?_).symm
      simp [slot]
    · exact (hs _ h4).trans ((leaf_reg hl h5).trans (pure_same hA hB hg hn hg' h6).symm)
  · obtain ⟨⟨⟨h4, h5⟩, h6⟩, h6'⟩ := h3 w hw
    obtain ⟨-, -, h7⟩ := hB.words w hw
    rw [pure_same hA hB hg hn hg' h5]
    refine hf.word h6 ?_ (leaf_fr hA hg hl (by rwa [Nat.sub_add_cancel h7]))
    have := Nat.le_of_ble_eq_true h6'
    omega

/-- **A walk from a template.** -/
theorem Here.walk {s0 : MachineState} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} (hH : Here k c g A st) (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data)
    (hS : 2456 + 8 ≤ c.S) (hp : Placed balanceCode k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run balanceCode jt cuts A.i A.S = some lv) (hA : OneRegion A 2456 64)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  frame_walk hE.home hE.args hb.call hS hp hw hA hg hH.pc hH.regs hH.words hret hr cont

/-- **What a cut keeps at a leaf of a walk that touches only the frame.** -/
theorem Body.leaf {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ o : Nat} (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data) (hS : 2456 + 8 ≤ c.S) (hA : OneRegion A 2456 64)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + δ = 8) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true) (hlim : frameLim 2456 lim = true) :
    Body c σ' lines own δ st'.data ∧ FrSame c.m0 2456 (2456 + 8 + 64) (frOf lim) st.data.dmem st'.data.dmem ∧ ∀ q, ¬ scratchRet c.m0 c.S q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨h1, h2, h3⟩ := frame_leaf (f' := 2456 + δ) hE.home hE.args hb.call (by decide) hS hA hg hl hsp (by omega) hw hlim
  refine ⟨⟨h1, holeKept_trans hb.hole fun q _ hn ↦ ?_⟩, h2, h3⟩
  by_cases hq : scratchRet c.m0 c.S q
  · exact absurd hn (not_none_of_some (hb.call.stk_map hE.home hq))
  · rw [h3 q hq]
    exact hn

/-- What is off the stack stays at such a leaf: the `ProverState` and the held blocks. -/
theorem Body.same_off {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} {d : DataMem} (hE : AtEntry c) (hb : Body c σ' lines own δ m)
    (h : ∀ q, ¬ scratchRet c.m0 c.S q → d.get? q = m.dmem.get? q) : OwnSame ((balancePs c.m0, 288) :: own) m.dmem d :=
  ownSame_off h fun _ hx _ hq ↦ (List.mem_cons.mp hx).elim (fun e hs ↦ hE.home.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ hb.call.own_stk hE.home hx hq

/-- **A call of `__rust_alloc`** at a leaf of a walk from the template `A`, which returns to the template `B` with the answer as the variable `n`: a refusal, whose exit is a named stop, or a new held block. -/
theorem rust_alloc_step {Sr len i : Nat} {s0 st1 : MachineState} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {lim : List (Nat × Nat × Nat)} {v : Sym}
    {R : MachineState → Prop} (hj : ∃ calls, leafJobAllocs calls) (hal : RustAllocSpec c.rt Sr) (hE : AtEntry c) (hSr : Sr + (2456 + 8) ≤ c.S) (hb : Body c σ' lines own 0 st.data) (hA : OneRegion A 2456 64) (hB : OneRegion B 2456 64)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hn : 17 < n) (hl : lf.Holds (A.envAt k g st.data) k st1) (hr1 : Reaches s0 st1) (hw : writesWithin lf.S lim = true) (hlim : frameLim 2456 lim = true)
    (h : callTo A B n rustAllocLabel [] lf = true) (hdi : lf.S.reg .rdi = some v) (hsi : lf.S.reg .rsi = some (.lit 8)) (hv : (v.eval (A.envAt k g st.data)).toNat = len) (h0 : 0 < len) (hBi : B.i = i + 1)
    (hi : (i, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length)
    (cont : ∀ σ'' st2, Here k c (put g n (reg st2.data .rax)) B st2 → FrSame c.m0 2456 (2456 + 8 + 64) (frOf lim) st.data.dmem st2.data.dmem → OwnSame ((balancePs c.m0, 288) :: own) st.data.dmem st2.data.dmem →
      Reaches s0 st2 → ((reg st2.data .rax = 0 ∧ Body c σ'' lines own 0 st2.data ∧ ∀ st', Reaches st2 st' → ProverAsm.Whir.Rec.Kit.RefusedAt st' → BalanceRefused k s0 st') ∨
        (reg st2.data .rax ≠ 0 ∧ (reg st2.data .rax).toNat % 8 = 0 ∧ (reg st2.data .rax, len) ∉ own ∧ Body c σ'' lines ((reg st2.data .rax, len) :: own) 0 st2.data)) → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have h' := h
  simp only [callTo, Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h'
  have hstop := hl.2.2
  rw [h1] at hstop
  obtain ⟨hb1, hf1, hx1⟩ := hb.leaf hE (by omega) hA hg hl (o := 0) (δ := 8) h2 rfl hw hlim
  have hdi' : (reg st1.data .rdi).toNat = len := by rw [leaf_reg hl hdi, hv]
  have hsi' : (reg st1.data .rsi).toNat = 8 := by rw [leaf_reg hl hsi]; rfl
  refine lib_step (hal σ') hstop.1 ⟨hb1.call.rtPre hE.home (by decide) hSr, by rw [hdi']; exact h0, ⟨3, hsi'⟩, hb1.call.rule hE.home (by decide) (by omega)⟩ hr1 fun st2 p1 p2 p3 p4 p5 ↦ ?_
  obtain ⟨⟨σ'', hA2⟩, hdf⟩ := p3
  have hsp : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [p2, hb1.call.rsp, BitVec.ofNat_add, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 2456 = x
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl]
    bv_omega
  have hh := holeKept_trans hb1.hole hA2.2.2
  rw [hdi'] at hA2
  obtain ⟨q1, q2, q3, q4⟩ := alloc_back hE.home hE.args hb1.call (by decide) hSr hA2 hdf hsp
  have hbody : ∃ own', Body c σ'' lines own' 0 st2.data := q4.elim (fun q ↦ ⟨_, q.2.2, hh⟩) fun q ↦ ⟨_, q.2.2.2, hh⟩
  obtain ⟨own', hb2⟩ := hbody
  have hsame := hb.same_off hE hx1
  refine cont σ'' st2 (Here.ret hA hB hg hn hl h p1 q3 q1 hb2) ((hf1.trans q1).mono ?_) (hsame.trans q2) p5 (q4.imp (fun ⟨r1, why, r2⟩ ↦ ⟨r1, ⟨r2, hh⟩, fun st' r3 r4 ↦ ?_⟩) fun ⟨r1, r2, r3, r4⟩ ↦ ⟨r1, ?_, r3, r4, hh⟩)
  · rw [List.append_nil]
    refine List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, ?_⟩))
    simp
  · exact refused_lib hj hi rfl hr1 hstop.1 (hBi ▸ hstop.2) p4 p1 p2 r1 r3 (r4.exit why)
  · rw [← hsi']
    exact r2

end

end

end ProverAsm.Bus.X64.Balance.CutState
