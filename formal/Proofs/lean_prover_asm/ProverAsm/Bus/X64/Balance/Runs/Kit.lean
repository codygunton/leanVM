module

public import ProverAsm.Bus.X64.Balance.Kept
public import ProverAsm.Bus.X64.Balance.Cuts
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Heavy

/-!
# A stretch of `leaf::prove_balance`, from a state to a state

- `AtEntry.args`: the eight arguments on the stack stay.
- `balStage`: the stage of the body, whose stops are the row's (`BalanceRefused`). `bal_lib`, `bal_sub`: a refused allocation of the body's own, or of a function that it calls, is a named stop.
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

/-- The body's RSP is this much below the entry's. -/
abbrev Fr : Nat := 2456

/-- **The body's stage**, its code at `k`; `calls`: the allocations of the leaves' jobs. -/
def balStage [Host] (k : Nat) (calls : List LibSite) : Stage := { stageOf balanceCode k 0 balanceCode.length with disps := [⟨Kraken.label! proveBalanceLabel, calls⟩] }

/-- The functions of the prover that the body calls and that are no stop entries. -/
def balCallees : List Label := (((callsIn balanceCode 0 balanceCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup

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
  words : ∀ w ∈ A.words, WordAt st.data.dmem (slot c.m0 Fr (w.off - 8)) 8 (w.v.eval (A.envAt k g st.data)).toNat

/-- The leaf `lf` of a walk from `A` is at the template `B`: each register and each word of `B` has there the symbol that `B` says, with no variable but those below `n`. -/
def edgeTo (A B : Cut2) (n : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at B.i && (B.regs.all fun p ↦ lf.S.reg p.1 == some p.2 && pureS n p.2) && B.words.all fun w ↦ hasWord A lf.S 0 w.off w.v && pureS n w.v

/-- The leaf `lf` of a walk from `A` calls `l` and will return to the template `B`, with RAX the variable `n`, if the call writes only the ranges `L` of the frame: each other register of `B` is one that the call keeps or
RSP, and has the symbol that `B` says, and so has each word. -/
def callTo (A B : Cut2) (n : Nat) (l : Label) (L : List (Nat × Nat)) (lf : Leaf) : Bool :=
  lf.stop == .call l B.i && lf.S.reg .rsp == some (.ptr 0 0) &&
    (B.regs.all fun p ↦ (p.1 == .rax && p.2 == .var n) || (p.1 == .rsp && p.2 == .ptr 0 8) || (calleeSaved p.1 && lf.S.reg p.1 == some p.2 && pureS n p.2)) &&
    B.words.all fun w ↦ hasWord A lf.S 0 w.off w.v && pureS n w.v && Kit.clear L (w.off - 8) && Nat.ble w.off 2472

/-- The ghosts `g` with `v` at `n`. -/
def put (g : Nat → BitVec 64) (n : Nat) (v : BitVec 64) (j : Nat) : BitVec 64 := if j = n then v else g j

end

public section

theorem put_same {g : Nat → BitVec 64} {n : Nat} {v : BitVec 64} : put g n v n = v := ite_eq_left rfl

theorem put_lt {g : Nat → BitVec 64} {n : Nat} {v : BitVec 64} {j : Nat} (h : j < n) : put g n v j = g j := ite_eq_right (by omega)

/-! ## The arguments on the stack -/

section
variable [Kraken.Labels] {c : Call}

/-- **The arguments on the stack**: nothing that the call runs writes them. -/
theorem AtEntry.args (h : AtEntry c) : Args c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 64 := by
  obtain ⟨-, -, -, -, -, hmap, -, -, -, -, -, -, -, -, -, -, -, -, hro, -, hsc, -, ⟨-, -, -, hsh, -, -⟩, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsc hsh
  obtain ⟨⟨hrw, hpw⟩, -, -⟩ := hro
  have sub : ∀ r ∈ (balancePs c.m0, 288) :: c.a.ps.heap.blocks, r ∈ (reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0) := fun r hr ↦ List.mem_cons_of_mem _ hr
  have h0 := hrw _ (List.mem_append_left _ List.mem_cons_self)
  have hin : ∀ {i}, i < 64 → InRange (off (rspOf c.m0) 8) 64 (off (off (rspOf c.m0) 8) i) := fun hi ↦ inRange_lt' hi
  have hcons := List.pairwise_cons.mp (by rw [List.cons_append] at hpw; exact hpw)
  refine ⟨by have := h.call.inputs.top; omega, hmap, fun i hi ↦ ?_, fun i hi e ↦ ?_⟩
  · have hs : ¬ InRegions (c.sc.regions c.T) (off (off (rspOf c.m0) 8) i) := fun hx ↦ hsc _ hx ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), hin hi⟩
    have hd : ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem (off (off (rspOf c.m0) 8) i) ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem (off (off (rspOf c.m0) 8) i)) := fun hx ↦
      (hsh _ hx).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), hin hi⟩))
    refine ⟨?_, ?_, fun ⟨r, hr, hq⟩ ↦ ?_⟩
    · rintro (hx | hx | ⟨j, hj, hx⟩)
      · exact h0.2.1 i hi hx
      · exact not_none_of_some (hmap i hi) hx
      · exact hs (line_region hj hx)
    · rintro (hx | hx | ⟨j, hj, hx⟩)
      · exact hd (.inl hx)
      · exact hd (.inr hx)
      · exact hs (cell_region hj hx)
    · have hm := List.mem_append_left [(c.tb + addrOf inTaskDtpoffLabel, 1)] (sub r hr)
      exact not_both_of_apart (hcons.1 r hm) h0.1.1 (hrw r (List.mem_cons_of_mem _ hm)).1.1 (hin hi) hq
  · have hm : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
    exact not_both_of_apart (hcons.1 _ hm) h0.1.1 (hrw _ (List.mem_cons_of_mem _ hm)).1.1 (hin hi) (e ▸ inRange_self (by decide))

/-- Fewer arguments. -/
theorem args_le {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData} {A B : Nat}
    (h : Args σ T pool wp tb cell sc blocks ps m0 A) (hB : B ≤ A) : Args σ T pool wp tb cell sc blocks ps m0 B :=
  ⟨by have := h.wrap; omega, fun i hi ↦ h.map i (by omega), fun i hi ↦ h.still i (by omega), fun i hi ↦ h.task i (by omega)⟩

end

/-! ## The ends -/

section
variable [Host] {k : Nat} {calls : List LibSite} {s0 st : MachineState}

/-- **The body's stops are the row's.** -/
theorem refused_of (hc : leafJobAllocs calls) (h : StageStop (balStage k calls) s0 st) : BalanceRefused k s0 st := ⟨calls, hc, h⟩

/-- **A refused allocation inside a function that the body calls** is a named stop. -/
theorem bal_sub {l : Label} {c : MachineState} (hl : l ∈ balCallees) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h : Reaches c st) (ha : AllocAbort st) : StageStop (balStage k calls) s0 st :=
  .sub (d := SubSite.place l AllocAbort) (List.mem_map.mpr ⟨l, hl, rfl⟩) hr hc ⟨h, ha⟩

/-- **A refused allocation of the body's own**: the call at directive `i` of `l` answered a failure at `r`, and the run is at the exit that it leads to. -/
theorem bal_lib {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} {c r : MachineState} (hi : (i, some l) ∈ callsIn balanceCode 0 balanceCode.length) (hl : allocOf.lookup l = some (f, fails)) (hr : Reaches s0 c)
    (hc : c.pc = Kraken.label! f) (hret : retOf c.data = Host.addrOf (k + (i + 1))) (hcr : Reaches c r) (hpc : r.pc = retOf c.data) (hsp : rspOf r.data = rspOf c.data + 8#64) (hf : fails (reg r.data .rax))
    (hrs : Reaches r st) (hx : RefusedExit st) : StageStop (balStage k calls) s0 st := by
  refine .lib (c := ⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩) (List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨(i, some l), hi, rfl⟩, ?_⟩) hx
    ⟨c, r, ⟨hr, hc, hret⟩, hcr, hpc.trans hret, hsp, hf, trivial, hrs⟩
  simp only [hl, Option.map_some]

end

/-! ## The templates of one stretch have the same ghosts -/

section
variable {e e' : Env} {n : Nat}

mutual
theorem pureS_eval [Kraken.Labels] (hv : ∀ i < n, e'.vars i = e.vars i) (hb : e'.base 0 = e.base 0) : ∀ s : Sym, pureS n s = true → s.eval e' = s.eval e
  | .lit _, _ => by simp only [Sym.eval]
  | .var i, h => by
    simp only [Sym.eval]
    exact hv i (Nat.blt_eq.mp h)
  | .ptr r o, h => by
    obtain rfl := Nat.beq_eq_true_eq ▸ h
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

theorem one_base (hA : OneRegion A Fr na) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8)) {d : MachineData} : (A.envAt k g d).base 0 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8) := by
  show (((A.regions g)[0]?).map (·.1)).getD 0 = _
  rw [frame_base hA hg]
  rfl

/-- A symbol of two templates of one stretch has one value. -/
theorem pure_same (hA : OneRegion A Fr na) (hB : OneRegion B Fr nb) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8)) (hn : 17 < n) (hg' : ∀ i < n, g' i = g i) {d d' : MachineData} {s : Sym} (h : pureS n s = true) :
    s.eval (B.envAt k g' d') = s.eval (A.envAt k g d) :=
  pureS_eval (fun i hi ↦ hg' i hi) ((one_base hB ((hg' 17 hn).trans hg)).trans (one_base hA hg).symm) s h

/-- **An edge between two templates of one stretch.** -/
theorem Here.edge (hA : OneRegion A Fr na) (hB : OneRegion B Fr nb) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8)) (hn : 17 < n) (hg' : ∀ i < n, g' i = g i)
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

/-- **The template after a call** that keeps the registers that it must and the frame but the ranges `L`. -/
theorem Here.ret {l : Label} {L : List (Nat × Nat)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} (hA : OneRegion A Fr na) (hB : OneRegion B Fr nb)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8)) (hn : 17 < n)
    (hl : lf.Holds (A.envAt k g st.data) k st') (h : callTo A B n l L lf = true) (hpc : st2.pc = retOf st'.data) (hs : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r)
    (hf : FrSame c.m0 Fr (Fr + 8 + 8) L st'.data.dmem st2.data.dmem) (hk : Body c σ' lines own 0 st2.data) : Here k c (put g n (reg st2.data .rax)) B st2 := by
  simp only [callTo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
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
  · obtain ⟨⟨h4, h5⟩, h6⟩ := h3 w hw
    obtain ⟨-, -, h7⟩ := hB.words w hw
    rw [pure_same hA hB hg hn hg' h5]
    refine hf.word h6 ?_ (leaf_fr hA hg hl (by rwa [Nat.sub_add_cancel h7]))
    have := Nat.le_of_ble_eq_true h8
    omega

/-- **A walk from a template.** -/
theorem Here.walk {s0 : MachineState} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} (hH : Here k c g A st) (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data)
    (hS : Fr + 8 ≤ c.S) (hp : Placed balanceCode k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run balanceCode jt cuts A.i A.S = some lv) (hA : OneRegion A Fr 64)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8)) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  frame_walk hE.home hE.args hb.call hS hp hw hA hg hH.pc hH.regs hH.words hret hr cont

/-- **What a cut keeps at a leaf of a walk that touches only the frame.** -/
theorem Body.leaf {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ o : Nat} (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data) (hS : Fr + 8 ≤ c.S) (hA : OneRegion A Fr 64)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8)) (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + δ = 8) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true) (hlim : frameLim Fr lim = true) :
    Body c σ' lines own δ st'.data ∧ FrSame c.m0 Fr (Fr + 8 + 64) (frOf lim) st.data.dmem st'.data.dmem ∧ ∀ q, ¬ scratchRet c.m0 c.S q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨h1, h2, h3⟩ := frame_leaf (f' := Fr + δ) hE.home hE.args hb.call (by decide) hS hA hg hl hsp (by omega) hw hlim
  refine ⟨⟨h1, holeKept_trans hb.hole fun q _ hn ↦ ?_⟩, h2, h3⟩
  by_cases hq : scratchRet c.m0 c.S q
  · exact absurd hn (not_none_of_some (hb.call.stk_map hE.home hq))
  · rw [h3 q hq]
    exact hn

/-- Less of the frame. -/
theorem frSame_le {m0 : MachineData} {F N N' : Nat} {L : List (Nat × Nat)} {d d' : DataMem} (h : FrSame m0 F N L d d') (hN : N' ≤ N) : FrSame m0 F N' L d d' := fun i hi hr ↦ h i (by omega) hr

/-- **A call of `__rust_alloc`** at a leaf of a walk from the template `A`, which returns to the template `B` with the answer as the variable `n`: a refusal, whose exit is a named stop, or a new held block. -/
theorem rust_alloc_step {Sr len i : Nat} {calls : List LibSite} {s0 st1 : MachineState} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {lim : List (Nat × Nat × Nat)} {v : Sym}
    {R : MachineState → Prop} (hal : RustAllocSpec c.rt Sr) (hE : AtEntry c) (hSr : Sr + (Fr + 8) ≤ c.S) (hb : Body c σ' lines own 0 st.data) (hA : OneRegion A Fr 64) (hB : OneRegion B Fr 64)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (Fr + 8)) (hn : 17 < n) (hl : lf.Holds (A.envAt k g st.data) k st1) (hr1 : Reaches s0 st1) (hw : writesWithin lf.S lim = true) (hlim : frameLim Fr lim = true)
    (h : callTo A B n rustAllocLabel [] lf = true) (hdi : lf.S.reg .rdi = some v) (hsi : lf.S.reg .rsi = some (.lit 8)) (hv : (v.eval (A.envAt k g st.data)).toNat = len) (h0 : 0 < len) (hBi : B.i = i + 1)
    (hi : (i, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length)
    (cont : ∀ σ'' st2, Here k c (put g n (reg st2.data .rax)) B st2 → FrSame c.m0 Fr (Fr + 8 + 8) (frOf lim) st.data.dmem st2.data.dmem → OwnSame ((balancePs c.m0, 288) :: own) st.data.dmem st2.data.dmem →
      Reaches s0 st2 → ((reg st2.data .rax = 0 ∧ Body c σ'' lines own 0 st2.data ∧ ∀ st', Reaches st2 st' → RefusedExit st' → StageStop (balStage k calls) s0 st') ∨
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
  have hsp : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (Fr + 0) := by
    rw [p2, hb1.call.rsp, BitVec.ofNat_add, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 Fr = x
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl]
    bv_omega
  have hh := holeKept_trans hb1.hole hA2.2.2
  rw [hdi'] at hA2
  obtain ⟨q1, q2, q3, q4⟩ := alloc_back hE.home (args_le hE.args (by decide)) hb1.call (by decide) hSr hA2 hdf hsp
  have hbody : ∃ own', Body c σ'' lines own' 0 st2.data := q4.elim (fun q ↦ ⟨_, q.2, hh⟩) fun q ↦ ⟨_, q.2.2.2, hh⟩
  obtain ⟨own', hb2⟩ := hbody
  have hsame : OwnSame ((balancePs c.m0, 288) :: own) st.data.dmem st1.data.dmem := ownSame_off hx1 fun x hx q hq ↦ (List.mem_cons.mp hx).elim
    (fun e hs ↦ hE.home.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ hb.call.own_stk hE.home hx hq
  refine cont σ'' st2 (Here.ret hA hB hg hn hl h p1 q3 q1 hb2) (((frSame_le hf1 (by decide)).trans q1).mono ?_) (hsame.trans q2) p5 (q4.imp (fun ⟨r1, r2⟩ ↦ ⟨r1, ⟨r2, hh⟩, fun st' r3 r4 ↦ ?_⟩) fun ⟨r1, r2, r3, r4⟩ ↦ ⟨r1, ?_, r3, r4, hh⟩)
  · rw [List.append_nil]
    refine List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, ?_⟩))
    simp
  · exact bal_lib hi rfl hr1 hstop.1 (hBi ▸ hstop.2) p4 p1 p2 r1 r3 r4
  · rw [← hsi']
    exact r2

end

end

end ProverAsm.Bus.X64.Balance.CutState
